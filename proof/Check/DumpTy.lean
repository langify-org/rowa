import Bridge

/-!
# `DumpTy` Utilities (`Check/DumpTy.lean`)

Operations on the types of the dump format that both the validator and the lowering use:
canonical row fields, the equivalence `dumpTyEq` the validator compares annotations with,
substitution, schematic unification, and variable collection. Nothing here consults a
declaration table.
-/

namespace Rowa.Check

open Rowa.Bridge

/-! ### Fuel budgets

Every traversal below is structurally recursive on a fuel counter. The budgets are reducible
abbreviations, so kernel reduction of the tamper-rejection theorems sees plain literals. -/

/-- Depth budget of `DumpTy` equality, substitution and schematic unification. -/
abbrev dumpTyFuel : Nat := 128
/-- Depth budget of type lowering and of type-variable collection. -/
abbrev tyWalkFuel : Nat := 64
/-- Depth budget of the textual key of a lowered type argument. -/
abbrev tyKeyFuel : Nat := 32
/-- Depth budget of eta-expanding coercions. -/
abbrev coerceFuel : Nat := 16
/-- Depth budget of one pattern. -/
abbrev patFuel : Nat := 128
/-- Size budget of one decision tree. -/
abbrev matchFuel : Nat := 256
/-- Size budget of the selective CPS of one operation-polymorphic handler body. -/
abbrev cpsFuel : Nat := 512
/-- Depth budget of validating one function body. -/
abbrev validateFuel : Nat := 4096
/-- Depth budget of lowering one function body and of collecting its type variables. -/
abbrev lowerFuel : Nat := 2048
/-- Depth budget of syntactic scans of one function body. -/
abbrev scanFuel : Nat := 4096
/-- Budget of normalizing the patterns of one decision-tree row. -/
abbrev patNormFuel : Nat := 512

def flattenDumpRow (r : DumpRow DumpTy) : List (String × DumpTy) × Option Int :=
  match r with
  | .empty => ([], none)
  | .var rv => ([], some rv)
  | .extend l t tl =>
      let (rest, tailOpt) := flattenDumpRow tl
      ((l, t) :: rest, tailOpt)

def insertSortedDumpField (item : String × DumpTy) : List (String × DumpTy) → List (String × DumpTy)
  | [] => [item]
  | hd :: tl =>
      if decide (item.1 ≤ hd.1) then
        item :: hd :: tl
      else
        hd :: insertSortedDumpField item tl

def sortDumpRowFields : List (String × DumpTy) → List (String × DumpTy)
  | [] => []
  | hd :: tl => insertSortedDumpField hd (sortDumpRowFields tl)

def canonDumpRowFields (r : DumpRow DumpTy) : List (String × DumpTy) :=
  let (items, _) := flattenDumpRow r
  sortDumpRowFields items

def deleteFirstDumpRow (target : String) : DumpRow DumpTy → Option (DumpTy × DumpRow DumpTy)
  | .empty | .var _ => none
  | .extend l t tl =>
      if l == target then some (t, tl)
      else (deleteFirstDumpRow target tl).map (fun (ft, tl') => (ft, .extend l t tl'))

def applyDumpRecUpdates : DumpRow DumpTy → List (String × DumpTy) → Option (DumpRow DumpTy)
  | rBase, ups => do
      let stripped ← ups.foldlM (fun cur (l, _) => do
          let (_, rest) ← deleteFirstDumpRow l cur
          return rest
        ) rBase
      return ups.foldr (fun (l, ut) acc => .extend l ut acc) stripped

def insertSortedString (item : String) : List String → List String
  | [] => [item]
  | hd :: tl =>
      if decide (item ≤ hd) then item :: hd :: tl
      else hd :: insertSortedString item tl

def sortStrings : List String → List String
  | [] => []
  | hd :: tl => insertSortedString hd (sortStrings tl)

def hasCharPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then hasCharPrefix ps cs else none
  | _ :: _, [] => none

def hasLocalPrefix (l : String) : Bool :=
  match l.toList with
  | 'L' :: 'o' :: 'c' :: 'a' :: 'l' :: '(' :: _ => true
  | _ => false

def hasRegionPrefix (l : String) : Bool :=
  match l.toList with
  | 'R' :: 'e' :: 'g' :: 'i' :: 'o' :: 'n' :: '(' :: _ => true
  | _ => false

def isPhantomEffName (l : String) : Bool :=
  l == "St" || l == "AsyncScope" || hasLocalPrefix l

mutual
  def dumpTyEq (fuel : Nat) (t₁ t₂ : DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match t₁, t₂ with
        | .var id₁, .var id₂ => id₁ == id₂
        | .int, .int => true
        | .int64, .int64 => true
        | .float, .float => true
        | .bool, .bool => true
        | .str, .str => true
        | .bytes, .bytes => true
        | .unit, .unit => true
        | .region h₁, .region h₂ => h₁ == h₂
        | .array e₁, .array e₂ => dumpTyEq fuel' e₁ e₂
        | .ref h₁ i₁, .ref h₂ i₂ => dumpTyEq fuel' h₁ h₂ && dumpTyEq fuel' i₁ i₂
        | .enumTy n₁ as₁, .enumTy n₂ as₂ => n₁ == n₂ && dumpTyListEq fuel' as₁ as₂
        | .arrow ps₁ r₁ ef₁, .arrow ps₂ r₂ ef₂ =>
            dumpTyListEq fuel' ps₁ ps₂ && dumpTyEq fuel' r₁ r₂ && dumpEffCompat fuel' ef₁ ef₂
        | .forallTy q₁ ps₁ r₁ ef₁, .forallTy q₂ ps₂ r₂ ef₂ =>
            q₁.length == q₂.length &&
            (if q₁ == q₂ then
              dumpTyListEq fuel' ps₁ ps₂ && dumpTyEq fuel' r₁ r₂ && dumpEffCompat fuel' ef₁ ef₂
             else
              let alpha := q₂.zip (q₁.map DumpTy.var)
              dumpTyListEq fuel' ps₁ (ps₂.map (substAlphaTy fuel' alpha)) &&
              dumpTyEq fuel' r₁ (substAlphaTy fuel' alpha r₂) &&
              dumpEffCompat fuel' ef₁ (substAlphaRow fuel' alpha ef₂))
        | .record r₁, .record r₂ => dumpRowEq fuel' r₁ r₂
        | .variant r₁, .variant r₂ => dumpRowEq fuel' r₁ r₂
        | _, _ => false

  def dumpTyListEq (fuel : Nat) (xs ys : List DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match xs, ys with
        | [], [] => true
        | x :: xt, y :: yt => dumpTyEq fuel' x y && dumpTyListEq fuel' xt yt
        | _, _ => false

  def dumpRowEq (fuel : Nat) (r₁ r₂ : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        let (_, tl₁) := flattenDumpRow r₁
        let (_, tl₂) := flattenDumpRow r₂
        let fs₁ := canonDumpRowFields r₁
        let fs₂ := canonDumpRowFields r₂
        tl₁ == tl₂ && fs₁.length == fs₂.length &&
          (fs₁.zip fs₂).all (fun ((l₁, t₁), (l₂, t₂)) => l₁ == l₂ && dumpTyEq fuel' t₁ t₂)

  def dumpEffCompat (fuel : Nat) (ef₁ ef₂ : DumpRow DumpTy) : Bool :=
    let _ := fuel
    let (items₁, tl₁) := flattenDumpRow ef₁
    let (items₂, tl₂) := flattenDumpRow ef₂
    let names₁ := (items₁.map Prod.fst).filter (fun n => !isPhantomEffName n)
    let names₂ := (items₂.map Prod.fst).filter (fun n => !isPhantomEffName n)
    let sub12 := names₁.all (fun n => names₂.contains n || tl₂.isSome)
    let sub21 := names₂.all (fun n => names₁.contains n || tl₁.isSome)
    sub12 && sub21

  def substAlphaTy (fuel : Nat) (tm : List (Int × DumpTy)) (t : DumpTy) : DumpTy :=
    match fuel with
    | 0 => t
    | fuel' + 1 =>
        match t with
        | .var id =>
            match tm.find? (fun (k, _) => k == id) with
            | some (_, v) => v
            | none => .var id
        | .array el => .array (substAlphaTy fuel' tm el)
        | .ref h inn => .ref (substAlphaTy fuel' tm h) (substAlphaTy fuel' tm inn)
        | .enumTy n args => .enumTy n (args.map (substAlphaTy fuel' tm))
        | .arrow ps ret eff =>
            .arrow (ps.map (substAlphaTy fuel' tm)) (substAlphaTy fuel' tm ret) (substAlphaRow fuel' tm eff)
        | .forallTy qs ps ret eff =>
            let tm1 := tm.filter (fun (k, _) => !qs.contains k)
            .forallTy qs (ps.map (substAlphaTy fuel' tm1)) (substAlphaTy fuel' tm1 ret) (substAlphaRow fuel' tm1 eff)
        | .record r => .record (substAlphaRow fuel' tm r)
        | .variant r => .variant (substAlphaRow fuel' tm r)
        | other => other

  def substAlphaRow (fuel : Nat) (tm : List (Int × DumpTy)) (r : DumpRow DumpTy) : DumpRow DumpTy :=
    match fuel with
    | 0 => r
    | fuel' + 1 =>
        match r with
        | .empty => .empty
        | .var rv => .var rv
        | .extend l ty tl => .extend l (substAlphaTy fuel' tm ty) (substAlphaRow fuel' tm tl)
end

def effCoversLabel (activeEff : DumpRow DumpTy) (lbl : String) : Bool :=
  if isPhantomEffName lbl then
    true
  else
    let (items, tlOpt) := flattenDumpRow activeEff
    items.any (fun (l, _) => l == lbl) || tlOpt.isSome

def effCoversRow (activeEff callEff : DumpRow DumpTy) : Bool :=
  let (items, tlOpt) := flattenDumpRow callEff
  let labelsOk := items.all (fun (l, _) => effCoversLabel activeEff l)
  let tailOk := match tlOpt with
    | none => true
    | some rv =>
        let (_, actTail) := flattenDumpRow activeEff
        actTail == some rv || actTail.isSome
  labelsOk && tailOk

mutual
  def substDumpTy (fuel : Nat) (tm : List (Int × DumpTy)) (rm : List (Int × DumpRow DumpTy)) (t : DumpTy) : DumpTy :=
    match fuel with
    | 0 => t
    | fuel' + 1 =>
        match t with
        | .var id =>
            match tm.find? (fun (k, _) => k == id) with
            | some (_, v) => v
            | none => .var id
        | .array el => .array (substDumpTy fuel' tm rm el)
        | .ref h inn => .ref (substDumpTy fuel' tm rm h) (substDumpTy fuel' tm rm inn)
        | .enumTy n args => .enumTy n (args.map (substDumpTy fuel' tm rm))
        | .arrow ps ret eff =>
            .arrow (ps.map (substDumpTy fuel' tm rm)) (substDumpTy fuel' tm rm ret) (substDumpRow fuel' tm rm eff)
        | .forallTy qs ps ret eff =>
            let tm1 := tm.filter (fun (k, _) => !qs.contains k)
            .forallTy qs (ps.map (substDumpTy fuel' tm1 rm)) (substDumpTy fuel' tm1 rm ret) (substDumpRow fuel' tm1 rm eff)
        | .record r => .record (substDumpRow fuel' tm rm r)
        | .variant r => .variant (substDumpRow fuel' tm rm r)
        | other => other

  def substDumpRow (fuel : Nat) (tm : List (Int × DumpTy)) (rm : List (Int × DumpRow DumpTy)) (r : DumpRow DumpTy) : DumpRow DumpTy :=
    match fuel with
    | 0 => r
    | fuel' + 1 =>
        match r with
        | .empty => .empty
        | .var rv =>
            match rm.find? (fun (k, _) => k == rv) with
            | some (_, v) => v
            | none => .var rv
        | .extend l ty tl => .extend l (substDumpTy fuel' tm rm ty) (substDumpRow fuel' tm rm tl)
end

mutual
  def dumpRegionFreeTy (fuel : Nat) (regId : Int) (t : DumpTy) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        match t with
        | .region h => h != regId
        | .array el => dumpRegionFreeTy fuel' regId el
        | .ref h inn => dumpRegionFreeTy fuel' regId h && dumpRegionFreeTy fuel' regId inn
        | .enumTy _ args => args.all (dumpRegionFreeTy fuel' regId)
        | .arrow ps ret eff | .forallTy _ ps ret eff =>
            ps.all (dumpRegionFreeTy fuel' regId) &&
            dumpRegionFreeTy fuel' regId ret &&
            dumpRegionFreeRow fuel' regId eff
        | .record r => dumpRegionFreeRow fuel' regId r
        | .variant r => dumpRegionFreeRow fuel' regId r
        | _ => true

  def dumpRegionFreeRow (fuel : Nat) (regId : Int) (r : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        match r with
        | .empty | .var _ => true
        | .extend _ ty tl => dumpRegionFreeTy fuel' regId ty && dumpRegionFreeRow fuel' regId tl
end

def dumpExprTy : DumpExpr → DumpTy
  | .lit (.int _) => .int
  | .lit (.int64 _) => .int64
  | .lit (.float _) => .float
  | .lit (.bool _) => .bool
  | .lit (.str _) => .str
  | .lit .unit => .unit
  | .var _ t | .topFn _ _ _ t | .prim _ _ _ t | .letIn _ _ _ _ t
  | .letMut _ _ _ _ t | .mutGet _ t | .ifElse _ _ _ t | .lam _ _ _ t
  | .app _ _ _ t | .recLit _ t | .recUpdate _ _ t | .field _ _ t
  | .variant _ _ t | .enumCtor _ _ _ t | .matchExpr _ _ t
  | .traitCall _ _ _ _ _ _ _ t | .perform _ _ _ t | .handle _ _ _ _ t
  | .resume _ t | .mask _ _ t | .tyLam _ _ t | .tyApp _ _ t => t
  | .mutSet _ _ _ => .unit

def extractFirstDumpField (target : String) : List (String × DumpTy) → Option (DumpTy × List (String × DumpTy))
  | [] => none
  | (l, t) :: rest =>
      if l == target then some (t, rest)
      else (extractFirstDumpField target rest).map (fun (ft, rem) => (ft, (l, t) :: rem))

def rebuildDumpRow (fields : List (String × DumpTy)) (tlOpt : Option Int) : DumpRow DumpTy :=
  let base : DumpRow DumpTy := match tlOpt with | some rv => .var rv | none => .empty
  fields.foldr (fun (l, t) acc => .extend l t acc) base

def stripPhantomDumpRow (r : DumpRow DumpTy) : DumpRow DumpTy :=
  let (items, tlOpt) := flattenDumpRow r
  rebuildDumpRow (items.filter (fun (l, _) => !isPhantomEffName l)) tlOpt

abbrev SchemeSubst := List (Int × DumpTy) × List (Int × DumpRow DumpTy)

mutual
  def unifySchemeTy (fuel : Nat) (flexTvs flexRvs : List Int)
      (patTy actualTy : DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeTy: fuel exhausted"
    | fuel' + 1 =>
        match patTy with
        | .var v =>
            match st.1.find? (fun (k, _) => k == v) with
            | some (_, boundTy) =>
                if dumpTyEq dumpTyFuel boundTy actualTy then .ok st
                else .error s!"schematic type variable {v} mismatch"
            | none =>
                if flexTvs.contains v then .ok ((v, actualTy) :: st.1, st.2)
                else if dumpTyEq dumpTyFuel (.var v) actualTy then .ok st
                else .error s!"rigid type variable {v} mismatch"
        | .int => if dumpTyEq dumpTyFuel .int actualTy then .ok st else .error "expected Int"
        | .int64 => if dumpTyEq dumpTyFuel .int64 actualTy then .ok st else .error "expected Int64"
        | .float => if dumpTyEq dumpTyFuel .float actualTy then .ok st else .error "expected Float"
        | .bool => if dumpTyEq dumpTyFuel .bool actualTy then .ok st else .error "expected Bool"
        | .str => if dumpTyEq dumpTyFuel .str actualTy then .ok st else .error "expected String"
        | .bytes => if dumpTyEq dumpTyFuel .bytes actualTy then .ok st else .error "expected Bytes"
        | .unit => if dumpTyEq dumpTyFuel .unit actualTy then .ok st else .error "expected Unit"
        | .region h => if dumpTyEq dumpTyFuel (.region h) actualTy then .ok st else .error "region mismatch"
        | .array pEl =>
            match actualTy with
            | .array aEl => unifySchemeTy fuel' flexTvs flexRvs pEl aEl st
            | _ => .error "expected Array"
        | .ref pH pEl =>
            match actualTy with
            | .ref aH aEl => do
                let st1 ← unifySchemeTy fuel' flexTvs flexRvs pH aH st
                unifySchemeTy fuel' flexTvs flexRvs pEl aEl st1
            | _ => .error "expected Ref"
        | .enumTy pNm pArgs =>
            match actualTy with
            | .enumTy aNm aArgs =>
                if pNm == aNm && pArgs.length == aArgs.length then
                  unifySchemeTys fuel' flexTvs flexRvs pArgs aArgs st
                else .error s!"expected enum {pNm}"
            | _ => .error s!"expected enum {pNm}"
        | .arrow pPs pRet pEff =>
            match actualTy with
            | .arrow aPs aRet aEff => do
                if pPs.length != aPs.length then
                  .error "arrow parameter count mismatch"
                let st1 ← unifySchemeTys fuel' flexTvs flexRvs pPs aPs st
                let st2 ← unifySchemeTy fuel' flexTvs flexRvs pRet aRet st1
                unifySchemeRow fuel' true flexTvs flexRvs (stripPhantomDumpRow pEff) (stripPhantomDumpRow aEff) st2
            | _ => .error "expected arrow type"
        | .forallTy pQs pPs pRet pEff =>
            match actualTy with
            | .forallTy aQs aPs aRet aEff => do
                if pQs.length != aQs.length || pPs.length != aPs.length then
                  .error "forall parameter count mismatch"
                let alpha := aQs.zip (pQs.map DumpTy.var)
                let aPs1 := aPs.map (substAlphaTy fuel' alpha)
                let aRet1 := substAlphaTy fuel' alpha aRet
                let aEff1 := substAlphaRow fuel' alpha aEff
                let flex1 := flexTvs.filter (fun v => !pQs.contains v)
                let st1 ← unifySchemeTys fuel' flex1 flexRvs pPs aPs1 st
                let st2 ← unifySchemeTy fuel' flex1 flexRvs pRet aRet1 st1
                unifySchemeRow fuel' true flex1 flexRvs (stripPhantomDumpRow pEff) (stripPhantomDumpRow aEff1) st2
            | _ => .error "expected forall type"
        | .record pRow =>
            match actualTy with
            | .record aRow => unifySchemeRow fuel' false flexTvs flexRvs pRow aRow st
            | _ => .error "expected record type"
        | .variant pRow =>
            match actualTy with
            | .variant aRow => unifySchemeRow fuel' false flexTvs flexRvs pRow aRow st
            | _ => .error "expected variant type"

  def unifySchemeTys (fuel : Nat) (flexTvs flexRvs : List Int)
      (pats actuals : List DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeTys: fuel exhausted"
    | fuel' + 1 =>
        match pats, actuals with
        | [], [] => .ok st
        | p :: ps, a :: as => do
            let st1 ← unifySchemeTy fuel' flexTvs flexRvs p a st
            unifySchemeTys fuel' flexTvs flexRvs ps as st1
        | _, _ => .error "schematic type list length mismatch"

  def unifySchemeRow (fuel : Nat) (isEff : Bool) (flexTvs flexRvs : List Int)
      (patRow actualRow : DumpRow DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeRow: fuel exhausted"
    | fuel' + 1 => do
        let (pFields, pTail) := flattenDumpRow patRow
        let (aFields, aTail) := flattenDumpRow actualRow
        let (st1, remA) ← pFields.foldlM (fun (curSt, curA) (l, pFt) => do
            match extractFirstDumpField l curA with
            | some (aFt, nextA) =>
                let nextSt ← unifySchemeTy fuel' flexTvs flexRvs pFt aFt curSt
                return (nextSt, nextA)
            | none => .error s!"missing row label '{l}'"
          ) (st, aFields)
        let remRow := rebuildDumpRow remA aTail
        match pTail with
        | none =>
            if isEff then
              if dumpEffCompat dumpTyFuel (substDumpRow dumpTyFuel st1.1 st1.2 patRow) actualRow then .ok st1
              else .error "closed effect row mismatch"
            else if remA.isEmpty && aTail.isNone then .ok st1
            else .error "unexpected extra fields in closed row"
        | some rv =>
            match st1.2.find? (fun (k, _) => k == rv) with
            | some (_, boundRow) =>
                let ok := if isEff then dumpEffCompat dumpTyFuel boundRow remRow else dumpRowEq dumpTyFuel boundRow remRow
                if ok then .ok st1 else .error s!"schematic row variable {rv} mismatch"
            | none =>
                if flexRvs.contains rv then .ok (st1.1, (rv, remRow) :: st1.2)
                else if remA.isEmpty && aTail == some rv then .ok st1
                else .error s!"rigid row variable {rv} mismatch"
end

mutual
  def collectTyVarsInTy (fuel : Nat) (t : DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match t with
        | .var id => if id ≥ 0 && !acc.contains id then acc ++ [id] else acc
        | .array el => collectTyVarsInTy fuel' el acc
        | .ref h inn => collectTyVarsInTy fuel' inn (collectTyVarsInTy fuel' h acc)
        | .enumTy _ as => as.foldl (fun a x => collectTyVarsInTy fuel' x a) acc
        | .arrow ps ret eff =>
            let a1 := ps.foldl (fun a x => collectTyVarsInTy fuel' x a) acc
            let a2 := collectTyVarsInTy fuel' ret a1
            collectTyVarsInRow fuel' eff a2
        | .forallTy qs ps ret eff =>
            let sub0 := ps.foldl (fun a x => collectTyVarsInTy fuel' x a) []
            let sub1 := collectTyVarsInTy fuel' ret sub0
            let sub := collectTyVarsInRow fuel' eff sub1
            sub.foldl (fun a v => if qs.contains v || a.contains v then a else a ++ [v]) acc
        | .record r | .variant r => collectTyVarsInRow fuel' r acc
        | _ => acc

  def collectTyVarsInRow (fuel : Nat) (r : DumpRow DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match r with
        | .empty | .var _ => acc
        | .extend _ ty tl => collectTyVarsInRow fuel' tl (collectTyVarsInTy fuel' ty acc)
end

mutual
  def collectRowVarsInTy (fuel : Nat) (t : DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match t with
        | .array el => collectRowVarsInTy fuel' el acc
        | .ref h inn => collectRowVarsInTy fuel' inn (collectRowVarsInTy fuel' h acc)
        | .enumTy _ as => as.foldl (fun a x => collectRowVarsInTy fuel' x a) acc
        | .arrow ps ret eff | .forallTy _ ps ret eff =>
            let a1 := ps.foldl (fun a x => collectRowVarsInTy fuel' x a) acc
            let a2 := collectRowVarsInTy fuel' ret a1
            collectRowVarsInRow fuel' eff a2
        | .record r | .variant r => collectRowVarsInRow fuel' r acc
        | _ => acc

  def collectRowVarsInRow (fuel : Nat) (r : DumpRow DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match r with
        | .empty => acc
        | .var rv => if rv ≥ 0 && !acc.contains rv then acc ++ [rv] else acc
        | .extend _ ty tl => collectRowVarsInRow fuel' tl (collectRowVarsInTy fuel' ty acc)
end

end Rowa.Check
