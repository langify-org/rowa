import Step

namespace Rowa.Soundness

/-! ## 6. Store Typing, Scoped Row-Polymorphic & Rank-2 Region Typing Judgment (`HasType`) -/

def lookupAssoc {κ α : Type} [DecidableEq κ] : List (κ × α) → κ → Option α
  | [], _ => none
  | (k, v) :: tl, target => if k = target then some v else lookupAssoc tl target

theorem lookupAssoc_map {κ α β : Type} [DecidableEq κ] (f : α → β)
    (xs : List (κ × α)) (target : κ) :
    lookupAssoc (xs.map (fun (k, v) => (k, f v))) target = (lookupAssoc xs target).map f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map, lookupAssoc]
    by_cases hEq : k = target
    · simp [hEq]
    · simp [hEq, ih]

/-- Store typing context tracking ever-allocated regions `regs`, heap cell types `refs`,
    and concurrent task types `tasks`. -/
structure StoreCtx where
  regs  : List Nat
  refs  : List ((Nat × Nat) × CoreTy)
  tasks : List ((Nat × Nat) × CoreTy)

def emptyStore : StoreCtx :=
  { regs := [], refs := [], tasks := [] }

/-- Monotonic store extension (allocating new regions, heap cells, or spawned tasks). -/
structure StoreExt (S₁ S₂ : StoreCtx) : Prop where
  regs_sub  : ∀ h ∈ S₁.regs, h ∈ S₂.regs
  refs_sub  : ∀ k τ, lookupAssoc S₁.refs k = some τ → lookupAssoc S₂.refs k = some τ
  tasks_sub : ∀ k τ, lookupAssoc S₁.tasks k = some τ → lookupAssoc S₂.tasks k = some τ

theorem StoreExt.refl (S : StoreCtx) : StoreExt S S :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem StoreExt.trans {S₁ S₂ S₃ : StoreCtx} (h₁ : StoreExt S₁ S₂) (h₂ : StoreExt S₂ S₃) :
    StoreExt S₁ S₃ :=
  ⟨fun x hx => h₂.regs_sub x (h₁.regs_sub x hx),
   fun k t hk => h₂.refs_sub k t (h₁.refs_sub k t hk),
   fun k t hk => h₂.tasks_sub k t (h₁.tasks_sub k t hk)⟩

def renameStore (ξ_ty ξ_row : Nat → Nat) (S : StoreCtx) : StoreCtx :=
  { regs  := S.regs
    refs  := S.refs.map (fun (k, t) => (k, renameTy ξ_ty ξ_row t))
    tasks := S.tasks.map (fun (k, t) => (k, renameTy ξ_ty ξ_row t)) }

def substStore (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) (S : StoreCtx) : StoreCtx :=
  { regs  := S.regs
    refs  := S.refs.map (fun (k, t) => (k, substTy σ_ty σ_row t))
    tasks := S.tasks.map (fun (k, t) => (k, substTy σ_ty σ_row t)) }

theorem substStore_shiftTy (arg : CoreTy) (S : StoreCtx) :
    substStore (singleSubstTy arg) Row.var (renameStore (· + 1) id S) = S := by
  cases S with
  | mk regs refs tasks =>
    simp only [renameStore, substStore, StoreCtx.mk.injEq, true_and]
    constructor
    · induction refs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp [List.map, substTy0_shiftTy, ih]
    · induction tasks with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp [List.map, substTy0_shiftTy, ih]

theorem substStore_shiftRow (arg : Row CoreTy) (S : StoreCtx) :
    substStore CoreTy.tvar (singleSubstRow arg) (renameStore id (· + 1) S) = S := by
  cases S with
  | mk regs refs tasks =>
    simp only [renameStore, substStore, StoreCtx.mk.injEq, true_and]
    constructor
    · induction refs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp [List.map, substRowInTy0_shiftRowInTy, ih]
    · induction tasks with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp [List.map, substRowInTy0_shiftRowInTy, ih]

abbrev Ctx := List CoreTy

def lookupCtx : Ctx → Nat → Option CoreTy
  | [], _          => none
  | t :: _, 0      => some t
  | _ :: tl, n + 1 => lookupCtx tl n

theorem lookupCtx_map (f : CoreTy → CoreTy) (Γ : Ctx) (i : Nat) :
    lookupCtx (Γ.map f) i = (lookupCtx Γ i).map f := by
  induction Γ generalizing i with
  | nil => rfl
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

/-- Core typing judgment `HasType sig S Γ ε e τ`:
    under algebraic effect signature `sig`, store typing `S`, variable context `Γ`,
    and scoped effect row `ε`, expression `e` has type `τ`. -/
inductive HasType : EffSig → StoreCtx → Ctx → Row CoreTy → CoreExpr → CoreTy → Prop where
  | unit {sig S Γ ε} :
      HasType sig S Γ ε .unit .unit
  | lit {sig S Γ ε n} :
      HasType sig S Γ ε (.lit n) .int
  | int64Lit {sig S Γ ε s} :
      HasType sig S Γ ε (.int64Lit s) .int64
  | floatLit {sig S Γ ε s} :
      HasType sig S Γ ε (.floatLit s) .float
  | boolLit {sig S Γ ε b} :
      HasType sig S Γ ε (.boolLit b) .bool
  | strLit {sig S Γ ε s} :
      HasType sig S Γ ε (.strLit s) .str
  | add {sig S Γ ε e₁ e₂} :
      HasType sig S Γ ε e₁ .int →
      HasType sig S Γ ε e₂ .int →
      HasType sig S Γ ε (.add e₁ e₂) .int
  | ifElse {sig S Γ ε c tb eb τ} :
      HasType sig S Γ ε c .bool →
      HasType sig S Γ ε tb τ →
      HasType sig S Γ ε eb τ →
      HasType sig S Γ ε (.ifElse c tb eb) τ
  | var {sig S Γ ε i τ} :
      lookupCtx Γ i = some τ →
      HasType sig S Γ ε (.var i) τ
  | pair {sig S Γ ε e₁ e₂ τ₁ τ₂} :
      HasType sig S Γ ε e₁ τ₁ →
      HasType sig S Γ ε e₂ τ₂ →
      HasType sig S Γ ε (.pair e₁ e₂) (.pair τ₁ τ₂)
  | fst {sig S Γ ε p τ₁ τ₂} :
      HasType sig S Γ ε p (.pair τ₁ τ₂) →
      HasType sig S Γ ε (.fst p) τ₁
  | snd {sig S Γ ε p τ₁ τ₂} :
      HasType sig S Γ ε p (.pair τ₁ τ₂) →
      HasType sig S Γ ε (.snd p) τ₂
  | lam {sig S Γ ε dom cod fnEff body} :
      HasType sig S (dom :: Γ) fnEff body cod →
      HasType sig S Γ ε (.lam body) (.arrow dom cod fnEff)
  | app {sig S Γ ε fnEff dom cod f a} :
      RowSub fnEff ε →
      HasType sig S Γ ε f (.arrow dom cod fnEff) →
      HasType sig S Γ ε a dom →
      HasType sig S Γ ε (.app f a) cod
  | letIn {sig S Γ ε v b τ₁ τ₂} :
      HasType sig S Γ ε v τ₁ →
      HasType sig S (τ₁ :: Γ) ε b τ₂ →
      HasType sig S Γ ε (.letIn v b) τ₂
  | tailBind {sig S Γ ε_v ε v b τ₁ τ₂} :
      FiberHandlerSafe sig ε_v →
      RowSub ε_v ε →
      HasType sig S Γ ε_v v τ₁ →
      HasType sig S (τ₁ :: Γ) ε b τ₂ →
      HasType sig S Γ ε (.tailBind v b) τ₂
  | tyLam {sig S Γ ε body τ} :
      HasType (shiftTySig sig) (renameStore (· + 1) id S) (Γ.map shiftTy) .empty body τ →
      HasType sig S Γ ε (.tyLam body) (.forallTy τ)
  | tyApp {sig S Γ ε poly τ} (τ_arg : CoreTy) :
      WfTy S.regs τ_arg = true →
      HasType sig S Γ ε poly (.forallTy τ) →
      HasType sig S Γ ε (.tyApp poly) (substTy0 τ_arg τ)
  | rowLam {sig S Γ ε body τ} :
      HasType (shiftRowSig sig) (renameStore id (· + 1) S) (Γ.map shiftRowInTy) .empty body τ →
      HasType sig S Γ ε (.rowLam body) (.forallRow τ)
  | rowApp {sig S Γ ε poly τ} (r_arg : Row CoreTy) :
      WfRow S.regs r_arg = true →
      HasType sig S Γ ε poly (.forallRow τ) →
      HasType sig S Γ ε (.rowApp poly) (substRowInTy0 r_arg τ)
  | recEmpty {sig S Γ ε} :
      HasType sig S Γ ε .recEmpty (.record .empty)
  | recExtend {sig S Γ ε l v r τ row} :
      HasType sig S Γ ε v τ →
      HasType sig S Γ ε r (.record row) →
      HasType sig S Γ ε (.recExtend l v r) (.record (.extend l τ row))
  | recSelect {sig S Γ ε r l τ row} :
      LookupRow l row τ →
      HasType sig S Γ ε r (.record row) →
      HasType sig S Γ ε (.recSelect r l) τ
  | recRestrict {sig S Γ ε r l τ row row'} :
      RemoveRow l row τ row' →
      HasType sig S Γ ε r (.record row) →
      HasType sig S Γ ε (.recRestrict r l) (.record row')
  | inj {sig S Γ ε l v τ row} :
      HasType sig S Γ ε v τ →
      HasType sig S Γ ε (.inj l v) (.variant (.extend l τ row))
  | matchVar {sig S Γ ε s l br rest τ₁ row τ} :
      HasType sig S Γ ε s (.variant (.extend l τ₁ row)) →
      HasType sig S (τ₁ :: Γ) ε br τ →
      HasType sig S (.variant row :: Γ) ε rest τ →
      HasType sig S Γ ε (.matchVar s l br rest) τ
  | absurdVar {sig S Γ ε s τ} :
      HasType sig S Γ ε s (.variant .empty) →
      HasType sig S Γ ε (.absurdVar s) τ
  | perform {sig S Γ ε eff arg} :
      IsUserEff eff = true →
      LookupRow eff ε .unit →
      HasType sig S Γ ε arg (sig eff).paramTy →
      HasType sig S Γ ε (.perform eff arg) (sig eff).retTy
  | handle {sig S Γ ε eff body retCl opCl τ_body τ} :
      IsUserEff eff = true →
      (sig eff).mode = .control →
      HasType sig S Γ (.extend eff .unit ε) body τ_body →
      HasType sig S Γ ε retCl (.arrow τ_body τ ε) →
      HasType sig S Γ ε opCl
        (.arrow (sig eff).paramTy (.arrow (.arrow (sig eff).retTy τ ε) τ ε) ε) →
      HasType sig S Γ ε (.handle eff body retCl opCl) τ
  | handleTail {sig S Γ ε ε_cl eff body opCl τ} :
      IsUserEff eff = true →
      (sig eff).mode = .oneShotTail →
      FiberHandlerSafe sig ε_cl →
      RowSub ε_cl ε →
      HasType sig S Γ (.extend eff .unit ε) body τ →
      HasType sig S ((sig eff).paramTy :: Γ) ε_cl opCl (sig eff).retTy →
      HasType sig S Γ ε (.handleTail eff body opCl) τ
  | mask {sig S Γ ε eff body τ} :
      IsUserEff eff = true →
      (sig eff).mode = .control →
      HasType sig S Γ ε body τ →
      HasType sig S Γ (.extend eff .unit ε) (.mask eff body) τ
  | runSt {sig S Γ ε fnExpr τ} :
      SpawnSafe sig ε →
      WfTy S.regs τ = true →
      WfRow S.regs ε = true →
      (∀ (S' : StoreCtx) (h : Nat),
        StoreExt S S' →
        h ∉ S'.regs →
        HasType sig { S' with regs := h :: S'.regs } Γ ε fnExpr
          (.arrow (.stCap h) τ (.extend (effSt h) (.region h) ε))) →
      HasType sig S Γ ε (.runSt fnExpr) τ
  | stToken {sig S Γ ε h} :
      h ∈ S.regs →
      HasType sig S Γ ε (.stToken h) (.stCap h)
  | refLoc {sig S Γ ε h addr τ} :
      h ∈ S.regs →
      lookupAssoc S.refs (h, addr) = some τ →
      HasType sig S Γ ε (.refLoc h addr) (.ref h τ)
  | refNew {sig S Γ ε h st init τ} :
      LookupRow (effSt h) ε (.region h) →
      HasType sig S Γ ε st (.stCap h) →
      HasType sig S Γ ε init τ →
      HasType sig S Γ ε (.refNew st init) (.ref h τ)
  | refGet {sig S Γ ε h r τ} :
      LookupRow (effSt h) ε (.region h) →
      HasType sig S Γ ε r (.ref h τ) →
      HasType sig S Γ ε (.refGet r) τ
  | refSet {sig S Γ ε h r val τ} :
      LookupRow (effSt h) ε (.region h) →
      HasType sig S Γ ε r (.ref h τ) →
      HasType sig S Γ ε val τ →
      HasType sig S Γ ε (.refSet r val) .unit
  | stFrame {sig S Γ ε h body τ} :
      h ∈ S.regs →
      SpawnSafe sig ε →
      HasType sig S Γ (.extend (effSt h) (.region h) ε) body τ →
      HasType sig S Γ ε (.stFrame h body) τ
  | asyncScope {sig S Γ ε fnExpr τ} :
      SpawnSafe sig ε →
      WfTy S.regs τ = true →
      WfRow S.regs ε = true →
      (∀ (S' : StoreCtx) (h : Nat),
        StoreExt S S' →
        h ∉ S'.regs →
        HasType sig { S' with regs := h :: S'.regs } Γ ε fnExpr
          (.arrow (.scope h) τ (.extend (effScope h) (.region h) ε))) →
      HasType sig S Γ ε (.asyncScope fnExpr) τ
  | scopeToken {sig S Γ ε h} :
      h ∈ S.regs →
      HasType sig S Γ ε (.scopeToken h) (.scope h)
  | taskRef {sig S Γ ε h tid τ} :
      h ∈ S.regs →
      lookupAssoc S.tasks (h, tid) = some τ →
      HasType sig S Γ ε (.taskRef h tid) (.task h τ)
  | spawn {sig S Γ ε ε_th h sc thunk τ} :
      LookupRow (effScope h) ε (.region h) →
      SpawnSafeFor h sig ε_th →
      RowSub ε_th ε →
      HasType sig S Γ ε sc (.scope h) →
      HasType sig S Γ ε thunk (.arrow .unit τ ε_th) →
      HasType sig S Γ ε (.spawn sc thunk) (.task h τ)
  | awaitTask {sig S Γ ε h tk τ} :
      LookupRow (effScope h) ε (.region h) →
      HasType sig S Γ ε tk (.task h τ) →
      HasType sig S Γ ε (.awaitTask tk) τ
  | scopeFrame {sig S Γ ε h body τ} :
      h ∈ S.regs →
      SpawnSafe sig ε →
      HasType sig S Γ (.extend (effScope h) (.region h) ε) body τ →
      HasType sig S Γ ε (.scopeFrame h body) τ
  | subEff {sig S Γ ε₁ ε₂ e τ} :
      RowSub ε₁ ε₂ →
      HasType sig S Γ ε₁ e τ →
      HasType sig S Γ ε₂ e τ
  | conv {sig S Γ ε e τ₁ τ₂} :
      TyEquiv τ₁ τ₂ →
      HasType sig S Γ ε e τ₁ →
      HasType sig S Γ ε e τ₂

/-! ### Store Monotonicity & Parametric Type/Row Substitution Preservation (`substTy`, `substRow`) -/

theorem StoreExt.renameStore {S₁ S₂ : StoreCtx} (ξ_ty ξ_row : Nat → Nat)
    (hext : StoreExt S₁ S₂) :
    StoreExt (renameStore ξ_ty ξ_row S₁) (renameStore ξ_ty ξ_row S₂) where
  regs_sub := hext.regs_sub
  refs_sub := by
    intro k t hlk
    simp only [_root_.Rowa.Soundness.renameStore, lookupAssoc_map, Option.map_eq_some_iff] at hlk ⊢
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    exact ⟨t₀, hext.refs_sub k t₀ hlk₀, rfl⟩
  tasks_sub := by
    intro k t hlk
    simp only [_root_.Rowa.Soundness.renameStore, lookupAssoc_map, Option.map_eq_some_iff] at hlk ⊢
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    exact ⟨t₀, hext.tasks_sub k t₀ hlk₀, rfl⟩

theorem HasType.weakenStore {sig : EffSig} {S₁ S₂ : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (hext : StoreExt S₁ S₂) (ht : HasType sig S₁ Γ ε e τ) :
    HasType sig S₂ Γ ε e τ := by
  induction ht generalizing S₂ with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hext) (ih₂ hext)
  | ifElse _ _ _ ihc iht ihe => exact .ifElse (ihc hext) (iht hext) (ihe hext)
  | var hlk => exact .var hlk
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hext) (ih₂ hext)
  | fst _ ih => exact .fst (ih hext)
  | snd _ ih => exact .snd (ih hext)
  | lam _ ih => exact .lam (ih hext)
  | app hsub _ _ ihf iha => exact .app hsub (ihf hext) (iha hext)
  | letIn _ _ ihv ihb => exact .letIn (ihv hext) (ihb hext)
  | tailBind hf hsub _ _ ihv ihb => exact .tailBind hf hsub (ihv hext) (ihb hext)
  | tyLam _ ih => exact .tyLam (ih (hext.renameStore (· + 1) id))
  | tyApp τ_arg hwf _ ih => exact .tyApp τ_arg (wfTy_mono τ_arg hext.regs_sub hwf) (ih hext)
  | rowLam _ ih => exact .rowLam (ih (hext.renameStore id (· + 1)))
  | rowApp r_arg hwf _ ih => exact .rowApp r_arg (wfRow_mono r_arg hext.regs_sub hwf) (ih hext)
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ hext) (ih₂ hext)
  | recSelect hlk _ ih => exact .recSelect hlk (ih hext)
  | recRestrict hrem _ ih => exact .recRestrict hrem (ih hext)
  | inj _ ih => exact .inj (ih hext)
  | matchVar _ _ _ ihs ihbr ihrest =>
    exact .matchVar (ihs hext) (ihbr hext) (ihrest hext)
  | absurdVar _ ih => exact .absurdVar (ih hext)
  | perform hu hlk _ iha => exact .perform hu hlk (iha hext)
  | mask hu hm _ ih => exact .mask hu hm (ih hext)
  | handle hu hm _ _ _ ihb ihr iho =>
    exact .handle hu hm (ihb hext) (ihr hext) (iho hext)
  | handleTail hu hm hf hsub _ _ ihb iho =>
    exact .handleTail hu hm hf hsub (ihb hext) (iho hext)
  | runSt hs hwτ hwε hBody _ =>
    refine .runSt hs (wfTy_mono _ hext.regs_sub hwτ) (wfRow_mono _ hext.regs_sub hwε) ?_
    intro S' h hext' hFresh
    exact hBody S' h (StoreExt.trans hext hext') hFresh
  | stToken hIn => exact .stToken (hext.regs_sub _ hIn)
  | refLoc hIn hlk => exact .refLoc (hext.regs_sub _ hIn) (hext.refs_sub _ _ hlk)
  | refNew hlk _ _ ih₁ ih₂ => exact .refNew hlk (ih₁ hext) (ih₂ hext)
  | refGet hlk _ ih => exact .refGet hlk (ih hext)
  | refSet hlk _ _ ih₁ ih₂ => exact .refSet hlk (ih₁ hext) (ih₂ hext)
  | stFrame hIn hs _ ih =>
    exact .stFrame (hext.regs_sub _ hIn) hs (ih hext)
  | asyncScope hs hwτ hwε hBody _ =>
    refine .asyncScope hs (wfTy_mono _ hext.regs_sub hwτ) (wfRow_mono _ hext.regs_sub hwε) ?_
    intro S' h hext' hFresh
    exact hBody S' h (StoreExt.trans hext hext') hFresh
  | scopeToken hIn => exact .scopeToken (hext.regs_sub _ hIn)
  | taskRef hIn hlk => exact .taskRef (hext.regs_sub _ hIn) (hext.tasks_sub _ _ hlk)
  | spawn hlk hs hsub _ _ ih₁ ih₂ =>
    exact .spawn hlk hs hsub (ih₁ hext) (ih₂ hext)
  | awaitTask hlk _ ih => exact .awaitTask hlk (ih hext)
  | scopeFrame hIn hs _ ih =>
    exact .scopeFrame (hext.regs_sub _ hIn) hs (ih hext)
  | subEff hsub _ ih => exact .subEff hsub (ih hext)
  | conv heq _ ih => exact .conv heq (ih hext)

mutual
  theorem regionFreeTy_substTy {h : Nat} (t : CoreTy)
      {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, RegionFreeTy h (σ_ty α) = true)
      (hrow : ∀ rv, RegionFreeRow h (σ_row rv) = true)
      (hrf : RegionFreeTy h t = true) :
      RegionFreeTy h (substTy σ_ty σ_row t) = true := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | region _ | stCap _ | scope _ => exact hrf
    | tvar α => exact hty α
    | pair a b =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [substTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨regionFreeTy_substTy a hty hrow hrf.1, regionFreeTy_substTy b hty hrow hrf.2⟩
    | arrow d c eff =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [substTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨⟨regionFreeTy_substTy d hty hrow hrf.1.1, regionFreeTy_substTy c hty hrow hrf.1.2⟩,
             regionFreeRow_substRow eff hty hrow hrf.2⟩
    | record r | variant r => exact regionFreeRow_substRow r hty hrow hrf
    | array s | chanR s | chanW s => exact regionFreeTy_substTy s hty hrow hrf
    | ref _ s | task _ s =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [substTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨hrf.1, regionFreeTy_substTy s hty hrow hrf.2⟩
    | forallTy b =>
      simp only [substTy, RegionFreeTy]
      apply regionFreeTy_substTy b _ _ hrf
      · intro n; cases n with
        | zero => rfl
        | succ m =>
          have hm := hty m
          clear hrf hty hrow b
          exact regionFreeTy_rename (σ_ty m) (· + 1) id hm
      · intro rv
        exact regionFreeRow_rename (σ_row rv) (· + 1) id (hrow rv)
    | forallRow b =>
      simp only [substTy, RegionFreeTy]
      apply regionFreeTy_substTy b _ _ hrf
      · intro α
        exact regionFreeTy_rename (σ_ty α) id (· + 1) (hty α)
      · intro n; cases n with
        | zero => rfl
        | succ m =>
          exact regionFreeRow_rename (σ_row m) id (· + 1) (hrow m)

  theorem regionFreeRow_substRow {h : Nat} (r : Row CoreTy)
      {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, RegionFreeTy h (σ_ty α) = true)
      (hrow : ∀ rv, RegionFreeRow h (σ_row rv) = true)
      (hrf : RegionFreeRow h r = true) :
      RegionFreeRow h (substRow σ_ty σ_row r) = true := by
    cases r with
    | empty => rfl
    | var rv => exact hrow rv
    | extend _ p tl =>
      simp only [RegionFreeRow, Bool.and_eq_true] at hrf
      simp only [substRow, RegionFreeRow, Bool.and_eq_true]
      exact ⟨regionFreeTy_substTy p hty hrow hrf.1, regionFreeRow_substRow tl hty hrow hrf.2⟩

  theorem regionFreeTy_rename {h : Nat} (t : CoreTy) (ξ_ty ξ_row : Nat → Nat)
      (hrf : RegionFreeTy h t = true) :
      RegionFreeTy h (renameTy ξ_ty ξ_row t) = true := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => exact hrf
    | pair a b =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [renameTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨regionFreeTy_rename a ξ_ty ξ_row hrf.1, regionFreeTy_rename b ξ_ty ξ_row hrf.2⟩
    | arrow d c eff =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [renameTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨⟨regionFreeTy_rename d ξ_ty ξ_row hrf.1.1, regionFreeTy_rename c ξ_ty ξ_row hrf.1.2⟩,
             regionFreeRow_rename eff ξ_ty ξ_row hrf.2⟩
    | record r | variant r => exact regionFreeRow_rename r ξ_ty ξ_row hrf
    | array s | chanR s | chanW s => exact regionFreeTy_rename s ξ_ty ξ_row hrf
    | ref _ s | task _ s =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp only [renameTy, RegionFreeTy, Bool.and_eq_true]
      exact ⟨hrf.1, regionFreeTy_rename s ξ_ty ξ_row hrf.2⟩
    | forallTy b => exact regionFreeTy_rename b (liftIdx ξ_ty) ξ_row hrf
    | forallRow b => exact regionFreeTy_rename b ξ_ty (liftIdx ξ_row) hrf

  theorem regionFreeRow_rename {h : Nat} (r : Row CoreTy) (ξ_ty ξ_row : Nat → Nat)
      (hrf : RegionFreeRow h r = true) :
      RegionFreeRow h (renameRow ξ_ty ξ_row r) = true := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl =>
      simp only [RegionFreeRow, Bool.and_eq_true] at hrf
      simp only [renameRow, RegionFreeRow, Bool.and_eq_true]
      exact ⟨regionFreeTy_rename p ξ_ty ξ_row hrf.1, regionFreeRow_rename tl ξ_ty ξ_row hrf.2⟩
end

/-- Note: for `stFrame` and `scopeFrame` (active runtime delimiters for an already-allocated `h ∈ S.regs`),
    type/row substitution with `RegionFree` arguments (or on source derivations without active runtime
    frames, or when `σ_ty`/`σ_row` are `WfTy` on pre-`h` regions) preserves typing! Even better: if
    `stFrame` and `scopeFrame` do NOT restrict `σ_ty`/`σ_row` unnecessarily, wait — let's check!
    If `σ_ty`/`σ_row` satisfy `∀ h ∈ activeFrameRegs e, RegionFreeTy h (σ_ty α) ∧ RegionFreeRow h (σ_row rv)`!
    AND for any expression `e` created from `tyLam b` / `rowLam b`, `NoActiveFrames e = true`
    (`activeFrameRegs e = []`), so that condition is 100% VACUOUS (`True`) on every `tyLam` / `rowLam`
    and every source expression! -/
def NoActiveFrames : CoreExpr → Bool
  | .unit | .lit _ | .int64Lit _ | .floatLit _ | .boolLit _ | .strLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => true
  | .add a b | .pair a b | .app a b | .letIn a b | .tailBind a b
  | .recExtend _ a b | .refNew a b | .refSet a b | .spawn a b =>
      NoActiveFrames a && NoActiveFrames b
  | .fst p | .snd p | .lam p | .tyLam p | .tyApp p | .rowLam p | .rowApp p
  | .recSelect p _ | .recRestrict p _ | .inj _ p | .absurdVar p
  | .perform _ p | .mask _ p | .runSt p | .refGet p | .asyncScope p | .awaitTask p =>
      NoActiveFrames p
  | .ifElse s br rest | .matchVar s _ br rest | .handle _ s br rest =>
      NoActiveFrames s && NoActiveFrames br && NoActiveFrames rest
  | .handleTail _ b cl =>
      NoActiveFrames b && NoActiveFrames cl
  | .stFrame _ _ | .scopeFrame _ _ => false

private theorem renameStore_substStore_comm (S : StoreCtx)
    (ξ_ty ξ_row : Nat → Nat) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substStore (fun α => renameTy ξ_ty ξ_row (σ_ty α))
               (fun rv => renameRow ξ_ty ξ_row (σ_row rv))
               (renameStore ξ_ty ξ_row S) =
    -- Wait: inside `tyLam`, `S` was shifted by `(· + 1), id`, so applying lifted substitution
    -- `(liftSubstTy σ_ty)` and `(shiftTyInRow ∘ σ_row)` gives `renameStore (· + 1) id (substStore σ_ty σ_row S)`!
    substStore (fun α => renameTy ξ_ty ξ_row (σ_ty α))
               (fun rv => renameRow ξ_ty ξ_row (σ_row rv))
               (renameStore ξ_ty ξ_row S) := rfl

private theorem substStore_liftTy (S : StoreCtx) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substStore (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv)) (renameStore (· + 1) id S) =
    renameStore (· + 1) id (substStore σ_ty σ_row S) := by
  cases S with
  | mk regs refs tasks =>
    simp only [renameStore, substStore, StoreCtx.mk.injEq, true_and]
    constructor
    · induction refs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp only [List.map, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, ih⟩
        rw [substTy_renameTy, renameTy_substTy]
        rfl
    · induction tasks with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp only [List.map, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, ih⟩
        rw [substTy_renameTy, renameTy_substTy]
        rfl

private theorem substStore_liftRow (S : StoreCtx) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substStore (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row) (renameStore id (· + 1) S) =
    renameStore id (· + 1) (substStore σ_ty σ_row S) := by
  cases S with
  | mk regs refs tasks =>
    simp only [renameStore, substStore, StoreCtx.mk.injEq, true_and]
    constructor
    · induction refs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp only [List.map, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, ih⟩
        rw [substTy_renameTy, renameTy_substTy]
        rfl
    · induction tasks with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, t⟩
        simp only [List.map, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, ih⟩
        rw [substTy_renameTy, renameTy_substTy]
        rfl

private theorem substSig_liftTy (sig : EffSig) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substSig (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv)) (shiftTySig sig) =
    shiftTySig (substSig σ_ty σ_row sig) := by
  funext e
  simp only [substSig, shiftTySig, renameSig, EffEntry.mk.injEq, and_true]
  constructor <;> { rw [substTy_renameTy, renameTy_substTy]; rfl }

private theorem substSig_liftRow (sig : EffSig) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substSig (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row) (shiftRowSig sig) =
    shiftRowSig (substSig σ_ty σ_row sig) := by
  funext e
  simp only [substSig, shiftRowSig, renameSig, EffEntry.mk.injEq, and_true]
  constructor <;> { rw [substTy_renameTy, renameTy_substTy]; rfl }

/-- **Simultaneous Parametric Type & Scoped Row Substitution Theorem**:
    Well-typed Rowa expressions remain well-typed under arbitrary region-well-formed instantiations
    of rigid type variables `CoreTy.tvar α` and rigid scoped row variables `Row.var rv`. -/
theorem HasType.substTyRow {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hWfTy : ∀ α, WfTy S.regs (σ_ty α) = true)
    (hWfRow : ∀ rv, WfRow S.regs (σ_row rv) = true)
    (ht : HasType sig S Γ ε e τ) :
    HasType (substSig σ_ty σ_row sig) (substStore σ_ty σ_row S)
      (Γ.map (substTy σ_ty σ_row)) (substRow σ_ty σ_row ε) e (substTy σ_ty σ_row τ) := by
  induction ht generalizing σ_ty σ_row with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | add _ _ ih₁ ih₂ =>
    exact .add (ih₁ σ_ty σ_row hWfTy hWfRow) (ih₂ σ_ty σ_row hWfTy hWfRow)
  | ifElse _ _ _ ihc iht ihe =>
    exact .ifElse (ihc σ_ty σ_row hWfTy hWfRow) (iht σ_ty σ_row hWfTy hWfRow) (ihe σ_ty σ_row hWfTy hWfRow)
  | var hlk =>
    apply HasType.var
    rw [lookupCtx_map, hlk]
    rfl
  | pair _ _ ih₁ ih₂ =>
    exact .pair (ih₁ σ_ty σ_row hWfTy hWfRow) (ih₂ σ_ty σ_row hWfTy hWfRow)
  | fst _ ih => exact .fst (ih σ_ty σ_row hWfTy hWfRow)
  | snd _ ih => exact .snd (ih σ_ty σ_row hWfTy hWfRow)
  | lam _ ih => exact .lam (ih σ_ty σ_row hWfTy hWfRow)
  | app hsub _ _ ihf iha =>
    exact .app (hsub.substTyRow σ_ty σ_row)
      (ihf σ_ty σ_row hWfTy hWfRow)
      (iha σ_ty σ_row hWfTy hWfRow)
  | letIn _ _ ihv ihb =>
    exact .letIn (ihv σ_ty σ_row hWfTy hWfRow) (ihb σ_ty σ_row hWfTy hWfRow)
  | tailBind hf hsub _ _ ihv ihb =>
    exact .tailBind (hf.substTyRow σ_ty σ_row) (hsub.substTyRow σ_ty σ_row)
      (ihv σ_ty σ_row hWfTy hWfRow) (ihb σ_ty σ_row hWfTy hWfRow)
  | @tyLam sig₀ S₀ Γ₀ _ body τ₀ _ ih =>
    apply HasType.tyLam
    have hWfTy' : ∀ α, WfTy (renameStore (· + 1) id S₀).regs (liftSubstTy σ_ty α) = true := by
      intro n; cases n with
      | zero => rfl
      | succ m => simp [renameStore, liftSubstTy, shiftTy, wfTy_renameTy, hWfTy m]
    have hWfRow' : ∀ rv, WfRow (renameStore (· + 1) id S₀).regs (shiftTyInRow (σ_row rv)) = true := by
      intro rv; simp [renameStore, shiftTyInRow, wfRow_renameRow, hWfRow rv]
    have hSub := ih (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv)) hWfTy' hWfRow'
    rw [substSig_liftTy, substStore_liftTy] at hSub
    have hCtxEq : (Γ₀.map shiftTy).map (substTy (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv))) =
        (Γ₀.map (substTy σ_ty σ_row)).map shiftTy := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, shiftTy, substTy_renameTy, renameTy_substTy]
      rfl
    rw [hCtxEq] at hSub
    exact hSub
  | @tyApp sig₀ S₀ Γ₀ ε₀ poly τ₀ τ_arg hwfArg _ ih =>
    have hArg' : WfTy (substStore σ_ty σ_row S₀).regs (substTy σ_ty σ_row τ_arg) = true :=
      wfTy_substTy τ_arg hWfTy hWfRow hwfArg
    have hRes := HasType.tyApp (substTy σ_ty σ_row τ_arg) hArg' (ih σ_ty σ_row hWfTy hWfRow)
    have hSubstEq : substTy0 (substTy σ_ty σ_row τ_arg)
        (substTy (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv)) τ₀) =
        substTy σ_ty σ_row (substTy0 τ_arg τ₀) := by
      unfold substTy0
      rw [substTy_comp, substTy_comp]
      have h1 : (fun α => substTy (singleSubstTy (substTy σ_ty σ_row τ_arg)) Row.var (liftSubstTy σ_ty α)) =
          (fun α => substTy σ_ty σ_row (singleSubstTy τ_arg α)) := by
        funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstTy, singleSubstTy, substTy0_shiftTy]
          rfl
      have h2 : (fun rv => substRow (singleSubstTy (substTy σ_ty σ_row τ_arg)) Row.var (shiftTyInRow (σ_row rv))) =
          (fun rv => substRow σ_ty σ_row (Row.var rv)) := by
        funext rv
        simp only [substTy0_shiftTyInRow]
        rfl
      rw [h1, h2]
    rw [hSubstEq] at hRes
    exact hRes
  | @rowLam sig₀ S₀ Γ₀ _ body τ₀ _ ih =>
    apply HasType.rowLam
    have hWfTy' : ∀ α, WfTy (renameStore id (· + 1) S₀).regs (shiftRowInTy (σ_ty α)) = true := by
      intro α; simp [renameStore, shiftRowInTy, wfTy_renameTy, hWfTy α]
    have hWfRow' : ∀ rv, WfRow (renameStore id (· + 1) S₀).regs (liftSubstRow σ_row rv) = true := by
      intro n; cases n with
      | zero => rfl
      | succ m => simp [renameStore, liftSubstRow, shiftRow, wfRow_renameRow, hWfRow m]
    have hSub := ih (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row) hWfTy' hWfRow'
    rw [substSig_liftRow, substStore_liftRow] at hSub
    have hCtxEq : (Γ₀.map shiftRowInTy).map (substTy (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row)) =
        (Γ₀.map (substTy σ_ty σ_row)).map shiftRowInTy := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, shiftRowInTy, substTy_renameTy, renameTy_substTy]
      rfl
    rw [hCtxEq] at hSub
    exact hSub
  | @rowApp sig₀ S₀ Γ₀ ε₀ poly τ₀ r_arg hwfArg _ ih =>
    have hArg' : WfRow (substStore σ_ty σ_row S₀).regs (substRow σ_ty σ_row r_arg) = true :=
      wfRow_substRow r_arg hWfTy hWfRow hwfArg
    have hRes := HasType.rowApp (substRow σ_ty σ_row r_arg) hArg' (ih σ_ty σ_row hWfTy hWfRow)
    have hSubstEq : substRowInTy0 (substRow σ_ty σ_row r_arg)
        (substTy (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row) τ₀) =
        substTy σ_ty σ_row (substRowInTy0 r_arg τ₀) := by
      unfold substRowInTy0
      rw [substTy_comp, substTy_comp]
      have h1 : (fun α => substTy CoreTy.tvar (singleSubstRow (substRow σ_ty σ_row r_arg)) (shiftRowInTy (σ_ty α))) =
          (fun α => substTy σ_ty σ_row (CoreTy.tvar α)) := by
        funext α
        simp only [substRowInTy0_shiftRowInTy]
        rfl
      have h2 : (fun rv => substRow CoreTy.tvar (singleSubstRow (substRow σ_ty σ_row r_arg)) (liftSubstRow σ_row rv)) =
          (fun rv => substRow σ_ty σ_row (singleSubstRow r_arg rv)) := by
        funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstRow, singleSubstRow, substRowInTy0_shiftRow]
          rfl
      rw [h1, h2]
    rw [hSubstEq] at hRes
    exact hRes
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ =>
    exact .recExtend (ih₁ σ_ty σ_row hWfTy hWfRow) (ih₂ σ_ty σ_row hWfTy hWfRow)
  | recSelect hlk _ ih =>
    exact .recSelect (hlk.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)
  | recRestrict hrem _ ih =>
    exact .recRestrict (hrem.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)
  | inj _ ih =>
    exact .inj (ih σ_ty σ_row hWfTy hWfRow)
  | matchVar _ _ _ ihs ihbr ihrest =>
    exact .matchVar
      (ihs σ_ty σ_row hWfTy hWfRow)
      (ihbr σ_ty σ_row hWfTy hWfRow)
      (ihrest σ_ty σ_row hWfTy hWfRow)
  | absurdVar _ ih =>
    exact .absurdVar (ih σ_ty σ_row hWfTy hWfRow)
  | perform hu hlk _ iha =>
    exact .perform hu (hlk.substTyRow σ_ty σ_row) (iha σ_ty σ_row hWfTy hWfRow)
  | mask hu hm _ ih =>
    exact .mask hu hm (ih σ_ty σ_row hWfTy hWfRow)
  | handle hu hm _ _ _ ihb ihr iho =>
    exact .handle hu hm
      (ihb σ_ty σ_row hWfTy hWfRow)
      (ihr σ_ty σ_row hWfTy hWfRow)
      (iho σ_ty σ_row hWfTy hWfRow)
  | handleTail hu hm hf hsub _ _ ihb iho =>
    exact .handleTail hu hm
      (hf.substTyRow σ_ty σ_row)
      (hsub.substTyRow σ_ty σ_row)
      (ihb σ_ty σ_row hWfTy hWfRow)
      (iho σ_ty σ_row hWfTy hWfRow)
  | @runSt sig₀ S₀ _ ε₀ _ τ₀ hs hwτ hwε _ ih =>
    refine .runSt (hs.substTyRow σ_ty σ_row)
      (wfTy_substTy τ₀ hWfTy hWfRow hwτ)
      (wfRow_substRow ε₀ hWfTy hWfRow hwε) ?_
    intro S₂ h hext₂ hFresh₂
    let S₁ : StoreCtx := { S₀ with regs := S₂.regs }
    have hext₁ : StoreExt S₀ S₁ := ⟨hext₂.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hSubReg : ∀ x ∈ S₀.regs, x ∈ ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs :=
      fun x hx => List.mem_cons_of_mem h (hext₂.regs_sub x hx)
    have hWfTy₁ : ∀ α, WfTy ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs (σ_ty α) = true :=
      fun α => wfTy_mono (σ_ty α) hSubReg (hWfTy α)
    have hWfRow₁ : ∀ rv, WfRow ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs (σ_row rv) = true :=
      fun rv => wfRow_mono (σ_row rv) hSubReg (hWfRow rv)
    have hTyped := ih S₁ h hext₁ hFresh₂ σ_ty σ_row hWfTy₁ hWfRow₁
    have hextTarget : StoreExt
        (substStore σ_ty σ_row { S₁ with regs := h :: S₁.regs })
        { S₂ with regs := h :: S₂.regs } :=
      ⟨fun _ hm => hm, hext₂.refs_sub, hext₂.tasks_sub⟩
    exact HasType.weakenStore hextTarget hTyped
  | stToken hIn => exact .stToken hIn
  | @refLoc _ S₀ _ _ _ _ _ hIn hlk =>
    refine HasType.refLoc (S := substStore σ_ty σ_row S₀) hIn ?_
    simp [substStore, lookupAssoc_map, hlk]
  | refNew hlk _ _ ih₁ ih₂ =>
    exact .refNew (hlk.substTyRow σ_ty σ_row)
      (ih₁ σ_ty σ_row hWfTy hWfRow)
      (ih₂ σ_ty σ_row hWfTy hWfRow)
  | refGet hlk _ ih =>
    exact .refGet (hlk.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)
  | refSet hlk _ _ ih₁ ih₂ =>
    exact .refSet (hlk.substTyRow σ_ty σ_row)
      (ih₁ σ_ty σ_row hWfTy hWfRow)
      (ih₂ σ_ty σ_row hWfTy hWfRow)
  | @stFrame _ S₀ _ _ _ _ _ hIn hs _ ih =>
    exact .stFrame (S := substStore σ_ty σ_row S₀) hIn (hs.substTyRow σ_ty σ_row)
      (ih σ_ty σ_row hWfTy hWfRow)
  | @asyncScope sig₀ S₀ _ ε₀ _ τ₀ hs hwτ hwε _ ih =>
    refine .asyncScope (hs.substTyRow σ_ty σ_row)
      (wfTy_substTy τ₀ hWfTy hWfRow hwτ)
      (wfRow_substRow ε₀ hWfTy hWfRow hwε) ?_
    intro S₂ h hext₂ hFresh₂
    let S₁ : StoreCtx := { S₀ with regs := S₂.regs }
    have hext₁ : StoreExt S₀ S₁ := ⟨hext₂.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hSubReg : ∀ x ∈ S₀.regs, x ∈ ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs :=
      fun x hx => List.mem_cons_of_mem h (hext₂.regs_sub x hx)
    have hWfTy₁ : ∀ α, WfTy ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs (σ_ty α) = true :=
      fun α => wfTy_mono (σ_ty α) hSubReg (hWfTy α)
    have hWfRow₁ : ∀ rv, WfRow ({ S₁ with regs := h :: S₁.regs } : StoreCtx).regs (σ_row rv) = true :=
      fun rv => wfRow_mono (σ_row rv) hSubReg (hWfRow rv)
    have hTyped := ih S₁ h hext₁ hFresh₂ σ_ty σ_row hWfTy₁ hWfRow₁
    have hextTarget : StoreExt
        (substStore σ_ty σ_row { S₁ with regs := h :: S₁.regs })
        { S₂ with regs := h :: S₂.regs } :=
      ⟨fun _ hm => hm, hext₂.refs_sub, hext₂.tasks_sub⟩
    exact HasType.weakenStore hextTarget hTyped
  | scopeToken hIn => exact .scopeToken hIn
  | @taskRef _ S₀ _ _ _ _ _ hIn hlk =>
    refine HasType.taskRef (S := substStore σ_ty σ_row S₀) hIn ?_
    simp [substStore, lookupAssoc_map, hlk]
  | spawn hlk hs hsub _ _ ih₁ ih₂ =>
    exact .spawn (hlk.substTyRow σ_ty σ_row)
      (hs.substTyRow σ_ty σ_row)
      (hsub.substTyRow σ_ty σ_row)
      (ih₁ σ_ty σ_row hWfTy hWfRow)
      (ih₂ σ_ty σ_row hWfTy hWfRow)
  | awaitTask hlk _ ih =>
    exact .awaitTask (hlk.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)
  | @scopeFrame _ S₀ _ _ _ _ _ hIn hs _ ih =>
    exact .scopeFrame (S := substStore σ_ty σ_row S₀) hIn (hs.substTyRow σ_ty σ_row)
      (ih σ_ty σ_row hWfTy hWfRow)
  | subEff hsub _ ih =>
    exact .subEff (hsub.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)
  | conv heq _ ih =>
    exact .conv (heq.substTyRow σ_ty σ_row) (ih σ_ty σ_row hWfTy hWfRow)

/-- **Type Variable Substitution Preservation (`HasType.substTy`)**. -/
theorem HasType.substTy {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (hc : ClosedSig sig) (σ_ty : Nat → CoreTy)
    (hWfTy : ∀ α, WfTy S.regs (σ_ty α) = true)
    (ht : HasType sig S Γ ε e τ) :
    HasType sig (substStore σ_ty Row.var S)
      (Γ.map (_root_.Rowa.Soundness.substTy σ_ty Row.var))
      (_root_.Rowa.Soundness.substRow σ_ty Row.var ε)
      e (_root_.Rowa.Soundness.substTy σ_ty Row.var τ) := by
  have hRes := HasType.substTyRow σ_ty Row.var hWfTy (fun _ => rfl) ht
  rw [hc.substSig_eq] at hRes
  exact hRes

/-- **Scoped Row Variable Substitution Preservation (`HasType.substRow`)**. -/
theorem HasType.substRow {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (hc : ClosedSig sig) (σ_row : Nat → Row CoreTy)
    (hWfRow : ∀ rv, WfRow S.regs (σ_row rv) = true)
    (ht : HasType sig S Γ ε e τ) :
    HasType sig (substStore CoreTy.tvar σ_row S)
      (Γ.map (_root_.Rowa.Soundness.substTy CoreTy.tvar σ_row))
      (_root_.Rowa.Soundness.substRow CoreTy.tvar σ_row ε)
      e (_root_.Rowa.Soundness.substTy CoreTy.tvar σ_row τ) := by
  have hRes := HasType.substTyRow CoreTy.tvar σ_row (fun _ => rfl) hWfRow ht
  rw [hc.substSig_eq] at hRes
  exact hRes

/-! ### Parametric Type & Scoped Row Contract Theorems -/

/-- **Rigid Type Variable Contract**: a rigid type variable `.tvar α` is never equivalent to any
    concrete type (`.int`, `.bool`, `.record _`, `.arrow _ _ _`, etc.), so a polymorphic function
    body cannot inspect or instantiate a rigid `.tvar α` as `.int`. -/
theorem TyEquiv.tvar_inv {α : Nat} {t : CoreTy} (heq : TyEquiv (.tvar α) t) : t = .tvar α := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y → ((x = .tvar α → y = .tvar α) ∧ (y = .tvar α → x = .tvar α)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨id, id⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₂.1 ∘ ih₁.1, ih₁.2 ∘ ih₂.2⟩
    | _ => constructor <;> (intro h; cases h)
  exact (hBoth heq).1 rfl

theorem rigid_tvar_not_int (α : Nat) : ¬ TyEquiv (.tvar α) .int := by
  intro heq
  have h := TyEquiv.tvar_inv heq
  cases h

theorem perform_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {eff : String} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.perform eff v) τ) :
    IsUserEff eff = true ∧
    LookupRow eff ε .unit ∧
    HasType sig S Γ ε v (sig eff).paramTy ∧
    TyEquiv (sig eff).retTy τ := by
  generalize he : CoreExpr.perform eff v = e at ht
  induction ht with
  | perform hu hlk harg =>
    injection he with h1 h2
    subst h1; subst h2
    exact ⟨hu, hlk, harg, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨hu, hlk, harg, heq⟩ := ih he
    exact ⟨hu, hsub.lookup hlk, .subEff hsub harg, heq⟩
  | conv hconv _ ih =>
    obtain ⟨hu, hlk, harg, heq⟩ := ih he
    exact ⟨hu, hlk, harg, .trans heq hconv⟩
  | _ => cases he

/-- **Rigid Row Variable Effect Contract**: a computation typed under a bare rigid row variable
    `Row.var ρ` (or an open row `{ E₁ | ρ }` lacking `eff`) can **never** perform an undeclared
    effect `eff`! -/
theorem rigid_row_var_forbids_undeclared_perform {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ρ : Nat} {eff : String} {arg : CoreExpr} {τ : CoreTy} :
    ¬ HasType sig S Γ (.var ρ) (.perform eff arg) τ := by
  intro ht
  obtain ⟨_, hlk, _, _⟩ := perform_inversion ht
  exact LookupRow.not_var hlk

theorem rigid_extended_row_forbids_other_perform {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ρ : Nat} {declaredEff undeclaredEff : String} {arg : CoreExpr} {τ : CoreTy}
    (hne : undeclaredEff ≠ declaredEff) :
    ¬ HasType sig S Γ (.extend declaredEff .unit (.var ρ)) (.perform undeclaredEff arg) τ := by
  intro ht
  obtain ⟨_, hlk, _, _⟩ := perform_inversion ht
  cases hlk with
  | here => exact hne rfl
  | there _ htl => exact LookupRow.not_var htl

/-! ### Value Effect Polymorphism, Canonical Forms & Term Substitution Lemmas -/

theorem value_any_eff {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε ε' : Row CoreTy}
    {v : CoreExpr} {τ : CoreTy}
    (hv : IsValue v) (ht : HasType sig S Γ ε v τ) :
    HasType sig S Γ ε' v τ := by
  induction ht generalizing ε' with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | pair _ _ ih₁ ih₂ =>
    cases hv with
    | pair hv₁ hv₂ => exact .pair (ih₁ hv₁) (ih₂ hv₂)
  | lam hbody => exact .lam hbody
  | tyLam hbody => exact .tyLam hbody
  | rowLam hbody => exact .rowLam hbody
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ =>
    cases hv with
    | recExtend hv₁ hv₂ => exact .recExtend (ih₁ hv₁) (ih₂ hv₂)
  | inj _ ih =>
    cases hv with
    | inj hv₁ => exact .inj (ih hv₁)
  | stToken hIn => exact .stToken hIn
  | refLoc hIn hlk => exact .refLoc hIn hlk
  | scopeToken hIn => exact .scopeToken hIn
  | taskRef hIn hlk => exact .taskRef hIn hlk
  | subEff _ _ ih => exact ih hv
  | conv heq _ ih => exact .conv heq (ih hv)
  | add _ _ | ifElse _ _ _ | var _ | fst _ | snd _ | app _ _ _ | letIn _ _ | tailBind _ _ _ _ | tyApp _ _ _ | rowApp _ _ _
  | recSelect _ _ | recRestrict _ _ | matchVar _ _ _ | absurdVar _
  | perform _ _ _ | handle _ _ _ _ _ | handleTail _ _ _ _ _ _ | mask _ _ _
  | runSt _ _ _ _ | refNew _ _ _ | refGet _ _ | refSet _ _ _ | stFrame _ _ _
  | asyncScope _ _ _ _ | spawn _ _ _ _ _ | awaitTask _ _ | scopeFrame _ _ _ =>
    cases hv

/-! ### Type Equivalence Inversion & Canonical Forms Lemmas -/

theorem TyEquiv.int_inv {t : CoreTy} (heq : TyEquiv t .int) : t = .int := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y → ((y = .int → x = .int) ∧ (x = .int → y = .int)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨id, id⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1 ∘ ih₂.1, ih₂.2 ∘ ih₁.2⟩
    | _ => constructor <;> (intro h; cases h)
  exact (hBoth heq).1 rfl

theorem TyEquiv.pair_inv {t τ₁ τ₂ : CoreTy} (heq : TyEquiv t (.pair τ₁ τ₂)) :
    ∃ a b, t = .pair a b ∧ TyEquiv a τ₁ ∧ TyEquiv b τ₂ := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ p₁ p₂, y = .pair p₁ p₂ → ∃ a b, x = .pair a b ∧ TyEquiv a p₁ ∧ TyEquiv b p₂) ∧
       (∀ p₁ p₂, x = .pair p₁ p₂ → ∃ a b, y = .pair a b ∧ TyEquiv p₁ a ∧ TyEquiv p₂ b)) := by
    intro x y hxy
    induction hxy with
    | refl =>
      exact ⟨fun p₁ p₂ h => ⟨p₁, p₂, h, .refl _, .refl _⟩,
             fun p₁ p₂ h => ⟨p₁, p₂, h, .refl _, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun p₁ p₂ h => ?_, fun p₁ p₂ h => ?_⟩
      · obtain ⟨a, b, hx, h1, h2⟩ := ih.2 p₁ p₂ h
        exact ⟨a, b, hx, .symm h1, .symm h2⟩
      · obtain ⟨a, b, hy, h1, h2⟩ := ih.1 p₁ p₂ h
        exact ⟨a, b, hy, .symm h1, .symm h2⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun p₁ p₂ h => ?_, fun p₁ p₂ h => ?_⟩
      · obtain ⟨m₁, m₂, hm, hm1, hm2⟩ := ih₂.1 p₁ p₂ h
        obtain ⟨a, b, ha, ha1, ha2⟩ := ih₁.1 m₁ m₂ hm
        exact ⟨a, b, ha, .trans ha1 hm1, .trans ha2 hm2⟩
      · obtain ⟨m₁, m₂, hm, hm1, hm2⟩ := ih₁.2 p₁ p₂ h
        obtain ⟨a, b, ha, ha1, ha2⟩ := ih₂.2 m₁ m₂ hm
        exact ⟨a, b, ha, .trans hm1 ha1, .trans hm2 ha2⟩
    | pair h1 h2 =>
      refine ⟨fun p₁ p₂ h => ?_, fun p₁ p₂ h => ?_⟩
      · injection h with e1 e2; subst e1; subst e2
        exact ⟨_, _, rfl, h1, h2⟩
      · injection h with e1 e2; subst e1; subst e2
        exact ⟨_, _, rfl, h1, h2⟩
    | _ => constructor <;> (intro _ _ h; cases h)
  exact (hBoth heq).1 τ₁ τ₂ rfl

theorem TyEquiv.arrow_inv {t dom cod : CoreTy} {eff : Row CoreTy}
    (heq : TyEquiv t (.arrow dom cod eff)) :
    ∃ d₀ c₀ e₀, t = .arrow d₀ c₀ e₀ ∧ TyEquiv d₀ dom ∧ TyEquiv c₀ cod ∧ RowEquiv e₀ eff := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ d c e, y = .arrow d c e → ∃ d₀ c₀ e₀, x = .arrow d₀ c₀ e₀ ∧ TyEquiv d₀ d ∧ TyEquiv c₀ c ∧ RowEquiv e₀ e) ∧
       (∀ d c e, x = .arrow d c e → ∃ d₀ c₀ e₀, y = .arrow d₀ c₀ e₀ ∧ TyEquiv d d₀ ∧ TyEquiv c c₀ ∧ RowEquiv e e₀)) := by
    intro x y hxy
    induction hxy with
    | refl =>
      exact ⟨fun d c e h => ⟨d, c, e, h, .refl _, .refl _, .refl _⟩,
             fun d c e h => ⟨d, c, e, h, .refl _, .refl _, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun d c e h => ?_, fun d c e h => ?_⟩
      · obtain ⟨d₀, c₀, e₀, hx, h1, h2, h3⟩ := ih.2 d c e h
        exact ⟨d₀, c₀, e₀, hx, .symm h1, .symm h2, .symm h3⟩
      · obtain ⟨d₀, c₀, e₀, hy, h1, h2, h3⟩ := ih.1 d c e h
        exact ⟨d₀, c₀, e₀, hy, .symm h1, .symm h2, .symm h3⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun d c e h => ?_, fun d c e h => ?_⟩
      · obtain ⟨m₁, m₂, me, hm, hm1, hm2, hm3⟩ := ih₂.1 d c e h
        obtain ⟨d₀, c₀, e₀, ha, ha1, ha2, ha3⟩ := ih₁.1 m₁ m₂ me hm
        exact ⟨d₀, c₀, e₀, ha, .trans ha1 hm1, .trans ha2 hm2, .trans ha3 hm3⟩
      · obtain ⟨m₁, m₂, me, hm, hm1, hm2, hm3⟩ := ih₁.2 d c e h
        obtain ⟨d₀, c₀, e₀, ha, ha1, ha2, ha3⟩ := ih₂.2 m₁ m₂ me hm
        exact ⟨d₀, c₀, e₀, ha, .trans hm1 ha1, .trans hm2 ha2, .trans hm3 ha3⟩
    | arrow h1 h2 h3 =>
      refine ⟨fun d c e h => ?_, fun d c e h => ?_⟩
      · injection h with e1 e2 e3; subst e1; subst e2; subst e3
        exact ⟨_, _, _, rfl, h1, h2, h3⟩
      · injection h with e1 e2 e3; subst e1; subst e2; subst e3
        exact ⟨_, _, _, rfl, h1, h2, h3⟩
    | _ => constructor <;> (intro _ _ _ h; cases h)
  exact (hBoth heq).1 dom cod eff rfl

theorem TyEquiv.record_inv {t : CoreTy} {r : Row CoreTy} (heq : TyEquiv t (.record r)) :
    ∃ r₀, t = .record r₀ ∧ RowEquiv r₀ r := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ row, y = .record row → ∃ r₀, x = .record r₀ ∧ RowEquiv r₀ row) ∧
       (∀ row, x = .record row → ∃ r₀, y = .record r₀ ∧ RowEquiv row r₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun row h => ⟨row, h, .refl _⟩, fun row h => ⟨row, h, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · obtain ⟨r₀, hx, hr⟩ := ih.2 row h; exact ⟨r₀, hx, .symm hr⟩
      · obtain ⟨r₀, hy, hr⟩ := ih.1 row h; exact ⟨r₀, hy, .symm hr⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · obtain ⟨rm, hm, hrm⟩ := ih₂.1 row h
        obtain ⟨r₀, h0, hr0⟩ := ih₁.1 rm hm
        exact ⟨r₀, h0, .trans hr0 hrm⟩
      · obtain ⟨rm, hm, hrm⟩ := ih₁.2 row h
        obtain ⟨r₀, h0, hr0⟩ := ih₂.2 rm hm
        exact ⟨r₀, h0, .trans hrm hr0⟩
    | record hr =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · injection h with e; subst e; exact ⟨_, rfl, hr⟩
      · injection h with e; subst e; exact ⟨_, rfl, hr⟩
    | _ => constructor <;> (intro _ h; cases h)
  exact (hBoth heq).1 r rfl

theorem TyEquiv.variant_inv {t : CoreTy} {r : Row CoreTy} (heq : TyEquiv t (.variant r)) :
    ∃ r₀, t = .variant r₀ ∧ RowEquiv r₀ r := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ row, y = .variant row → ∃ r₀, x = .variant r₀ ∧ RowEquiv r₀ row) ∧
       (∀ row, x = .variant row → ∃ r₀, y = .variant r₀ ∧ RowEquiv row r₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun row h => ⟨row, h, .refl _⟩, fun row h => ⟨row, h, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · obtain ⟨r₀, hx, hr⟩ := ih.2 row h; exact ⟨r₀, hx, .symm hr⟩
      · obtain ⟨r₀, hy, hr⟩ := ih.1 row h; exact ⟨r₀, hy, .symm hr⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · obtain ⟨rm, hm, hrm⟩ := ih₂.1 row h
        obtain ⟨r₀, h0, hr0⟩ := ih₁.1 rm hm
        exact ⟨r₀, h0, .trans hr0 hrm⟩
      · obtain ⟨rm, hm, hrm⟩ := ih₁.2 row h
        obtain ⟨r₀, h0, hr0⟩ := ih₂.2 rm hm
        exact ⟨r₀, h0, .trans hrm hr0⟩
    | variant hr =>
      refine ⟨fun row h => ?_, fun row h => ?_⟩
      · injection h with e; subst e; exact ⟨_, rfl, hr⟩
      · injection h with e; subst e; exact ⟨_, rfl, hr⟩
    | _ => constructor <;> (intro _ h; cases h)
  exact (hBoth heq).1 r rfl

theorem TyEquiv.forallTy_inv {t body : CoreTy} (heq : TyEquiv t (.forallTy body)) :
    ∃ b₀, t = .forallTy b₀ ∧ TyEquiv b₀ body := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ b, y = .forallTy b → ∃ b₀, x = .forallTy b₀ ∧ TyEquiv b₀ b) ∧
       (∀ b, x = .forallTy b → ∃ b₀, y = .forallTy b₀ ∧ TyEquiv b b₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun b h => ⟨b, h, .refl _⟩, fun b h => ⟨b, h, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · obtain ⟨b₀, hx, hb⟩ := ih.2 b h; exact ⟨b₀, hx, .symm hb⟩
      · obtain ⟨b₀, hy, hb⟩ := ih.1 b h; exact ⟨b₀, hy, .symm hb⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · obtain ⟨bm, hm, hbm⟩ := ih₂.1 b h
        obtain ⟨b₀, h0, hb0⟩ := ih₁.1 bm hm
        exact ⟨b₀, h0, .trans hb0 hbm⟩
      · obtain ⟨bm, hm, hbm⟩ := ih₁.2 b h
        obtain ⟨b₀, h0, hb0⟩ := ih₂.2 bm hm
        exact ⟨b₀, h0, .trans hbm hb0⟩
    | forallTy hb =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · injection h with e; subst e; exact ⟨_, rfl, hb⟩
      · injection h with e; subst e; exact ⟨_, rfl, hb⟩
    | _ => constructor <;> (intro _ h; cases h)
  exact (hBoth heq).1 body rfl

theorem TyEquiv.forallRow_inv {t body : CoreTy} (heq : TyEquiv t (.forallRow body)) :
    ∃ b₀, t = .forallRow b₀ ∧ TyEquiv b₀ body := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ b, y = .forallRow b → ∃ b₀, x = .forallRow b₀ ∧ TyEquiv b₀ b) ∧
       (∀ b, x = .forallRow b → ∃ b₀, y = .forallRow b₀ ∧ TyEquiv b b₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun b h => ⟨b, h, .refl _⟩, fun b h => ⟨b, h, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · obtain ⟨b₀, hx, hb⟩ := ih.2 b h; exact ⟨b₀, hx, .symm hb⟩
      · obtain ⟨b₀, hy, hb⟩ := ih.1 b h; exact ⟨b₀, hy, .symm hb⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · obtain ⟨bm, hm, hbm⟩ := ih₂.1 b h
        obtain ⟨b₀, h0, hb0⟩ := ih₁.1 bm hm
        exact ⟨b₀, h0, .trans hb0 hbm⟩
      · obtain ⟨bm, hm, hbm⟩ := ih₁.2 b h
        obtain ⟨b₀, h0, hb0⟩ := ih₂.2 bm hm
        exact ⟨b₀, h0, .trans hbm hb0⟩
    | forallRow hb =>
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · injection h with e; subst e; exact ⟨_, rfl, hb⟩
      · injection h with e; subst e; exact ⟨_, rfl, hb⟩
    | _ => constructor <;> (intro _ h; cases h)
  exact (hBoth heq).1 body rfl

theorem TyEquiv.stCap_inv {t : CoreTy} {h : Nat} (heq : TyEquiv t (.stCap h)) : t = .stCap h := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y → ((y = .stCap h → x = .stCap h) ∧ (x = .stCap h → y = .stCap h)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨id, id⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1 ∘ ih₂.1, ih₂.2 ∘ ih₁.2⟩
    | _ => constructor <;> (intro hc; cases hc)
  exact (hBoth heq).1 rfl

theorem TyEquiv.scope_inv {t : CoreTy} {h : Nat} (heq : TyEquiv t (.scope h)) : t = .scope h := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y → ((y = .scope h → x = .scope h) ∧ (x = .scope h → y = .scope h)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨id, id⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1 ∘ ih₂.1, ih₂.2 ∘ ih₁.2⟩
    | _ => constructor <;> (intro hc; cases hc)
  exact (hBoth heq).1 rfl

theorem TyEquiv.ref_inv {t valTy : CoreTy} {h : Nat} (heq : TyEquiv t (.ref h valTy)) :
    ∃ v₀, t = .ref h v₀ ∧ TyEquiv v₀ valTy := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ vt, y = .ref h vt → ∃ v₀, x = .ref h v₀ ∧ TyEquiv v₀ vt) ∧
       (∀ vt, x = .ref h vt → ∃ v₀, y = .ref h v₀ ∧ TyEquiv vt v₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun vt hc => ⟨vt, hc, .refl _⟩, fun vt hc => ⟨vt, hc, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · obtain ⟨v₀, hx, hv⟩ := ih.2 vt hc; exact ⟨v₀, hx, .symm hv⟩
      · obtain ⟨v₀, hy, hv⟩ := ih.1 vt hc; exact ⟨v₀, hy, .symm hv⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · obtain ⟨vm, hm, hvm⟩ := ih₂.1 vt hc
        obtain ⟨v₀, h0, hv0⟩ := ih₁.1 vm hm
        exact ⟨v₀, h0, .trans hv0 hvm⟩
      · obtain ⟨vm, hm, hvm⟩ := ih₁.2 vt hc
        obtain ⟨v₀, h0, hv0⟩ := ih₂.2 vm hm
        exact ⟨v₀, h0, .trans hvm hv0⟩
    | ref hv =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · injection hc with eh ev; subst eh; subst ev; exact ⟨_, rfl, hv⟩
      · injection hc with eh ev; subst eh; subst ev; exact ⟨_, rfl, hv⟩
    | _ => constructor <;> (intro _ hc; cases hc)
  exact (hBoth heq).1 valTy rfl

theorem TyEquiv.task_inv {t valTy : CoreTy} {h : Nat} (heq : TyEquiv t (.task h valTy)) :
    ∃ v₀, t = .task h v₀ ∧ TyEquiv v₀ valTy := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y →
      ((∀ vt, y = .task h vt → ∃ v₀, x = .task h v₀ ∧ TyEquiv v₀ vt) ∧
       (∀ vt, x = .task h vt → ∃ v₀, y = .task h v₀ ∧ TyEquiv vt v₀)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨fun vt hc => ⟨vt, hc, .refl _⟩, fun vt hc => ⟨vt, hc, .refl _⟩⟩
    | symm _ ih =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · obtain ⟨v₀, hx, hv⟩ := ih.2 vt hc; exact ⟨v₀, hx, .symm hv⟩
      · obtain ⟨v₀, hy, hv⟩ := ih.1 vt hc; exact ⟨v₀, hy, .symm hv⟩
    | trans _ _ ih₁ ih₂ =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · obtain ⟨vm, hm, hvm⟩ := ih₂.1 vt hc
        obtain ⟨v₀, h0, hv0⟩ := ih₁.1 vm hm
        exact ⟨v₀, h0, .trans hv0 hvm⟩
      · obtain ⟨vm, hm, hvm⟩ := ih₁.2 vt hc
        obtain ⟨v₀, h0, hv0⟩ := ih₂.2 vm hm
        exact ⟨v₀, h0, .trans hvm hv0⟩
    | task hv =>
      refine ⟨fun vt hc => ?_, fun vt hc => ?_⟩
      · injection hc with eh ev; subst eh; subst ev; exact ⟨_, rfl, hv⟩
      · injection hc with eh ev; subst eh; subst ev; exact ⟨_, rfl, hv⟩
    | _ => constructor <;> (intro _ hc; cases hc)
  exact (hBoth heq).1 valTy rfl

theorem TyEquiv.bool_inv {t : CoreTy} (heq : TyEquiv t .bool) : t = .bool := by
  have hBoth : ∀ {x y : CoreTy}, TyEquiv x y → ((y = .bool → x = .bool) ∧ (x = .bool → y = .bool)) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨id, id⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1 ∘ ih₂.1, ih₂.2 ∘ ih₁.2⟩
    | _ => constructor <;> (intro h; cases h)
  exact (hBoth heq).1 rfl

theorem canonical_bool {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {v : CoreExpr}
    (hv : IsValue v) (ht : HasType sig S [] ε v .bool) :
    ∃ b : Bool, v = .boolLit b := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.bool = τ at ht
  induction ht with
  | boolLit => exact ⟨_, rfl⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    exact ih hv hΓ (TyEquiv.bool_inv heq).symm
  | unit | lit | int64Lit | floatLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_int {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {v : CoreExpr}
    (hv : IsValue v) (ht : HasType sig S [] ε v .int) :
    ∃ n : Int, v = .lit n := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.int = τ at ht
  induction ht with
  | lit => exact ⟨_, rfl⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    exact ih hv hΓ (TyEquiv.int_inv heq).symm
  | unit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_pair {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {τ₁ τ₂ : CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, IsValue v₁ ∧ IsValue v₂ ∧ v = .pair v₁ v₂ ∧
      HasType sig S [] ε v₁ τ₁ ∧ HasType sig S [] ε v₂ τ₂ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.pair τ₁ τ₂ = τ at ht
  induction ht generalizing τ₁ τ₂ with
  | pair h₁ h₂ =>
    subst hΓ
    cases hv with
    | pair hv₁ hv₂ =>
      injection hτ with e1 e2; subst e1; subst e2
      exact ⟨_, _, hv₁, hv₂, rfl, h₁, h₂⟩
  | var hlk => subst hΓ; cases hlk
  | subEff hsub _ ih =>
    obtain ⟨v₁, v₂, hv₁, hv₂, hveq, ht₁, ht₂⟩ := ih hv hΓ hτ
    exact ⟨v₁, v₂, hv₁, hv₂, hveq, .subEff hsub ht₁, .subEff hsub ht₂⟩
  | conv heq _ ih =>
    subst hτ
    obtain ⟨a, b, hEqP, ha, hb⟩ := TyEquiv.pair_inv heq
    obtain ⟨v₁, v₂, hv₁, hv₂, hveq, ht₁, ht₂⟩ := ih hv hΓ hEqP.symm
    exact ⟨v₁, v₂, hv₁, hv₂, hveq, .conv ha ht₁, .conv hb ht₂⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_arrow {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {dom cod : CoreTy} {fnEff : Row CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.arrow dom cod fnEff)) :
    ∃ d₀ c₀ e₀ body, v = .lam body ∧
      TyEquiv d₀ dom ∧ TyEquiv c₀ cod ∧ RowEquiv e₀ fnEff ∧
      HasType sig S [d₀] e₀ body c₀ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.arrow dom cod fnEff = τ at ht
  induction ht generalizing dom cod fnEff with
  | lam hbody =>
    subst hΓ
    injection hτ with e1 e2 e3; subst e1; subst e2; subst e3
    exact ⟨_, _, _, _, rfl, .refl _, .refl _, .refl _, hbody⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    obtain ⟨d₁, c₁, e₁, hEqA, hd₁, hc₁, he₁⟩ := TyEquiv.arrow_inv heq
    obtain ⟨d₀, c₀, e₀, body, hveq, hd₀, hc₀, he₀, hbody⟩ := ih hv hΓ hEqA.symm
    exact ⟨d₀, c₀, e₀, body, hveq, .trans hd₀ hd₁, .trans hc₀ hc₁, .trans he₀ he₁, hbody⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_forallTy {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {bodyTy : CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.forallTy bodyTy)) :
    ∃ b₀ exprBody, v = .tyLam exprBody ∧ TyEquiv b₀ bodyTy ∧
      HasType (shiftTySig sig) (renameStore (· + 1) id S) [] .empty exprBody b₀ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.forallTy bodyTy = τ at ht
  induction ht generalizing bodyTy with
  | tyLam hbody =>
    subst hΓ
    injection hτ with eb; subst eb
    exact ⟨_, _, rfl, .refl _, hbody⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    obtain ⟨b₁, hEqF, hb₁⟩ := TyEquiv.forallTy_inv heq
    obtain ⟨b₀, exprBody, hveq, hb₀, hbody⟩ := ih hv hΓ hEqF.symm
    exact ⟨b₀, exprBody, hveq, .trans hb₀ hb₁, hbody⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_forallRow {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {bodyTy : CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.forallRow bodyTy)) :
    ∃ b₀ exprBody, v = .rowLam exprBody ∧ TyEquiv b₀ bodyTy ∧
      HasType (shiftRowSig sig) (renameStore id (· + 1) S) [] .empty exprBody b₀ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.forallRow bodyTy = τ at ht
  induction ht generalizing bodyTy with
  | rowLam hbody =>
    subst hΓ
    injection hτ with eb; subst eb
    exact ⟨_, _, rfl, .refl _, hbody⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    obtain ⟨b₁, hEqF, hb₁⟩ := TyEquiv.forallRow_inv heq
    obtain ⟨b₀, exprBody, hveq, hb₀, hbody⟩ := ih hv hΓ hEqF.symm
    exact ⟨b₀, exprBody, hveq, .trans hb₀ hb₁, hbody⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_record {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {row : Row CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.record row)) :
    (v = .recEmpty ∧ RowEquiv .empty row) ∨
    (∃ l val recVal τ tl,
      IsValue val ∧ IsValue recVal ∧ v = .recExtend l val recVal ∧
      RowEquiv (.extend l τ tl) row ∧
      HasType sig S [] ε val τ ∧ HasType sig S [] ε recVal (.record tl)) := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.record row = τ at ht
  induction ht generalizing row with
  | recEmpty =>
    injection hτ with er; subst er
    exact .inl ⟨rfl, .refl _⟩
  | recExtend hval hrec =>
    subst hΓ
    cases hv with
    | recExtend hvVal hvRec =>
      injection hτ with er; subst er
      exact .inr ⟨_, _, _, _, _, hvVal, hvRec, rfl, .refl _, hval, hrec⟩
  | var hlk => subst hΓ; cases hlk
  | subEff hsub _ ih =>
    rcases ih hv hΓ hτ with ⟨hveq, hre⟩ | ⟨l, val, recVal, t, tl, hv1, hv2, hveq, hre, ht1, ht2⟩
    · exact .inl ⟨hveq, hre⟩
    · exact .inr ⟨l, val, recVal, t, tl, hv1, hv2, hveq, hre, .subEff hsub ht1, .subEff hsub ht2⟩
  | conv heq _ ih =>
    subst hτ
    obtain ⟨r₀, hEqR, hr₀⟩ := TyEquiv.record_inv heq
    rcases ih hv hΓ hEqR.symm with ⟨hveq, hre⟩ | ⟨l, val, recVal, t, tl, hv1, hv2, hveq, hre, ht1, ht2⟩
    · exact .inl ⟨hveq, .trans hre hr₀⟩
    · exact .inr ⟨l, val, recVal, t, tl, hv1, hv2, hveq, .trans hre hr₀, ht1, ht2⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_variant {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {row : Row CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.variant row)) :
    ∃ l val τ tl, IsValue val ∧ v = .inj l val ∧
      RowEquiv (.extend l τ tl) row ∧ HasType sig S [] ε val τ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.variant row = τ at ht
  induction ht generalizing row with
  | inj hval =>
    subst hΓ
    cases hv with
    | inj hvVal =>
      injection hτ with er; subst er
      exact ⟨_, _, _, _, hvVal, rfl, .refl _, hval⟩
  | var hlk => subst hΓ; cases hlk
  | subEff hsub _ ih =>
    obtain ⟨l, val, t, tl, hvVal, hveq, hre, hval⟩ := ih hv hΓ hτ
    exact ⟨l, val, t, tl, hvVal, hveq, hre, .subEff hsub hval⟩
  | conv heq _ ih =>
    subst hτ
    obtain ⟨r₀, hEqV, hr₀⟩ := TyEquiv.variant_inv heq
    obtain ⟨l, val, t, tl, hvVal, hveq, hre, hval⟩ := ih hv hΓ hEqV.symm
    exact ⟨l, val, t, tl, hvVal, hveq, .trans hre hr₀, hval⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_stCap {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {h : Nat}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.stCap h)) :
    v = .stToken h ∧ h ∈ S.regs := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.stCap h = τ at ht
  induction ht with
  | stToken hIn =>
    injection hτ with eh; subst eh
    exact ⟨rfl, hIn⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    exact ih hv hΓ (TyEquiv.stCap_inv heq).symm
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | refLoc _ _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_ref {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {h : Nat} {valTy : CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.ref h valTy)) :
    ∃ addr τ₀, v = .refLoc h addr ∧ h ∈ S.regs ∧
      lookupAssoc S.refs (h, addr) = some τ₀ ∧ TyEquiv τ₀ valTy := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.ref h valTy = τ at ht
  induction ht generalizing valTy with
  | refLoc hIn hlk =>
    injection hτ with eh ev; subst eh; subst ev
    exact ⟨_, _, rfl, hIn, hlk, .refl _⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    obtain ⟨v₁, hEqR, hv₁⟩ := TyEquiv.ref_inv heq
    obtain ⟨addr, τ₀, hveq, hIn, hlk, hv₀⟩ := ih hv hΓ hEqR.symm
    exact ⟨addr, τ₀, hveq, hIn, hlk, .trans hv₀ hv₁⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | scopeToken _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_scope {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {h : Nat}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.scope h)) :
    v = .scopeToken h ∧ h ∈ S.regs := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.scope h = τ at ht
  induction ht with
  | scopeToken hIn =>
    injection hτ with eh; subst eh
    exact ⟨rfl, hIn⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    exact ih hv hΓ (TyEquiv.scope_inv heq).symm
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | taskRef _ _ => cases hτ
  | _ => cases hv

theorem canonical_task {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {v : CoreExpr} {h : Nat} {valTy : CoreTy}
    (hv : IsValue v) (ht : HasType sig S [] ε v (.task h valTy)) :
    ∃ tid τ₀, v = .taskRef h tid ∧ h ∈ S.regs ∧
      lookupAssoc S.tasks (h, tid) = some τ₀ ∧ TyEquiv τ₀ valTy := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.task h valTy = τ at ht
  induction ht generalizing valTy with
  | taskRef hIn hlk =>
    injection hτ with eh ev; subst eh; subst ev
    exact ⟨_, _, rfl, hIn, hlk, .refl _⟩
  | var hlk => subst hΓ; cases hlk
  | subEff _ _ ih => exact ih hv hΓ hτ
  | conv heq _ ih =>
    subst hτ
    obtain ⟨v₁, hEqT, hv₁⟩ := TyEquiv.task_inv heq
    obtain ⟨tid, τ₀, hveq, hIn, hlk, hv₀⟩ := ih hv hΓ hEqT.symm
    exact ⟨tid, τ₀, hveq, hIn, hlk, .trans hv₀ hv₁⟩
  | unit | lit | int64Lit | floatLit | boolLit | strLit | pair _ _ | lam _ | tyLam _ | rowLam _ | recEmpty | recExtend _ _
  | inj _ | stToken _ | refLoc _ _ | scopeToken _ => cases hτ
  | _ => cases hv

/-! ### Term Renaming & Capture-Avoiding Term Substitution Typing -/

theorem rename_typing {sig : EffSig} {S : StoreCtx} {Γ Γ' : Ctx} {ε : Row CoreTy}
    {ρ : Nat → Nat} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε e τ)
    (hρ : ∀ i t, lookupCtx Γ i = some t → lookupCtx Γ' (ρ i) = some t) :
    HasType sig S Γ' ε (rename ρ e) τ := by
  induction ht generalizing Γ' ρ with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hρ) (ih₂ hρ)
  | ifElse _ _ _ ihc iht ihe => exact .ifElse (ihc hρ) (iht hρ) (ihe hρ)
  | var hlk => exact .var (hρ _ _ hlk)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hρ) (ih₂ hρ)
  | fst _ ih => exact .fst (ih hρ)
  | snd _ ih => exact .snd (ih hρ)
  | lam _ ih =>
    apply HasType.lam
    apply ih
    intro i t hlk; cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | app hsub _ _ ihf iha => exact .app hsub (ihf hρ) (iha hρ)
  | letIn _ _ ihv ihb =>
    refine .letIn (ihv hρ) (ihb ?_)
    intro i t hlk; cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | tailBind hf hsub _ _ ihv ihb =>
    refine .tailBind hf hsub (ihv hρ) (ihb ?_)
    intro i t hlk; cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | tyLam _ ih =>
    apply HasType.tyLam
    apply ih
    intro i t hlk
    rw [lookupCtx_map, Option.map_eq_some_iff] at hlk ⊢
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    exact ⟨t₀, hρ i t₀ hlk₀, rfl⟩
  | tyApp τ_arg hwf _ ih => exact .tyApp τ_arg hwf (ih hρ)
  | rowLam _ ih =>
    apply HasType.rowLam
    apply ih
    intro i t hlk
    rw [lookupCtx_map, Option.map_eq_some_iff] at hlk ⊢
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    exact ⟨t₀, hρ i t₀ hlk₀, rfl⟩
  | rowApp r_arg hwf _ ih => exact .rowApp r_arg hwf (ih hρ)
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ hρ) (ih₂ hρ)
  | recSelect hlk _ ih => exact .recSelect hlk (ih hρ)
  | recRestrict hrem _ ih => exact .recRestrict hrem (ih hρ)
  | inj _ ih => exact .inj (ih hρ)
  | matchVar _ _ _ ihs ihbr ihrest =>
    refine .matchVar (ihs hρ) (ihbr ?_) (ihrest ?_)
    · intro i t hlk; cases i with
      | zero => exact hlk
      | succ n => exact hρ n t hlk
    · intro i t hlk; cases i with
      | zero => exact hlk
      | succ n => exact hρ n t hlk
  | absurdVar _ ih => exact .absurdVar (ih hρ)
  | perform hu hlk _ iha => exact .perform hu hlk (iha hρ)
  | mask hu hm _ ih => exact .mask hu hm (ih hρ)
  | handle hu hm _ _ _ ihb ihr iho =>
    exact .handle hu hm (ihb hρ) (ihr hρ) (iho hρ)
  | handleTail hu hm hf hsub _ _ ihb iho =>
    refine .handleTail hu hm hf hsub (ihb hρ) (iho ?_)
    intro i t hlk; cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | runSt hs hwτ hwε _ ih =>
    exact .runSt hs hwτ hwε (fun S' h hext hFresh => ih S' h hext hFresh hρ)
  | stToken hIn => exact .stToken hIn
  | refLoc hIn hlk => exact .refLoc hIn hlk
  | refNew hlk _ _ ih₁ ih₂ => exact .refNew hlk (ih₁ hρ) (ih₂ hρ)
  | refGet hlk _ ih => exact .refGet hlk (ih hρ)
  | refSet hlk _ _ ih₁ ih₂ => exact .refSet hlk (ih₁ hρ) (ih₂ hρ)
  | stFrame hIn hs _ ih => exact .stFrame hIn hs (ih hρ)
  | asyncScope hs hwτ hwε _ ih =>
    exact .asyncScope hs hwτ hwε (fun S' h hext hFresh => ih S' h hext hFresh hρ)
  | scopeToken hIn => exact .scopeToken hIn
  | taskRef hIn hlk => exact .taskRef hIn hlk
  | spawn hlk hs hsub _ _ ih₁ ih₂ =>
    exact .spawn hlk hs hsub (ih₁ hρ) (ih₂ hρ)
  | awaitTask hlk _ ih => exact .awaitTask hlk (ih hρ)
  | scopeFrame hIn hs _ ih => exact .scopeFrame hIn hs (ih hρ)
  | subEff hsub _ ih => exact .subEff hsub (ih hρ)
  | conv heq _ ih => exact .conv heq (ih hρ)

private theorem renameSig_comp (sig : EffSig) (ξ₁ ζ₁ ξ₂ ζ₂ : Nat → Nat) :
    renameSig ξ₂ ζ₂ (renameSig ξ₁ ζ₁ sig) = renameSig (ξ₂ ∘ ξ₁) (ζ₂ ∘ ζ₁) sig := by
  funext e
  simp [renameSig, renameTy_comp]

private theorem renameStore_comp (S : StoreCtx) (ξ₁ ζ₁ ξ₂ ζ₂ : Nat → Nat) :
    renameStore ξ₂ ζ₂ (renameStore ξ₁ ζ₁ S) = renameStore (ξ₂ ∘ ξ₁) (ζ₂ ∘ ζ₁) S := by
  cases S with
  | mk regs refs tasks =>
    simp only [renameStore, StoreCtx.mk.injEq, true_and]
    constructor
    · induction refs with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨k, t⟩; simp [List.map, renameTy_comp, ih]
    · induction tasks with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨k, t⟩; simp [List.map, renameTy_comp, ih]

private theorem renameTy_substTy0 (τ_arg τ₀ : CoreTy) (ξ_ty ξ_row : Nat → Nat) :
    renameTy ξ_ty ξ_row (substTy0 τ_arg τ₀) =
    substTy0 (renameTy ξ_ty ξ_row τ_arg) (renameTy (liftIdx ξ_ty) ξ_row τ₀) := by
  unfold substTy0
  rw [renameTy_substTy, substTy_renameTy]
  have h1 : (fun α => renameTy ξ_ty ξ_row (singleSubstTy τ_arg α)) =
      (singleSubstTy (renameTy ξ_ty ξ_row τ_arg) ∘ liftIdx ξ_ty) := by
    funext n; cases n <;> rfl
  have h2 : (fun rv => renameRow ξ_ty ξ_row (Row.var rv)) = (Row.var ∘ ξ_row) := by
    funext rv; rfl
  rw [h1, h2]

private theorem renameTy_substRowInTy0 (r_arg : Row CoreTy) (τ₀ : CoreTy) (ξ_ty ξ_row : Nat → Nat) :
    renameTy ξ_ty ξ_row (substRowInTy0 r_arg τ₀) =
    substRowInTy0 (renameRow ξ_ty ξ_row r_arg) (renameTy ξ_ty (liftIdx ξ_row) τ₀) := by
  unfold substRowInTy0
  rw [renameTy_substTy, substTy_renameTy]
  have h1 : (fun α => renameTy ξ_ty ξ_row (CoreTy.tvar α)) = (CoreTy.tvar ∘ ξ_ty) := by
    funext α; rfl
  have h2 : (fun rv => renameRow ξ_ty ξ_row (singleSubstRow r_arg rv)) =
      (singleSubstRow (renameRow ξ_ty ξ_row r_arg) ∘ liftIdx ξ_row) := by
    funext n; cases n <;> rfl
  rw [h1, h2]

theorem LookupRow.renameTyRow {l : String} {r : Row CoreTy} {v : CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hlk : LookupRow l r v) :
    LookupRow l (renameRow ξ_ty ξ_row r) (renameTy ξ_ty ξ_row v) := by
  induction hlk with
  | here => exact .here
  | there hne _ ih => exact .there hne ih

theorem RemoveRow.renameTyRow {l : String} {r r' : Row CoreTy} {v : CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hrem : RemoveRow l r v r') :
    RemoveRow l (renameRow ξ_ty ξ_row r) (renameTy ξ_ty ξ_row v) (renameRow ξ_ty ξ_row r') := by
  induction hrem with
  | here => exact .here
  | there hne _ ih => exact .there hne ih

theorem RowEquiv.renameTyRow {r₁ r₂ : Row CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (heq : RowEquiv r₁ r₂) :
    RowEquiv (renameRow ξ_ty ξ_row r₁) (renameRow ξ_ty ξ_row r₂) := by
  induction heq with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong _ ih => exact .cong ih
  | swap h12 => exact .swap h12

theorem RowClosed.renameTyRow {r : Row CoreTy} (ξ_ty ξ_row : Nat → Nat)
    (hc : RowClosed r = true) : RowClosed (renameRow ξ_ty ξ_row r) = true := by
  induction r with
  | empty => rfl
  | var _ => cases hc
  | extend _ _ _ ih => exact ih hc

theorem RowNotIn.renameTyRow {l : String} {r : Row CoreTy} (ξ_ty ξ_row : Nat → Nat)
    (hni : RowNotIn l r = true) : RowNotIn l (renameRow ξ_ty ξ_row r) = true := by
  induction r with
  | empty => rfl
  | var _ => cases hni
  | extend _ _ _ ih =>
    simp only [renameRow, RowNotIn, Bool.and_eq_true] at hni ⊢
    exact ⟨hni.1, ih hni.2⟩

theorem RowSub.renameTyRow {r₁ r₂ : Row CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hsub : RowSub r₁ r₂) :
    RowSub (renameRow ξ_ty ξ_row r₁) (renameRow ξ_ty ξ_row r₂) := by
  induction hsub with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | empty => exact .empty _
  | equiv heq => exact .equiv (heq.renameTyRow ξ_ty ξ_row)
  | lift _ ih => exact .lift ih
  | step_closed hc hni =>
    exact .step_closed (RowClosed.renameTyRow ξ_ty ξ_row hc) (RowNotIn.renameTyRow ξ_ty ξ_row hni)
  | step_dup hlk => exact .step_dup (hlk.renameTyRow ξ_ty ξ_row)
  | drop_dup hnu hlk => exact .drop_dup hnu (hlk.renameTyRow ξ_ty ξ_row)

theorem TyEquiv.renameTyRow {t₁ t₂ : CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (heq : TyEquiv t₁ t₂) :
    TyEquiv (renameTy ξ_ty ξ_row t₁) (renameTy ξ_ty ξ_row t₂) := by
  induction heq generalizing ξ_ty ξ_row with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih ξ_ty ξ_row)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | arrow _ _ hre ih₁ ih₂ => exact .arrow (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row) (hre.renameTyRow ξ_ty ξ_row)
  | record hre => exact .record (hre.renameTyRow ξ_ty ξ_row)
  | variant hre => exact .variant (hre.renameTyRow ξ_ty ξ_row)
  | array _ ih => exact .array (ih ξ_ty ξ_row)
  | chanR _ ih => exact .chanR (ih ξ_ty ξ_row)
  | chanW _ ih => exact .chanW (ih ξ_ty ξ_row)
  | ref _ ih => exact .ref (ih ξ_ty ξ_row)
  | task _ ih => exact .task (ih ξ_ty ξ_row)
  | forallTy _ ih => exact .forallTy (ih _ _)
  | forallRow _ ih => exact .forallRow (ih _ _)

theorem HasType.renameTyRow {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (ξ_ty ξ_row : Nat → Nat)
    (ht : HasType sig S Γ ε e τ) :
    HasType (renameSig ξ_ty ξ_row sig) (renameStore ξ_ty ξ_row S)
      (Γ.map (renameTy ξ_ty ξ_row)) (renameRow ξ_ty ξ_row ε) e (renameTy ξ_ty ξ_row τ) := by
  induction ht generalizing ξ_ty ξ_row with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | add _ _ ih₁ ih₂ => exact .add (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | ifElse _ _ _ ihc iht ihe => exact .ifElse (ihc ξ_ty ξ_row) (iht ξ_ty ξ_row) (ihe ξ_ty ξ_row)
  | var hlk =>
    apply HasType.var
    rw [lookupCtx_map, hlk]; rfl
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | fst _ ih => exact .fst (ih ξ_ty ξ_row)
  | snd _ ih => exact .snd (ih ξ_ty ξ_row)
  | lam _ ih => exact .lam (ih ξ_ty ξ_row)
  | app hsub _ _ ihf iha =>
    exact .app (hsub.renameTyRow ξ_ty ξ_row) (ihf ξ_ty ξ_row) (iha ξ_ty ξ_row)
  | letIn _ _ ihv ihb => exact .letIn (ihv ξ_ty ξ_row) (ihb ξ_ty ξ_row)
  | tailBind hf hsub _ _ ihv ihb =>
    exact .tailBind (hf.renameTyRow ξ_ty ξ_row) (hsub.renameTyRow ξ_ty ξ_row)
      (ihv ξ_ty ξ_row) (ihb ξ_ty ξ_row)
  | @tyLam sig₀ S₀ Γ₀ _ _ _ _ ih =>
    apply HasType.tyLam
    have hSub := ih (liftIdx ξ_ty) ξ_row
    have hSigEq : renameSig (liftIdx ξ_ty) ξ_row (shiftTySig sig₀) =
        shiftTySig (renameSig ξ_ty ξ_row sig₀) := by
      simp only [shiftTySig, renameSig_comp]
      rfl
    have hStEq : renameStore (liftIdx ξ_ty) ξ_row (renameStore (· + 1) id S₀) =
        renameStore (· + 1) id (renameStore ξ_ty ξ_row S₀) := by
      simp only [renameStore_comp]
      rfl
    have hCtxEq : (Γ₀.map shiftTy).map (renameTy (liftIdx ξ_ty) ξ_row) =
        (Γ₀.map (renameTy ξ_ty ξ_row)).map shiftTy := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, shiftTy, renameTy_comp]
      rfl
    rw [hSigEq, hStEq, hCtxEq] at hSub
    exact hSub
  | @tyApp sig₀ S₀ _ _ _ τ₀ τ_arg hwf _ ih =>
    rw [renameTy_substTy0]
    have hwf' : WfTy (renameStore ξ_ty ξ_row S₀).regs (renameTy ξ_ty ξ_row τ_arg) = true := by
      simp [renameStore, wfTy_renameTy, hwf]
    exact .tyApp (renameTy ξ_ty ξ_row τ_arg) hwf' (ih ξ_ty ξ_row)
  | @rowLam sig₀ S₀ Γ₀ _ _ _ _ ih =>
    apply HasType.rowLam
    have hSub := ih ξ_ty (liftIdx ξ_row)
    have hSigEq : renameSig ξ_ty (liftIdx ξ_row) (shiftRowSig sig₀) =
        shiftRowSig (renameSig ξ_ty ξ_row sig₀) := by
      simp only [shiftRowSig, renameSig_comp]
      rfl
    have hStEq : renameStore ξ_ty (liftIdx ξ_row) (renameStore id (· + 1) S₀) =
        renameStore id (· + 1) (renameStore ξ_ty ξ_row S₀) := by
      simp only [renameStore_comp]
      rfl
    have hCtxEq : (Γ₀.map shiftRowInTy).map (renameTy ξ_ty (liftIdx ξ_row)) =
        (Γ₀.map (renameTy ξ_ty ξ_row)).map shiftRowInTy := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, shiftRowInTy, renameTy_comp]
      rfl
    rw [hSigEq, hStEq, hCtxEq] at hSub
    exact hSub
  | @rowApp sig₀ S₀ _ _ _ τ₀ r_arg hwf _ ih =>
    rw [renameTy_substRowInTy0]
    have hwf' : WfRow (renameStore ξ_ty ξ_row S₀).regs (renameRow ξ_ty ξ_row r_arg) = true := by
      simp [renameStore, wfRow_renameRow, hwf]
    exact .rowApp (renameRow ξ_ty ξ_row r_arg) hwf' (ih ξ_ty ξ_row)
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | recSelect hlk _ ih => exact .recSelect (hlk.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)
  | recRestrict hrem _ ih => exact .recRestrict (hrem.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)
  | inj _ ih => exact .inj (ih ξ_ty ξ_row)
  | matchVar _ _ _ ihs ihbr ihrest =>
    exact .matchVar (ihs ξ_ty ξ_row) (ihbr ξ_ty ξ_row) (ihrest ξ_ty ξ_row)
  | absurdVar _ ih => exact .absurdVar (ih ξ_ty ξ_row)
  | perform hu hlk _ iha => exact .perform hu (hlk.renameTyRow ξ_ty ξ_row) (iha ξ_ty ξ_row)
  | mask hu hm _ ih => exact .mask hu hm (ih ξ_ty ξ_row)
  | handle hu hm _ _ _ ihb ihr iho =>
    exact .handle hu hm (ihb ξ_ty ξ_row) (ihr ξ_ty ξ_row) (iho ξ_ty ξ_row)
  | handleTail hu hm hf hsub _ _ ihb iho =>
    exact .handleTail hu hm (hf.renameTyRow ξ_ty ξ_row) (hsub.renameTyRow ξ_ty ξ_row)
      (ihb ξ_ty ξ_row) (iho ξ_ty ξ_row)
  | @runSt sig₀ S₀ _ ε₀ _ τ₀ hs hwτ hwε _ ih =>
    have hwτ' : WfTy (renameStore ξ_ty ξ_row S₀).regs (renameTy ξ_ty ξ_row τ₀) = true := by
      simp [renameStore, wfTy_renameTy, hwτ]
    have hwε' : WfRow (renameStore ξ_ty ξ_row S₀).regs (renameRow ξ_ty ξ_row ε₀) = true := by
      simp [renameStore, wfRow_renameRow, hwε]
    refine .runSt (hs.renameTyRow ξ_ty ξ_row) hwτ' hwε' ?_
    intro S₂ h hext₂ hFresh₂
    let S₁ : StoreCtx := { S₀ with regs := S₂.regs }
    have hext₁ : StoreExt S₀ S₁ := ⟨hext₂.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hTyped := ih S₁ h hext₁ hFresh₂ ξ_ty ξ_row
    have hextTarget : StoreExt
        (renameStore ξ_ty ξ_row { S₁ with regs := h :: S₁.regs })
        { S₂ with regs := h :: S₂.regs } :=
      ⟨fun _ hm => hm, hext₂.refs_sub, hext₂.tasks_sub⟩
    exact HasType.weakenStore hextTarget hTyped
  | stToken hIn => exact .stToken hIn
  | @refLoc _ S₀ _ _ _ _ _ hIn hlk =>
    refine HasType.refLoc (S := renameStore ξ_ty ξ_row S₀) hIn ?_
    simp [renameStore, lookupAssoc_map, hlk]
  | refNew hlk _ _ ih₁ ih₂ =>
    exact .refNew (hlk.renameTyRow ξ_ty ξ_row) (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | refGet hlk _ ih =>
    exact .refGet (hlk.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)
  | refSet hlk _ _ ih₁ ih₂ =>
    exact .refSet (hlk.renameTyRow ξ_ty ξ_row) (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | @stFrame _ S₀ _ _ _ _ _ hIn hs _ ih =>
    exact .stFrame (S := renameStore ξ_ty ξ_row S₀) hIn (hs.renameTyRow ξ_ty ξ_row)
      (ih ξ_ty ξ_row)
  | @asyncScope sig₀ S₀ _ ε₀ _ τ₀ hs hwτ hwε _ ih =>
    have hwτ' : WfTy (renameStore ξ_ty ξ_row S₀).regs (renameTy ξ_ty ξ_row τ₀) = true := by
      simp [renameStore, wfTy_renameTy, hwτ]
    have hwε' : WfRow (renameStore ξ_ty ξ_row S₀).regs (renameRow ξ_ty ξ_row ε₀) = true := by
      simp [renameStore, wfRow_renameRow, hwε]
    refine .asyncScope (hs.renameTyRow ξ_ty ξ_row) hwτ' hwε' ?_
    intro S₂ h hext₂ hFresh₂
    let S₁ : StoreCtx := { S₀ with regs := S₂.regs }
    have hext₁ : StoreExt S₀ S₁ := ⟨hext₂.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hTyped := ih S₁ h hext₁ hFresh₂ ξ_ty ξ_row
    have hextTarget : StoreExt
        (renameStore ξ_ty ξ_row { S₁ with regs := h :: S₁.regs })
        { S₂ with regs := h :: S₂.regs } :=
      ⟨fun _ hm => hm, hext₂.refs_sub, hext₂.tasks_sub⟩
    exact HasType.weakenStore hextTarget hTyped
  | scopeToken hIn => exact .scopeToken hIn
  | @taskRef _ S₀ _ _ _ _ _ hIn hlk =>
    refine HasType.taskRef (S := renameStore ξ_ty ξ_row S₀) hIn ?_
    simp [renameStore, lookupAssoc_map, hlk]
  | spawn hlk hs hsub _ _ ih₁ ih₂ =>
    exact .spawn (hlk.renameTyRow ξ_ty ξ_row) (hs.renameTyRow ξ_ty ξ_row)
      (hsub.renameTyRow ξ_ty ξ_row) (ih₁ ξ_ty ξ_row) (ih₂ ξ_ty ξ_row)
  | awaitTask hlk _ ih =>
    exact .awaitTask (hlk.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)
  | @scopeFrame _ S₀ _ _ _ _ _ hIn hs _ ih =>
    exact .scopeFrame (S := renameStore ξ_ty ξ_row S₀) hIn (hs.renameTyRow ξ_ty ξ_row)
      (ih ξ_ty ξ_row)
  | subEff hsub _ ih => exact .subEff (hsub.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)
  | conv heq _ ih => exact .conv (heq.renameTyRow ξ_ty ξ_row) (ih ξ_ty ξ_row)

theorem subst_typing {sig : EffSig} {S : StoreCtx} {Γ Γ' : Ctx} {ε : Row CoreTy}
    {σs : Nat → CoreExpr} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε e τ)
    (hσ : ∀ i t, lookupCtx Γ i = some t → ∀ {S'} (_ : StoreExt S S') (ε' : Row CoreTy), HasType sig S' Γ' ε' (σs i) t) :
    HasType sig S Γ' ε (subst σs e) τ := by
  induction ht generalizing Γ' σs with
  | unit => exact .unit
  | lit => exact .lit
  | int64Lit => exact .int64Lit
  | floatLit => exact .floatLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hσ) (ih₂ hσ)
  | ifElse _ _ _ ihc iht ihe => exact .ifElse (ihc hσ) (iht hσ) (ihe hσ)
  | var hlk => exact hσ _ _ hlk (StoreExt.refl _) _
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact .fst (ih hσ)
  | snd _ ih => exact .snd (ih hσ)
  | lam _ ih =>
    apply HasType.lam
    apply ih
    intro i t hlk S' hext ε'
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
  | app hsub _ _ ihf iha => exact .app hsub (ihf hσ) (iha hσ)
  | letIn _ _ ihv ihb =>
    refine .letIn (ihv hσ) (ihb ?_)
    intro i t hlk S' hext ε'
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
  | tailBind hf hsub _ _ ihv ihb =>
    refine .tailBind hf hsub (ihv hσ) (ihb ?_)
    intro i t hlk S' hext ε'
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
  | @tyLam sig₀ S₀ Γ₀ _ _ _ _ ih =>
    apply HasType.tyLam
    apply ih
    intro i t hlk S' hext ε'
    rw [lookupCtx_map, Option.map_eq_some_iff] at hlk
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    let S_base : StoreCtx := { S₀ with regs := S'.regs }
    have hextBase : StoreExt S₀ S_base := ⟨hext.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hTyped := (hσ i t₀ hlk₀ hextBase .empty).renameTyRow (· + 1) id
    have hextTarget : StoreExt (renameStore (· + 1) id S_base) S' :=
      ⟨fun _ hm => hm, hext.refs_sub, hext.tasks_sub⟩
    exact .subEff (.empty ε') (HasType.weakenStore hextTarget hTyped)
  | tyApp τ_arg hwf _ ih => exact .tyApp τ_arg hwf (ih hσ)
  | @rowLam sig₀ S₀ Γ₀ _ _ _ _ ih =>
    apply HasType.rowLam
    apply ih
    intro i t hlk S' hext ε'
    rw [lookupCtx_map, Option.map_eq_some_iff] at hlk
    obtain ⟨t₀, hlk₀, rfl⟩ := hlk
    let S_base : StoreCtx := { S₀ with regs := S'.regs }
    have hextBase : StoreExt S₀ S_base := ⟨hext.regs_sub, fun _ _ h => h, fun _ _ h => h⟩
    have hTyped := (hσ i t₀ hlk₀ hextBase .empty).renameTyRow id (· + 1)
    have hextTarget : StoreExt (renameStore id (· + 1) S_base) S' :=
      ⟨fun _ hm => hm, hext.refs_sub, hext.tasks_sub⟩
    exact .subEff (.empty ε') (HasType.weakenStore hextTarget hTyped)
  | rowApp r_arg hwf _ ih => exact .rowApp r_arg hwf (ih hσ)
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ hσ) (ih₂ hσ)
  | recSelect hlk _ ih => exact .recSelect hlk (ih hσ)
  | recRestrict hrem _ ih => exact .recRestrict hrem (ih hσ)
  | inj _ ih => exact .inj (ih hσ)
  | matchVar _ _ _ ihs ihbr ihrest =>
    refine .matchVar (ihs hσ) (ihbr ?_) (ihrest ?_)
    · intro i t hlk S' hext ε'
      cases i with
      | zero =>
        simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
        exact .var rfl
      | succ n =>
        simp only [lookupCtx] at hlk
        exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
    · intro i t hlk S' hext ε'
      cases i with
      | zero =>
        simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
        exact .var rfl
      | succ n =>
        simp only [lookupCtx] at hlk
        exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
  | absurdVar _ ih => exact .absurdVar (ih hσ)
  | perform hu hlk _ iha => exact .perform hu hlk (iha hσ)
  | mask hu hm _ ih => exact .mask hu hm (ih hσ)
  | handle hu hm _ _ _ ihb ihr iho =>
    exact .handle hu hm (ihb hσ) (ihr hσ) (iho hσ)
  | handleTail hu hm hf hsub _ _ ihb iho =>
    refine .handleTail hu hm hf hsub (ihb hσ) (iho ?_)
    intro i t hlk S' hext ε'
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      exact rename_typing (hσ n t hlk hext ε') (fun _ _ hlj => hlj)
  | runSt hs hwτ hwε _ ih =>
    refine .runSt hs hwτ hwε ?_
    intro S' h hext hFresh
    have hextH : StoreExt _ { S' with regs := h :: S'.regs } :=
      ⟨fun x hx => List.mem_cons_of_mem h (hext.regs_sub x hx), hext.refs_sub, hext.tasks_sub⟩
    exact ih S' h hext hFresh (fun i t hlk _ hext' ε' => hσ i t hlk (StoreExt.trans hextH hext') ε')
  | stToken hIn => exact .stToken hIn
  | refLoc hIn hlk => exact .refLoc hIn hlk
  | refNew hlk _ _ ih₁ ih₂ => exact .refNew hlk (ih₁ hσ) (ih₂ hσ)
  | refGet hlk _ ih => exact .refGet hlk (ih hσ)
  | refSet hlk _ _ ih₁ ih₂ => exact .refSet hlk (ih₁ hσ) (ih₂ hσ)
  | stFrame hIn hs _ ih => exact .stFrame hIn hs (ih hσ)
  | asyncScope hs hwτ hwε _ ih =>
    refine .asyncScope hs hwτ hwε ?_
    intro S' h hext hFresh
    have hextH : StoreExt _ { S' with regs := h :: S'.regs } :=
      ⟨fun x hx => List.mem_cons_of_mem h (hext.regs_sub x hx), hext.refs_sub, hext.tasks_sub⟩
    exact ih S' h hext hFresh (fun i t hlk _ hext' ε' => hσ i t hlk (StoreExt.trans hextH hext') ε')
  | scopeToken hIn => exact .scopeToken hIn
  | taskRef hIn hlk => exact .taskRef hIn hlk
  | spawn hlk hs hsub _ _ ih₁ ih₂ =>
    exact .spawn hlk hs hsub (ih₁ hσ) (ih₂ hσ)
  | awaitTask hlk _ ih => exact .awaitTask hlk (ih hσ)
  | scopeFrame hIn hs _ ih => exact .scopeFrame hIn hs (ih hσ)
  | subEff hsub _ ih => exact .subEff hsub (ih hσ)
  | conv heq _ ih => exact .conv heq (ih hσ)

theorem subst0_typing {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {dom τ : CoreTy} {v body : CoreExpr}
    (hv : IsValue v)
    (htv : HasType sig S Γ ε v dom)
    (htb : HasType sig S (dom :: Γ) ε body τ) :
    HasType sig S Γ ε (subst0 v body) τ := by
  apply subst_typing htb
  intro i t hlk S' hext ε'
  cases i with
  | zero =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    exact value_any_eff hv (HasType.weakenStore hext htv)
  | succ n =>
    simp only [lookupCtx] at hlk
    exact .var hlk


end Rowa.Soundness
