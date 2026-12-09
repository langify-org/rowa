import Row

namespace Rowa.Soundness

/-! ## 2. Core Types, Region-Indexed Effects & Fixed `RegionFreeTy` -/

/-- Core types of Rowa: primitives, parametric type variables (`tvar`), regions, pairs,
    row-effect arrows, structural scoped-row records & variants, `St<h>` capabilities & mutable
    `Ref<h, τ>` cells, `AsyncScope<h>` capabilities & concurrent `Task<h, τ>` handles, and
    type/row universal quantifiers. -/
inductive CoreTy where
  | unit
  | int
  | int64
  | float
  | bool
  | str
  | bytes
  | tvar      (α : Nat)
  | region    (h : Nat)
  | pair      (fst snd : CoreTy)
  | arrow     (dom cod : CoreTy) (eff : Row CoreTy)
  | record    (fields : Row CoreTy)
  | variant   (cases : Row CoreTy)
  | array     (elemTy : CoreTy)
  | chanR     (elemTy : CoreTy)
  | chanW     (elemTy : CoreTy)
  | nominal   (tag : String)
  | stCap     (h : Nat)
  | ref       (h : Nat) (valTy : CoreTy)
  | scope     (h : Nat)
  | task      (h : Nat) (valTy : CoreTy)
  | forallTy  (body : CoreTy)
  | forallRow (body : CoreTy)
  deriving Repr

/-- Region-indexed `St<h>` effect label in effect rows. -/
def effSt (h : Nat) : String :=
  String.ofList ('S' :: 't' :: '#' :: List.replicate h 'I')

/-- Region-indexed `AsyncScope<h>` effect label in effect rows. -/
def effScope (h : Nat) : String :=
  String.ofList ('A' :: 'S' :: '#' :: List.replicate h 'I')

theorem effSt_toList (h : Nat) : (effSt h).toList = 'S' :: 't' :: '#' :: List.replicate h 'I' := by
  simp [effSt]

theorem effScope_toList (h : Nat) : (effScope h).toList = 'A' :: 'S' :: '#' :: List.replicate h 'I' := by
  simp [effScope]

theorem effSt_injective {h₁ h₂ : Nat} (hEq : effSt h₁ = effSt h₂) : h₁ = h₂ := by
  have hL : (effSt h₁).toList = (effSt h₂).toList := congrArg String.toList hEq
  rw [effSt_toList, effSt_toList] at hL
  have hLen := congrArg List.length hL
  simp at hLen
  exact hLen

theorem effScope_injective {h₁ h₂ : Nat} (hEq : effScope h₁ = effScope h₂) : h₁ = h₂ := by
  have hL : (effScope h₁).toList = (effScope h₂).toList := congrArg String.toList hEq
  rw [effScope_toList, effScope_toList] at hL
  have hLen := congrArg List.length hL
  simp at hLen
  exact hLen

theorem effSt_ne_effScope (h₁ h₂ : Nat) : effSt h₁ ≠ effScope h₂ := by
  intro hEq
  have hL : (effSt h₁).toList = (effScope h₂).toList := congrArg String.toList hEq
  rw [effSt_toList, effScope_toList] at hL
  cases hL


theorem not_isUserEff_effSt (h : Nat) : IsUserEff (effSt h) = false := by
  simp [IsUserEff, effSt_toList]

theorem not_isUserEff_effScope (h : Nat) : IsUserEff (effScope h) = false := by
  simp [IsUserEff, effScope_toList]

theorem userEff_ne_effSt {l : String} (hu : IsUserEff l = true) (h : Nat) : l ≠ effSt h := by
  intro hEq
  subst hEq
  rw [not_isUserEff_effSt] at hu
  cases hu

theorem userEff_ne_effScope {l : String} (hu : IsUserEff l = true) (h : Nat) : l ≠ effScope h := by
  intro hEq
  subst hEq
  rw [not_isUserEff_effScope] at hu
  cases hu

/-- Canonical effect-row payload associated with an effect label: `.region h` for `effSt h` and
    `effScope h`, and `.unit` for user algebraic effects. -/
def effPayload (l : String) : CoreTy :=
  match l.toList with
  | 'S' :: 't' :: '#' :: rest =>
      if rest.all (· == 'I') then .region rest.length else .unit
  | 'A' :: 'S' :: '#' :: rest =>
      if rest.all (· == 'I') then .region rest.length else .unit
  | _ => .unit

private theorem replicate_all_I (h : Nat) : (List.replicate h 'I').all (· == 'I') = true := by
  induction h with
  | zero => rfl
  | succ _ ih => simp [List.replicate, ih]

theorem effPayload_effSt (h : Nat) : effPayload (effSt h) = .region h := by
  unfold effPayload
  rw [effSt_toList]
  have _ := replicate_all_I h
  simp

theorem effPayload_effScope (h : Nat) : effPayload (effScope h) = .region h := by
  unfold effPayload
  rw [effScope_toList]
  have _ := replicate_all_I h
  simp

theorem effPayload_user {l : String} (hu : IsUserEff l = true) : effPayload l = .unit := by
  unfold IsUserEff at hu
  unfold effPayload
  cases h1 : l.toList with
  | nil => rfl
  | cons c1 r1 =>
    cases r1 with
    | nil => simp
    | cons c2 r2 =>
      cases r2 with
      | nil => simp
      | cons c3 r3 =>
        by_cases hSt : c1 = 'S' ∧ c2 = 't' ∧ c3 = '#'
        · obtain ⟨rfl, rfl, rfl⟩ := hSt
          simp [h1] at hu
        · by_cases hAs : c1 = 'A' ∧ c2 = 'S' ∧ c3 = '#'
          · obtain ⟨rfl, rfl, rfl⟩ := hAs
            simp [h1] at hu
          · split
            · rename_i heq
              simp only [List.cons.injEq] at heq
              exact False.elim (hSt ⟨heq.1, heq.2.1, heq.2.2.1⟩)
            · rename_i heq
              simp only [List.cons.injEq] at heq
              exact False.elim (hAs ⟨heq.1, heq.2.1, heq.2.2.1⟩)
            · rfl

/-- Well-formed canonical effect row: every extended label carries its canonical payload. -/
def WfEffRow : Row CoreTy → Prop
  | .empty          => True
  | .var _          => True
  | .extend l p tl  => p = effPayload l ∧ WfEffRow tl

theorem WfEffRow.lookup_payload {r : Row CoreTy} {l : String} {p : CoreTy}
    (hwf : WfEffRow r) (hlk : LookupRow l r p) : p = effPayload l := by
  induction hlk with
  | here => exact hwf.1
  | there _ _ ih => exact ih hwf.2

theorem WfEffRow.lookup_if_not_notIn {r : Row CoreTy} (l : String)
    (hc : RowClosed r = true) (hwf : WfEffRow r) (hIn : RowNotIn l r = false) :
    LookupRow l r (effPayload l) := by
  induction r with
  | empty => cases hIn
  | var _ => cases hc
  | extend l' p tl ih =>
    obtain ⟨hp, hwfTl⟩ := hwf
    by_cases hEq : l = l'
    · subst hEq; subst hp; exact .here
    · have hneB : (l != l') = true := bne_iff_ne.mpr hEq
      simp only [RowNotIn, hneB, Bool.true_and] at hIn
      exact .there hEq (ih hc hwfTl hIn)

theorem WfEffRow.remove {r r' : Row CoreTy} {l : String} {p : CoreTy}
    (hwf : WfEffRow r) (hrem : RemoveRow l r p r') : WfEffRow r' := by
  induction hrem with
  | here => exact hwf.2
  | there _ _ ih => exact ⟨hwf.1, ih hwf.2⟩

theorem RemoveRow.lookup_other {α : Type} {l l' : String} {r r' : Row α} {v w : α}
    (hrem : RemoveRow l r v r') (hne : l' ≠ l) (hlk : LookupRow l' r w) : LookupRow l' r' w := by
  induction hrem with
  | here =>
    cases hlk with
    | here => exact False.elim (hne rfl)
    | there _ htl => exact htl
  | there _ _ ih =>
    cases hlk with
    | here => exact .here
    | there hne' htl => exact .there hne' (ih htl)

theorem RowSub.step_wfEffRow {r : Row CoreTy} (l : String)
    (hc : RowClosed r = true) (hwf : WfEffRow r) :
    RowSub r (.extend l (effPayload l) r) := by
  cases hni : RowNotIn l r
  · exact .step_dup (WfEffRow.lookup_if_not_notIn l hc hwf hni)
  · exact .step_closed hc hni

theorem WfEffRow.append {r₁ r₂ : Row CoreTy} (hc₁ : RowClosed r₁ = true)
    (hw₁ : WfEffRow r₁) (hw₂ : WfEffRow r₂) :
    WfEffRow (appendRow r₁ r₂) := by
  induction r₁ with
  | empty => exact hw₂
  | var _ => cases hc₁
  | extend _ _ _ ih => exact ⟨hw₁.1, ih hc₁ hw₁.2⟩

theorem RowClosed.append {α : Type} {r₁ r₂ : Row α}
    (hc₁ : RowClosed r₁ = true) (hc₂ : RowClosed r₂ = true) :
    RowClosed (appendRow r₁ r₂) = true := by
  induction r₁ with
  | empty => exact hc₂
  | var _ => cases hc₁
  | extend _ _ _ ih => exact ih hc₁

theorem RowSub.append_right_wfEffRow {r₁ r₂ : Row CoreTy}
    (hc₁ : RowClosed r₁ = true) (hw₁ : WfEffRow r₁)
    (hc₂ : RowClosed r₂ = true) (hw₂ : WfEffRow r₂) :
    RowSub r₂ (appendRow r₁ r₂) := by
  induction r₁ with
  | empty => exact .refl r₂
  | var _ => cases hc₁
  | extend l p tl ih =>
    obtain ⟨rfl, hwTl⟩ := hw₁
    exact .trans (ih hc₁ hwTl)
      (RowSub.step_wfEffRow l (RowClosed.append hc₁ hc₂) (WfEffRow.append hc₁ hwTl hw₂))

/-! ### Fixed `RegionFreeTy` / `RegionFreeRow` & Region Well-Formedness (`WfTy` / `WfRow`) -/

mutual
  /-- Complete region non-escape check on types: checks arrow domains, codomains, **and** effect
      rows (`RegionFreeRow h eff`), as well as record rows, variant rows, `St<h>`/`Ref<h, τ>`,
      `AsyncScope<h>`/`Task<h, τ>`, region witnesses, and polymorphic bodies. -/
  def RegionFreeTy (h : Nat) : CoreTy → Bool
    | .unit | .int | .int64 | .float | .bool | .str | .bytes | .tvar _ | .nominal _ => true
    | .region h'     => h != h'
    | .pair t₁ t₂    => RegionFreeTy h t₁ && RegionFreeTy h t₂
    | .arrow d c eff => RegionFreeTy h d && RegionFreeTy h c && RegionFreeRow h eff
    | .record r      => RegionFreeRow h r
    | .variant r     => RegionFreeRow h r
    | .array t | .chanR t | .chanW t => RegionFreeTy h t
    | .stCap h'      => h != h'
    | .ref h' t      => (h != h') && RegionFreeTy h t
    | .scope h'      => h != h'
    | .task h' t     => (h != h') && RegionFreeTy h t
    | .forallTy b    => RegionFreeTy h b
    | .forallRow b   => RegionFreeTy h b

  /-- Complete region non-escape check on rows: ensures region `h` does not appear in any payload
      (including `.region h` payloads of `effSt h` and `effScope h`!). -/
  def RegionFreeRow (h : Nat) : Row CoreTy → Bool
    | .empty          => true
    | .var _          => true
    | .extend _ p tl  => RegionFreeTy h p && RegionFreeRow h tl
end

mutual
  /-- Every concrete region constant `h` in `t` belongs to the allocated region list `regs`. -/
  def WfTy (regs : List Nat) : CoreTy → Bool
    | .unit | .int | .int64 | .float | .bool | .str | .bytes | .tvar _ | .nominal _ => true
    | .region h      => regs.contains h
    | .pair t₁ t₂    => WfTy regs t₁ && WfTy regs t₂
    | .arrow d c eff => WfTy regs d && WfTy regs c && WfRow regs eff
    | .record r      => WfRow regs r
    | .variant r     => WfRow regs r
    | .array t | .chanR t | .chanW t => WfTy regs t
    | .stCap h       => regs.contains h
    | .ref h t       => regs.contains h && WfTy regs t
    | .scope h       => regs.contains h
    | .task h t      => regs.contains h && WfTy regs t
    | .forallTy b    => WfTy regs b
    | .forallRow b   => WfTy regs b

  def WfRow (regs : List Nat) : Row CoreTy → Bool
    | .empty          => true
    | .var _          => true
    | .extend _ p tl  => WfTy regs p && WfRow regs tl
end

private theorem not_mem_ne {regs : List Nat} {h h' : Nat}
    (hFresh : h ∉ regs) (hIn : regs.contains h' = true) : (h != h') = true := by
  apply bne_iff_ne.mpr
  intro hEq
  subst hEq
  exact hFresh (List.contains_iff_mem.mp hIn)

mutual
  theorem wfTy_regionFree {regs : List Nat} {h : Nat} (t : CoreTy)
      (hFresh : h ∉ regs) (hwf : WfTy regs t = true) :
      RegionFreeTy h t = true := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | tvar _ | nominal _ => rfl
    | region h' => exact not_mem_ne hFresh hwf
    | stCap h' => exact not_mem_ne hFresh hwf
    | scope h' => exact not_mem_ne hFresh hwf
    | pair t₁ t₂ =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [RegionFreeTy, Bool.and_eq_true]
      exact ⟨wfTy_regionFree t₁ hFresh hwf.1, wfTy_regionFree t₂ hFresh hwf.2⟩
    | arrow d c eff =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [RegionFreeTy, Bool.and_eq_true]
      exact ⟨⟨wfTy_regionFree d hFresh hwf.1.1, wfTy_regionFree c hFresh hwf.1.2⟩,
             wfRow_regionFree eff hFresh hwf.2⟩
    | record r => exact wfRow_regionFree r hFresh hwf
    | variant r => exact wfRow_regionFree r hFresh hwf
    | ref h' sub =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [RegionFreeTy, Bool.and_eq_true]
      exact ⟨not_mem_ne hFresh hwf.1, wfTy_regionFree sub hFresh hwf.2⟩
    | task h' sub =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [RegionFreeTy, Bool.and_eq_true]
      exact ⟨not_mem_ne hFresh hwf.1, wfTy_regionFree sub hFresh hwf.2⟩
    | array sub | chanR sub | chanW sub => exact wfTy_regionFree sub hFresh hwf
    | forallTy b => exact wfTy_regionFree b hFresh hwf
    | forallRow b => exact wfTy_regionFree b hFresh hwf

  theorem wfRow_regionFree {regs : List Nat} {h : Nat} (r : Row CoreTy)
      (hFresh : h ∉ regs) (hwf : WfRow regs r = true) :
      RegionFreeRow h r = true := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl =>
      simp only [WfRow, Bool.and_eq_true] at hwf
      simp only [RegionFreeRow, Bool.and_eq_true]
      exact ⟨wfTy_regionFree p hFresh hwf.1, wfRow_regionFree tl hFresh hwf.2⟩
end

mutual
  theorem wfTy_mono {regs₁ regs₂ : List Nat} (t : CoreTy)
      (hsub : ∀ x ∈ regs₁, x ∈ regs₂) (hwf : WfTy regs₁ t = true) :
      WfTy regs₂ t = true := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | tvar _ | nominal _ => rfl
    | region h | stCap h | scope h =>
      exact List.contains_iff_mem.mpr (hsub h (List.contains_iff_mem.mp hwf))
    | pair t₁ t₂ =>
      simp only [WfTy, Bool.and_eq_true] at hwf ⊢
      exact ⟨wfTy_mono t₁ hsub hwf.1, wfTy_mono t₂ hsub hwf.2⟩
    | arrow d c eff =>
      simp only [WfTy, Bool.and_eq_true] at hwf ⊢
      exact ⟨⟨wfTy_mono d hsub hwf.1.1, wfTy_mono c hsub hwf.1.2⟩, wfRow_mono eff hsub hwf.2⟩
    | record r | variant r => exact wfRow_mono r hsub hwf
    | ref h sub | task h sub =>
      simp only [WfTy, Bool.and_eq_true] at hwf ⊢
      exact ⟨List.contains_iff_mem.mpr (hsub h (List.contains_iff_mem.mp hwf.1)),
             wfTy_mono sub hsub hwf.2⟩
    | array sub | chanR sub | chanW sub | forallTy sub | forallRow sub => exact wfTy_mono sub hsub hwf

  theorem wfRow_mono {regs₁ regs₂ : List Nat} (r : Row CoreTy)
      (hsub : ∀ x ∈ regs₁, x ∈ regs₂) (hwf : WfRow regs₁ r = true) :
      WfRow regs₂ r = true := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl =>
      simp only [WfRow, Bool.and_eq_true] at hwf ⊢
      exact ⟨wfTy_mono p hsub hwf.1, wfRow_mono tl hsub hwf.2⟩
end

theorem RegionFreeRow.not_lookup_region {h : Nat} {r : Row CoreTy}
    (hrf : RegionFreeRow h r = true) (l : String) :
    ¬ LookupRow l r (.region h) := by
  intro hlk
  induction r with
  | empty | var _ => cases hlk
  | extend _ _ _ ih =>
    simp only [RegionFreeRow, Bool.and_eq_true] at hrf
    cases hlk with
    | here =>
      simp [RegionFreeTy] at hrf
    | there _ htl =>
      exact ih hrf.2 htl

/-- Type equivalence induced by Leijen `RowEquiv` across structural records, variants, and arrow effects. -/
inductive TyEquiv : CoreTy → CoreTy → Prop where
  | refl (t : CoreTy) :
      TyEquiv t t
  | symm {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv t₂ t₁
  | trans {t₁ t₂ t₃ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv t₂ t₃ → TyEquiv t₁ t₃
  | pair {a₁ a₂ b₁ b₂ : CoreTy} :
      TyEquiv a₁ a₂ → TyEquiv b₁ b₂ → TyEquiv (.pair a₁ b₁) (.pair a₂ b₂)
  | arrow {d₁ d₂ c₁ c₂ : CoreTy} {e₁ e₂ : Row CoreTy} :
      TyEquiv d₁ d₂ → TyEquiv c₁ c₂ → RowEquiv e₁ e₂ →
      TyEquiv (.arrow d₁ c₁ e₁) (.arrow d₂ c₂ e₂)
  | record {r₁ r₂ : Row CoreTy} :
      RowEquiv r₁ r₂ → TyEquiv (.record r₁) (.record r₂)
  | variant {r₁ r₂ : Row CoreTy} :
      RowEquiv r₁ r₂ → TyEquiv (.variant r₁) (.variant r₂)
  | array {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv (.array t₁) (.array t₂)
  | chanR {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv (.chanR t₁) (.chanR t₂)
  | chanW {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv (.chanW t₁) (.chanW t₂)
  | ref {h : Nat} {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv (.ref h t₁) (.ref h t₂)
  | task {h : Nat} {t₁ t₂ : CoreTy} :
      TyEquiv t₁ t₂ → TyEquiv (.task h t₁) (.task h t₂)
  | forallTy {b₁ b₂ : CoreTy} :
      TyEquiv b₁ b₂ → TyEquiv (.forallTy b₁) (.forallTy b₂)
  | forallRow {b₁ b₂ : CoreTy} :
      TyEquiv b₁ b₂ → TyEquiv (.forallRow b₁) (.forallRow b₂)

theorem RowEquiv.regionFreeRow {h : Nat} {r₁ r₂ : Row CoreTy} (heq : RowEquiv r₁ r₂) :
    RegionFreeRow h r₁ = RegionFreeRow h r₂ := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong _ ih => simp [RegionFreeRow, ih]
  | swap _ => simp [RegionFreeRow, Bool.and_left_comm]

theorem TyEquiv.regionFreeTy {h : Nat} {t₁ t₂ : CoreTy} (heq : TyEquiv t₁ t₂) :
    RegionFreeTy h t₁ = RegionFreeTy h t₂ := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pair _ _ ih₁ ih₂ => simp [RegionFreeTy, ih₁, ih₂]
  | arrow _ _ hre ih₁ ih₂ => simp [RegionFreeTy, ih₁, ih₂, hre.regionFreeRow]
  | record hre | variant hre => simp [RegionFreeTy, hre.regionFreeRow]
  | array _ ih | chanR _ ih | chanW _ ih | ref _ ih | task _ ih | forallTy _ ih | forallRow _ ih => simp [RegionFreeTy, ih]

/-! ### Parametric Type & Row Renaming and Parallel Simultaneous Substitution -/

def liftIdx (ξ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ξ n + 1

mutual
  def renameTy (ξ_ty ξ_row : Nat → Nat) : CoreTy → CoreTy
    | .unit          => .unit
    | .int           => .int
    | .int64         => .int64
    | .float         => .float
    | .bool          => .bool
    | .str           => .str
    | .bytes         => .bytes
    | .tvar α        => .tvar (ξ_ty α)
    | .region h      => .region h
    | .pair t₁ t₂    => .pair (renameTy ξ_ty ξ_row t₁) (renameTy ξ_ty ξ_row t₂)
    | .arrow d c eff => .arrow (renameTy ξ_ty ξ_row d) (renameTy ξ_ty ξ_row c) (renameRow ξ_ty ξ_row eff)
    | .record r      => .record (renameRow ξ_ty ξ_row r)
    | .variant r     => .variant (renameRow ξ_ty ξ_row r)
    | .array t       => .array (renameTy ξ_ty ξ_row t)
    | .chanR t       => .chanR (renameTy ξ_ty ξ_row t)
    | .chanW t       => .chanW (renameTy ξ_ty ξ_row t)
    | .nominal tag   => .nominal tag
    | .stCap h       => .stCap h
    | .ref h t       => .ref h (renameTy ξ_ty ξ_row t)
    | .scope h       => .scope h
    | .task h t      => .task h (renameTy ξ_ty ξ_row t)
    | .forallTy b    => .forallTy (renameTy (liftIdx ξ_ty) ξ_row b)
    | .forallRow b   => .forallRow (renameTy ξ_ty (liftIdx ξ_row) b)

  def renameRow (ξ_ty ξ_row : Nat → Nat) : Row CoreTy → Row CoreTy
    | .empty         => .empty
    | .var rv        => .var (ξ_row rv)
    | .extend l p tl => .extend l (renameTy ξ_ty ξ_row p) (renameRow ξ_ty ξ_row tl)
end

abbrev shiftTy : CoreTy → CoreTy := renameTy (· + 1) id
abbrev shiftTyInRow : Row CoreTy → Row CoreTy := renameRow (· + 1) id
abbrev shiftRowInTy : CoreTy → CoreTy := renameTy id (· + 1)
abbrev shiftRow : Row CoreTy → Row CoreTy := renameRow id (· + 1)

def liftSubstTy (σ_ty : Nat → CoreTy) : Nat → CoreTy
  | 0     => .tvar 0
  | n + 1 => shiftTy (σ_ty n)

def liftSubstRow (σ_row : Nat → Row CoreTy) : Nat → Row CoreTy
  | 0     => .var 0
  | n + 1 => shiftRow (σ_row n)

mutual
  def substTy (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) : CoreTy → CoreTy
    | .unit          => .unit
    | .int           => .int
    | .int64         => .int64
    | .float         => .float
    | .bool          => .bool
    | .str           => .str
    | .bytes         => .bytes
    | .tvar α        => σ_ty α
    | .region h      => .region h
    | .pair t₁ t₂    => .pair (substTy σ_ty σ_row t₁) (substTy σ_ty σ_row t₂)
    | .arrow d c eff => .arrow (substTy σ_ty σ_row d) (substTy σ_ty σ_row c) (substRow σ_ty σ_row eff)
    | .record r      => .record (substRow σ_ty σ_row r)
    | .variant r     => .variant (substRow σ_ty σ_row r)
    | .array t       => .array (substTy σ_ty σ_row t)
    | .chanR t       => .chanR (substTy σ_ty σ_row t)
    | .chanW t       => .chanW (substTy σ_ty σ_row t)
    | .nominal tag   => .nominal tag
    | .stCap h       => .stCap h
    | .ref h t       => .ref h (substTy σ_ty σ_row t)
    | .scope h       => .scope h
    | .task h t      => .task h (substTy σ_ty σ_row t)
    | .forallTy b    => .forallTy (substTy (liftSubstTy σ_ty) (fun rv => shiftTyInRow (σ_row rv)) b)
    | .forallRow b   => .forallRow (substTy (fun α => shiftRowInTy (σ_ty α)) (liftSubstRow σ_row) b)

  def substRow (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) : Row CoreTy → Row CoreTy
    | .empty         => .empty
    | .var rv        => σ_row rv
    | .extend l p tl => .extend l (substTy σ_ty σ_row p) (substRow σ_ty σ_row tl)
end

def singleSubstTy (arg : CoreTy) : Nat → CoreTy
  | 0     => arg
  | n + 1 => .tvar n

def singleSubstRow (arg : Row CoreTy) : Nat → Row CoreTy
  | 0     => arg
  | n + 1 => .var n

def substTy0 (arg : CoreTy) (body : CoreTy) : CoreTy :=
  substTy (singleSubstTy arg) Row.var body

def substRowInTy0 (arg : Row CoreTy) (body : CoreTy) : CoreTy :=
  substTy CoreTy.tvar (singleSubstRow arg) body

private theorem liftIdx_id : ∀ n, liftIdx id n = n
  | 0     => rfl
  | _ + 1 => rfl

mutual
  theorem renameTy_id (t : CoreTy) {ξ_ty ξ_row : Nat → Nat}
      (hty : ∀ α, ξ_ty α = α) (hrow : ∀ rv, ξ_row rv = rv) :
      renameTy ξ_ty ξ_row t = t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | region _ | stCap _ | scope _ => rfl
    | tvar α => simp [renameTy, hty]
    | pair a b => simp [renameTy, renameTy_id a hty hrow, renameTy_id b hty hrow]
    | arrow d c eff =>
      simp [renameTy, renameTy_id d hty hrow, renameTy_id c hty hrow, renameRow_id eff hty hrow]
    | record r | variant r => simp [renameTy, renameRow_id r hty hrow]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [renameTy, renameTy_id s hty hrow]
    | forallTy b =>
      simp only [renameTy, CoreTy.forallTy.injEq]
      exact renameTy_id b (fun | 0 => rfl | n + 1 => congrArg (· + 1) (hty n)) hrow
    | forallRow b =>
      simp only [renameTy, CoreTy.forallRow.injEq]
      exact renameTy_id b hty (fun | 0 => rfl | n + 1 => congrArg (· + 1) (hrow n))

  theorem renameRow_id (r : Row CoreTy) {ξ_ty ξ_row : Nat → Nat}
      (hty : ∀ α, ξ_ty α = α) (hrow : ∀ rv, ξ_row rv = rv) :
      renameRow ξ_ty ξ_row r = r := by
    cases r with
    | empty => rfl
    | var rv => simp [renameRow, hrow]
    | extend _ p tl => simp [renameRow, renameTy_id p hty hrow, renameRow_id tl hty hrow]
end

mutual
  theorem renameTy_comp (t : CoreTy) (ξ₁ ζ₁ ξ₂ ζ₂ : Nat → Nat) :
      renameTy ξ₂ ζ₂ (renameTy ξ₁ ζ₁ t) = renameTy (ξ₂ ∘ ξ₁) (ζ₂ ∘ ζ₁) t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => rfl
    | pair a b => simp [renameTy, renameTy_comp a, renameTy_comp b]
    | arrow d c eff => simp [renameTy, renameTy_comp d, renameTy_comp c, renameRow_comp eff]
    | record r | variant r => simp [renameTy, renameRow_comp r]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [renameTy, renameTy_comp s]
    | forallTy b =>
      simp only [renameTy, CoreTy.forallTy.injEq]
      rw [renameTy_comp b]
      have hLift : (liftIdx ξ₂ ∘ liftIdx ξ₁) = liftIdx (ξ₂ ∘ ξ₁) := by
        funext n; cases n <;> rfl
      rw [hLift]
    | forallRow b =>
      simp only [renameTy, CoreTy.forallRow.injEq]
      rw [renameTy_comp b]
      have hLift : (liftIdx ζ₂ ∘ liftIdx ζ₁) = liftIdx (ζ₂ ∘ ζ₁) := by
        funext n; cases n <;> rfl
      rw [hLift]

  theorem renameRow_comp (r : Row CoreTy) (ξ₁ ζ₁ ξ₂ ζ₂ : Nat → Nat) :
      renameRow ξ₂ ζ₂ (renameRow ξ₁ ζ₁ r) = renameRow (ξ₂ ∘ ξ₁) (ζ₂ ∘ ζ₁) r := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl => simp [renameRow, renameTy_comp p, renameRow_comp tl]
end

mutual
  theorem substTy_id (t : CoreTy) {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, σ_ty α = .tvar α) (hrow : ∀ rv, σ_row rv = .var rv) :
      substTy σ_ty σ_row t = t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | region _ | stCap _ | scope _ => rfl
    | tvar α => exact hty α
    | pair a b => simp [substTy, substTy_id a hty hrow, substTy_id b hty hrow]
    | arrow d c eff =>
      simp [substTy, substTy_id d hty hrow, substTy_id c hty hrow, substRow_id eff hty hrow]
    | record r | variant r => simp [substTy, substRow_id r hty hrow]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [substTy, substTy_id s hty hrow]
    | forallTy b =>
      simp only [substTy, CoreTy.forallTy.injEq]
      apply substTy_id b
      · intro n; cases n with
        | zero => rfl
        | succ m => simp [liftSubstTy, hty m, shiftTy, renameTy]
      · intro rv; simp [hrow rv, shiftTyInRow, renameRow]
    | forallRow b =>
      simp only [substTy, CoreTy.forallRow.injEq]
      apply substTy_id b
      · intro α; simp [hty α, shiftRowInTy, renameTy]
      · intro n; cases n with
        | zero => rfl
        | succ m => simp [liftSubstRow, hrow m, shiftRow, renameRow]

  theorem substRow_id (r : Row CoreTy) {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, σ_ty α = .tvar α) (hrow : ∀ rv, σ_row rv = .var rv) :
      substRow σ_ty σ_row r = r := by
    cases r with
    | empty => rfl
    | var rv => exact hrow rv
    | extend _ p tl => simp [substRow, substTy_id p hty hrow, substRow_id tl hty hrow]
end

mutual
  theorem substTy_renameTy (t : CoreTy) (ξ_ty ξ_row : Nat → Nat)
      (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
      substTy σ_ty σ_row (renameTy ξ_ty ξ_row t) =
      substTy (σ_ty ∘ ξ_ty) (σ_row ∘ ξ_row) t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => rfl
    | pair a b => simp [renameTy, substTy, substTy_renameTy a, substTy_renameTy b]
    | arrow d c eff =>
      simp [renameTy, substTy, substTy_renameTy d, substTy_renameTy c, substRow_renameRow eff]
    | record r | variant r => simp [renameTy, substTy, substRow_renameRow r]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [renameTy, substTy, substTy_renameTy s]
    | forallTy b =>
      simp only [renameTy, substTy, CoreTy.forallTy.injEq]
      rw [substTy_renameTy b]
      have hLift : (liftSubstTy σ_ty ∘ liftIdx ξ_ty) = liftSubstTy (σ_ty ∘ ξ_ty) := by
        funext n; cases n <;> rfl
      rw [hLift]
      rfl
    | forallRow b =>
      simp only [renameTy, substTy, CoreTy.forallRow.injEq]
      rw [substTy_renameTy b]
      have hLift : (liftSubstRow σ_row ∘ liftIdx ξ_row) = liftSubstRow (σ_row ∘ ξ_row) := by
        funext n; cases n <;> rfl
      rw [hLift]
      rfl

  theorem substRow_renameRow (r : Row CoreTy) (ξ_ty ξ_row : Nat → Nat)
      (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
      substRow σ_ty σ_row (renameRow ξ_ty ξ_row r) =
      substRow (σ_ty ∘ ξ_ty) (σ_row ∘ ξ_row) r := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl => simp [renameRow, substRow, substTy_renameTy p, substRow_renameRow tl]
end

mutual
  theorem renameTy_substTy (t : CoreTy) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
      (ξ_ty ξ_row : Nat → Nat) :
      renameTy ξ_ty ξ_row (substTy σ_ty σ_row t) =
      substTy (fun α => renameTy ξ_ty ξ_row (σ_ty α)) (fun rv => renameRow ξ_ty ξ_row (σ_row rv)) t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => rfl
    | pair a b => simp [substTy, renameTy, renameTy_substTy a, renameTy_substTy b]
    | arrow d c eff =>
      simp [substTy, renameTy, renameTy_substTy d, renameTy_substTy c, renameRow_substRow eff]
    | record r | variant r => simp [substTy, renameTy, renameRow_substRow r]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [substTy, renameTy, renameTy_substTy s]
    | forallTy b =>
      simp only [substTy, renameTy, CoreTy.forallTy.injEq]
      rw [renameTy_substTy b]
      congr 1
      · funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstTy, shiftTy, renameTy_comp]
          rfl
      · funext rv
        simp only [shiftTyInRow, renameRow_comp]
        rfl
    | forallRow b =>
      simp only [substTy, renameTy, CoreTy.forallRow.injEq]
      rw [renameTy_substTy b]
      congr 1
      · funext α
        simp only [shiftRowInTy, renameTy_comp]
        rfl
      · funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstRow, shiftRow, renameRow_comp]
          rfl

  theorem renameRow_substRow (r : Row CoreTy) (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
      (ξ_ty ξ_row : Nat → Nat) :
      renameRow ξ_ty ξ_row (substRow σ_ty σ_row r) =
      substRow (fun α => renameTy ξ_ty ξ_row (σ_ty α)) (fun rv => renameRow ξ_ty ξ_row (σ_row rv)) r := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl => simp [substRow, renameRow, renameTy_substTy p, renameRow_substRow tl]
end

mutual
  theorem substTy_comp (t : CoreTy)
      (σ₁ : Nat → CoreTy) (ρ₁ : Nat → Row CoreTy)
      (σ₂ : Nat → CoreTy) (ρ₂ : Nat → Row CoreTy) :
      substTy σ₂ ρ₂ (substTy σ₁ ρ₁ t) =
      substTy (fun α => substTy σ₂ ρ₂ (σ₁ α)) (fun rv => substRow σ₂ ρ₂ (ρ₁ rv)) t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => rfl
    | pair a b => simp [substTy, substTy_comp a, substTy_comp b]
    | arrow d c eff => simp [substTy, substTy_comp d, substTy_comp c, substRow_comp eff]
    | record r | variant r => simp [substTy, substRow_comp r]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [substTy, substTy_comp s]
    | forallTy b =>
      simp only [substTy, CoreTy.forallTy.injEq]
      rw [substTy_comp b]
      congr 1
      · funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstTy, shiftTy, substTy_renameTy, renameTy_substTy]
          rfl
      · funext rv
        simp only [shiftTyInRow, substRow_renameRow, renameRow_substRow]
        rfl
    | forallRow b =>
      simp only [substTy, CoreTy.forallRow.injEq]
      rw [substTy_comp b]
      congr 1
      · funext α
        simp only [shiftRowInTy, substTy_renameTy, renameTy_substTy]
        rfl
      · funext n; cases n with
        | zero => rfl
        | succ m =>
          simp only [liftSubstRow, shiftRow, substRow_renameRow, renameRow_substRow]
          rfl

  theorem substRow_comp (r : Row CoreTy)
      (σ₁ : Nat → CoreTy) (ρ₁ : Nat → Row CoreTy)
      (σ₂ : Nat → CoreTy) (ρ₂ : Nat → Row CoreTy) :
      substRow σ₂ ρ₂ (substRow σ₁ ρ₁ r) =
      substRow (fun α => substTy σ₂ ρ₂ (σ₁ α)) (fun rv => substRow σ₂ ρ₂ (ρ₁ rv)) r := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl => simp [substRow, substTy_comp p, substRow_comp tl]
end

theorem substTy0_shiftTy (arg : CoreTy) (t : CoreTy) :
    substTy (singleSubstTy arg) Row.var (shiftTy t) = t := by
  rw [shiftTy, substTy_renameTy]
  exact substTy_id t (fun _ => rfl) (fun _ => rfl)

theorem substTy0_shiftTyInRow (arg : CoreTy) (r : Row CoreTy) :
    substRow (singleSubstTy arg) Row.var (shiftTyInRow r) = r := by
  rw [shiftTyInRow, substRow_renameRow]
  exact substRow_id r (fun _ => rfl) (fun _ => rfl)

theorem substRowInTy0_shiftRowInTy (arg : Row CoreTy) (t : CoreTy) :
    substTy CoreTy.tvar (singleSubstRow arg) (shiftRowInTy t) = t := by
  rw [shiftRowInTy, substTy_renameTy]
  exact substTy_id t (fun _ => rfl) (fun _ => rfl)

theorem substRowInTy0_shiftRow (arg : Row CoreTy) (r : Row CoreTy) :
    substRow CoreTy.tvar (singleSubstRow arg) (shiftRow r) = r := by
  rw [shiftRow, substRow_renameRow]
  exact substRow_id r (fun _ => rfl) (fun _ => rfl)

/-! ### Preservation of Row & Type Relations Under Type/Row Substitution -/

theorem LookupRow.substTyRow {l : String} {r : Row CoreTy} {v : CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hlk : LookupRow l r v) :
    LookupRow l (substRow σ_ty σ_row r) (substTy σ_ty σ_row v) := by
  induction hlk with
  | here => exact .here
  | there hne _ ih => exact .there hne ih

theorem RemoveRow.substTyRow {l : String} {r r' : Row CoreTy} {v : CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hrem : RemoveRow l r v r') :
    RemoveRow l (substRow σ_ty σ_row r) (substTy σ_ty σ_row v) (substRow σ_ty σ_row r') := by
  induction hrem with
  | here => exact .here
  | there hne _ ih => exact .there hne ih

theorem RowEquiv.substTyRow {r₁ r₂ : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (heq : RowEquiv r₁ r₂) :
    RowEquiv (substRow σ_ty σ_row r₁) (substRow σ_ty σ_row r₂) := by
  induction heq with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong _ ih => exact .cong ih
  | swap h12 => exact .swap h12

theorem RowClosed.substTyRow {r : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hc : RowClosed r = true) :
    RowClosed (substRow σ_ty σ_row r) = true := by
  induction r with
  | empty => rfl
  | var _ => cases hc
  | extend _ _ _ ih => exact ih hc

theorem RowNotIn.substTyRow_closed {l : String} {r : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hc : RowClosed r = true) (hni : RowNotIn l r = true) :
    RowNotIn l (substRow σ_ty σ_row r) = true := by
  induction r with
  | empty => rfl
  | var _ => cases hc
  | extend l' _ tl ih =>
    simp only [substRow, RowNotIn, Bool.and_eq_true] at hni ⊢
    exact ⟨hni.1, ih hc hni.2⟩

theorem RowSub.substTyRow {r₁ r₂ : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hsub : RowSub r₁ r₂) :
    RowSub (substRow σ_ty σ_row r₁) (substRow σ_ty σ_row r₂) := by
  induction hsub with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | empty => exact .empty _
  | equiv heq => exact .equiv (heq.substTyRow σ_ty σ_row)
  | lift _ ih => exact .lift ih
  | step_closed hc hni =>
    exact .step_closed (RowClosed.substTyRow σ_ty σ_row hc)
      (RowNotIn.substTyRow_closed σ_ty σ_row hc hni)
  | step_dup hlk => exact .step_dup (hlk.substTyRow σ_ty σ_row)
  | drop_dup hnu hlk => exact .drop_dup hnu (hlk.substTyRow σ_ty σ_row)

theorem TyEquiv.substTyRow {t₁ t₂ : CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (heq : TyEquiv t₁ t₂) :
    TyEquiv (substTy σ_ty σ_row t₁) (substTy σ_ty σ_row t₂) := by
  induction heq generalizing σ_ty σ_row with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih σ_ty σ_row)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ_ty σ_row) (ih₂ σ_ty σ_row)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ σ_ty σ_row) (ih₂ σ_ty σ_row)
  | arrow _ _ hre ih₁ ih₂ =>
    exact .arrow (ih₁ σ_ty σ_row) (ih₂ σ_ty σ_row) (hre.substTyRow σ_ty σ_row)
  | record hre => exact .record (hre.substTyRow σ_ty σ_row)
  | variant hre => exact .variant (hre.substTyRow σ_ty σ_row)
  | array _ ih => exact .array (ih σ_ty σ_row)
  | chanR _ ih => exact .chanR (ih σ_ty σ_row)
  | chanW _ ih => exact .chanW (ih σ_ty σ_row)
  | ref _ ih => exact .ref (ih σ_ty σ_row)
  | task _ ih => exact .task (ih σ_ty σ_row)
  | forallTy _ ih => exact .forallTy (ih _ _)
  | forallRow _ ih => exact .forallRow (ih _ _)

mutual
  theorem wfTy_renameTy {regs : List Nat} (t : CoreTy) (ξ_ty ξ_row : Nat → Nat) :
      WfTy regs (renameTy ξ_ty ξ_row t) = WfTy regs t := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | tvar _ | region _ | stCap _ | scope _ => rfl
    | pair a b => simp [renameTy, WfTy, wfTy_renameTy a, wfTy_renameTy b]
    | arrow d c eff => simp [renameTy, WfTy, wfTy_renameTy d, wfTy_renameTy c, wfRow_renameRow eff]
    | record r | variant r => simp [renameTy, WfTy, wfRow_renameRow r]
    | array s | chanR s | chanW s | ref _ s | task _ s => simp [renameTy, WfTy, wfTy_renameTy s]
    | forallTy b => simp [renameTy, WfTy, wfTy_renameTy b]
    | forallRow b => simp [renameTy, WfTy, wfTy_renameTy b]

  theorem wfRow_renameRow {regs : List Nat} (r : Row CoreTy) (ξ_ty ξ_row : Nat → Nat) :
      WfRow regs (renameRow ξ_ty ξ_row r) = WfRow regs r := by
    cases r with
    | empty | var _ => rfl
    | extend _ p tl => simp [renameRow, WfRow, wfTy_renameTy p, wfRow_renameRow tl]
end

mutual
  theorem wfTy_substTy {regs : List Nat} (t : CoreTy)
      {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, WfTy regs (σ_ty α) = true)
      (hrow : ∀ rv, WfRow regs (σ_row rv) = true)
      (hwf : WfTy regs t = true) :
      WfTy regs (substTy σ_ty σ_row t) = true := by
    cases t with
    | unit | int | int64 | float | bool | str | bytes | nominal _ | region _ | stCap _ | scope _ => exact hwf
    | tvar α => exact hty α
    | pair a b =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [substTy, WfTy, Bool.and_eq_true]
      exact ⟨wfTy_substTy a hty hrow hwf.1, wfTy_substTy b hty hrow hwf.2⟩
    | arrow d c eff =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [substTy, WfTy, Bool.and_eq_true]
      exact ⟨⟨wfTy_substTy d hty hrow hwf.1.1, wfTy_substTy c hty hrow hwf.1.2⟩,
             wfRow_substRow eff hty hrow hwf.2⟩
    | record r | variant r => exact wfRow_substRow r hty hrow hwf
    | array s | chanR s | chanW s => exact wfTy_substTy s hty hrow hwf
    | ref _ s | task _ s =>
      simp only [WfTy, Bool.and_eq_true] at hwf
      simp only [substTy, WfTy, Bool.and_eq_true]
      exact ⟨hwf.1, wfTy_substTy s hty hrow hwf.2⟩
    | forallTy b =>
      simp only [substTy, WfTy]
      apply wfTy_substTy b _ _ hwf
      · intro n; cases n with
        | zero => rfl
        | succ m => simp [liftSubstTy, shiftTy, wfTy_renameTy, hty m]
      · intro rv; simp [shiftTyInRow, wfRow_renameRow, hrow rv]
    | forallRow b =>
      simp only [substTy, WfTy]
      apply wfTy_substTy b _ _ hwf
      · intro α; simp [shiftRowInTy, wfTy_renameTy, hty α]
      · intro n; cases n with
        | zero => rfl
        | succ m => simp [liftSubstRow, shiftRow, wfRow_renameRow, hrow m]

  theorem wfRow_substRow {regs : List Nat} (r : Row CoreTy)
      {σ_ty : Nat → CoreTy} {σ_row : Nat → Row CoreTy}
      (hty : ∀ α, WfTy regs (σ_ty α) = true)
      (hrow : ∀ rv, WfRow regs (σ_row rv) = true)
      (hwf : WfRow regs r = true) :
      WfRow regs (substRow σ_ty σ_row r) = true := by
    cases r with
    | empty => rfl
    | var rv => exact hrow rv
    | extend _ p tl =>
      simp only [WfRow, Bool.and_eq_true] at hwf
      simp only [substRow, WfRow, Bool.and_eq_true]
      exact ⟨wfTy_substTy p hty hrow hwf.1, wfRow_substRow tl hty hrow hwf.2⟩
end

/-! ## 3. Effect Linearity Modes (`EffMode`), `SpawnSafe`, and Fiber Isolation -/

/-- Resumption linearity discipline of a user algebraic effect:
    - `oneShotTail`: strictly 1-shot tail-resumptive (`handleTail`), safe across `spawn` and region frames.
    - `control`: general deep delimited control (`handle`: 0-shot abort, non-tail, or multi-shot),
      barred from crossing `spawn` fiber boundaries or linear region delimiter frames. -/
inductive EffMode where
  | oneShotTail
  | control
  deriving DecidableEq, Repr

/-- Algebraic effect signature entry `(paramTy, retTy, mode)`. -/
structure EffEntry where
  paramTy : CoreTy
  retTy   : CoreTy
  mode    : EffMode
  deriving Repr

abbrev EffSig := String → EffEntry

def renameSig (ξ_ty ξ_row : Nat → Nat) (sig : EffSig) : EffSig :=
  fun e =>
    let ent := sig e
    { paramTy := renameTy ξ_ty ξ_row ent.paramTy
      retTy   := renameTy ξ_ty ξ_row ent.retTy
      mode    := ent.mode }

def substSig (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) (sig : EffSig) : EffSig :=
  fun e =>
    let ent := sig e
    { paramTy := substTy σ_ty σ_row ent.paramTy
      retTy   := substTy σ_ty σ_row ent.retTy
      mode    := ent.mode }

abbrev shiftTySig : EffSig → EffSig := renameSig (· + 1) id
abbrev shiftRowSig : EffSig → EffSig := renameSig id (· + 1)

theorem substSig_shiftTySig (arg : CoreTy) (sig : EffSig) :
    substSig (singleSubstTy arg) Row.var (shiftTySig sig) = sig := by
  funext e
  simp [substSig, shiftTySig, renameSig, substTy0_shiftTy]

theorem substSig_shiftRowSig (arg : Row CoreTy) (sig : EffSig) :
    substSig CoreTy.tvar (singleSubstRow arg) (shiftRowSig sig) = sig := by
  funext e
  simp [substSig, shiftRowSig, renameSig, substRowInTy0_shiftRowInTy]

/-- Closed effect signatures (no free type/row variables) are invariant under type/row substitution. -/
def ClosedSig (sig : EffSig) : Prop :=
  ∀ e σ_ty σ_row,
    substTy σ_ty σ_row (sig e).paramTy = (sig e).paramTy ∧
    substTy σ_ty σ_row (sig e).retTy = (sig e).retTy

theorem ClosedSig.substSig_eq {sig : EffSig} (hc : ClosedSig sig)
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) :
    substSig σ_ty σ_row sig = sig := by
  funext e
  obtain ⟨h1, h2⟩ := hc e σ_ty σ_row
  cases hEnt : sig e with
  | mk p r m =>
    simp only [hEnt] at h1 h2
    simp [substSig, hEnt, h1, h2]

/-- Label allowed across a linear region delimiter (`runSt` / `asyncScope`):
    either a `.oneShotTail` user effect, or a built-in `effSt` / `effScope` region capability. -/
def LinearSafeLabel (sig : EffSig) (l : String) : Prop :=
  (IsUserEff l = true ∧ (sig l).mode = .oneShotTail) ∨ IsUserEff l = false

/-- Closed effect row containing only 1-shot tail-resumptive user effects and region capabilities
    (no open unconstrained `Row.var`, and no `.control` effects). -/
inductive SpawnSafe (sig : EffSig) : Row CoreTy → Prop where
  | empty :
      SpawnSafe sig .empty
  | extend {l : String} {p : CoreTy} {tl : Row CoreTy} :
      LinearSafeLabel sig l →
      p = effPayload l →
      SpawnSafe sig tl →
      SpawnSafe sig (.extend l p tl)

/-- Portable 1-shot tail-handler clause effects: only `.oneShotTail` user effects (no thread-pinned
    `effSt` or inner `effScope`), so `handleTail` wrappers can be safely inherited by spawned fibers. -/
inductive FiberHandlerSafe (sig : EffSig) : Row CoreTy → Prop where
  | empty :
      FiberHandlerSafe sig .empty
  | extend {l : String} {tl : Row CoreTy} :
      IsUserEff l = true →
      (sig l).mode = .oneShotTail →
      FiberHandlerSafe sig tl →
      FiberHandlerSafe sig (.extend l .unit tl)

/-- Effects permitted inside a fiber spawned into nursery `h`: `.oneShotTail` user effects plus
    the fiber's **own** nursery capability `effScope h` (forbidding unsynchronized `effSt` and
    shorter-lived inner nurseries `effScope h'` with `h' ≠ h`). -/
inductive SpawnSafeFor (h : Nat) (sig : EffSig) : Row CoreTy → Prop where
  | empty :
      SpawnSafeFor h sig .empty
  | extendUser {l : String} {tl : Row CoreTy} :
      IsUserEff l = true →
      (sig l).mode = .oneShotTail →
      SpawnSafeFor h sig tl →
      SpawnSafeFor h sig (.extend l .unit tl)
  | extendScope {tl : Row CoreTy} :
      SpawnSafeFor h sig tl →
      SpawnSafeFor h sig (.extend (effScope h) (.region h) tl)

theorem FiberHandlerSafe.toSpawnSafe {sig : EffSig} {r : Row CoreTy}
    (hf : FiberHandlerSafe sig r) : SpawnSafe sig r := by
  induction hf with
  | empty => exact .empty
  | extend hu hm _ ih => exact .extend (.inl ⟨hu, hm⟩) (effPayload_user hu).symm ih

theorem FiberHandlerSafe.toSpawnSafeFor (h : Nat) {sig : EffSig} {r : Row CoreTy}
    (hf : FiberHandlerSafe sig r) : SpawnSafeFor h sig r := by
  induction hf with
  | empty => exact .empty
  | extend hu hm _ ih => exact .extendUser hu hm ih

theorem SpawnSafeFor.toSpawnSafe {h : Nat} {sig : EffSig} {r : Row CoreTy}
    (hs : SpawnSafeFor h sig r) : SpawnSafe sig r := by
  induction hs with
  | empty => exact .empty
  | extendUser hu hm _ ih => exact .extend (.inl ⟨hu, hm⟩) (effPayload_user hu).symm ih
  | extendScope _ ih => exact .extend (.inr (not_isUserEff_effScope h)) (effPayload_effScope h).symm ih

theorem SpawnSafe.rowClosed {sig : EffSig} {r : Row CoreTy} (hs : SpawnSafe sig r) :
    RowClosed r = true := by
  induction hs with
  | empty => rfl
  | extend _ _ _ ih => exact ih

theorem SpawnSafe.wfEffRow {sig : EffSig} {r : Row CoreTy} (hs : SpawnSafe sig r) :
    WfEffRow r := by
  induction hs with
  | empty => trivial
  | extend _ hp _ ih => exact ⟨hp, ih⟩

theorem SpawnSafe.not_control_lookup {sig : EffSig} {r : Row CoreTy} {eff : String} {p : CoreTy}
    (hs : SpawnSafe sig r) (hu : IsUserEff eff = true) (hMode : (sig eff).mode = .control)
    (hlk : LookupRow eff r p) : False := by
  induction hs with
  | empty => cases hlk
  | @extend l _ _ hLbl _ _ ih =>
    cases hlk with
    | here =>
      rcases hLbl with ⟨_, hOne⟩ | hNotU
      · rw [hMode] at hOne; cases hOne
      · rw [hu] at hNotU; cases hNotU
    | there _ htl => exact ih htl

theorem SpawnSafe.rowCount_control {sig : EffSig} {r : Row CoreTy} {eff : String}
    (hs : SpawnSafe sig r) (hu : IsUserEff eff = true) (hMode : (sig eff).mode = .control) :
    rowCount eff r = 0 := by
  cases hc : rowCount eff r with
  | zero => rfl
  | succ n =>
    obtain ⟨p, hlk⟩ := rowCount_pos_lookup (l := eff) (r := r) (by omega)
    exact False.elim (hs.not_control_lookup hu hMode hlk)

private theorem substTy_effPayload (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy) (l : String) :
    substTy σ_ty σ_row (effPayload l) = effPayload l := by
  unfold effPayload
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

private theorem renameTy_effPayload (ξ_ty ξ_row : Nat → Nat) (l : String) :
    renameTy ξ_ty ξ_row (effPayload l) = effPayload l := by
  unfold effPayload
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem SpawnSafe.substTyRow {sig : EffSig} {r : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hs : SpawnSafe sig r) :
    SpawnSafe (substSig σ_ty σ_row sig) (substRow σ_ty σ_row r) := by
  induction hs with
  | empty => exact .empty
  | @extend l p _ hLbl hp _ ih =>
    refine SpawnSafe.extend ?_ (by rw [hp, substTy_effPayload]) ih
    rcases hLbl with ⟨hu, hm⟩ | hnu
    · exact .inl ⟨hu, hm⟩
    · exact .inr hnu

theorem SpawnSafe.renameTyRow {sig : EffSig} {r : Row CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hs : SpawnSafe sig r) :
    SpawnSafe (renameSig ξ_ty ξ_row sig) (renameRow ξ_ty ξ_row r) := by
  induction hs with
  | empty => exact .empty
  | @extend l p _ hLbl hp _ ih =>
    refine SpawnSafe.extend ?_ (by rw [hp, renameTy_effPayload]) ih
    rcases hLbl with ⟨hu, hm⟩ | hnu
    · exact .inl ⟨hu, hm⟩
    · exact .inr hnu

theorem FiberHandlerSafe.substTyRow {sig : EffSig} {r : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hf : FiberHandlerSafe sig r) :
    FiberHandlerSafe (substSig σ_ty σ_row sig) (substRow σ_ty σ_row r) := by
  induction hf with
  | empty => exact .empty
  | extend hu hm _ ih => exact .extend hu hm ih

theorem FiberHandlerSafe.renameTyRow {sig : EffSig} {r : Row CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hf : FiberHandlerSafe sig r) :
    FiberHandlerSafe (renameSig ξ_ty ξ_row sig) (renameRow ξ_ty ξ_row r) := by
  induction hf with
  | empty => exact .empty
  | extend hu hm _ ih => exact .extend hu hm ih

theorem SpawnSafeFor.substTyRow {h : Nat} {sig : EffSig} {r : Row CoreTy}
    (σ_ty : Nat → CoreTy) (σ_row : Nat → Row CoreTy)
    (hs : SpawnSafeFor h sig r) :
    SpawnSafeFor h (substSig σ_ty σ_row sig) (substRow σ_ty σ_row r) := by
  induction hs with
  | empty => exact .empty
  | extendUser hu hm _ ih => exact .extendUser hu hm ih
  | extendScope _ ih => exact .extendScope ih

theorem SpawnSafeFor.renameTyRow {h : Nat} {sig : EffSig} {r : Row CoreTy}
    (ξ_ty ξ_row : Nat → Nat) (hs : SpawnSafeFor h sig r) :
    SpawnSafeFor h (renameSig ξ_ty ξ_row sig) (renameRow ξ_ty ξ_row r) := by
  induction hs with
  | empty => exact .empty
  | extendUser hu hm _ ih => exact .extendUser hu hm ih
  | extendScope _ ih => exact .extendScope ih

/-! ## 4. Core Expressions, Syntactic Values & Capture-Avoiding De Bruijn Substitution -/

/-- Core De Bruijn expressions of Rowa:
    primitives, functions, `let`-bindings, System F + Scoped Row polymorphism (`tyLam`/`tyApp`,
    `rowLam`/`rowApp`), scoped structural records & variants, algebraic `perform` + lexically
    scoped deep `handle` & 1-shot tail-resumptive `handleTail`, Rank-2 `runSt` (`St<h>`, `Ref<h, τ>`)
    and `asyncScope` (`AsyncScope<h>`, `Task<h, τ>`). -/
inductive CoreExpr where
  | unit
  | lit         (n : Int)
  | int64Lit    (s : String)
  | floatLit    (s : String)
  | boolLit     (b : Bool)
  | strLit      (s : String)
  | add         (lhs rhs : CoreExpr)
  | ifElse      (cond thenBr elseBr : CoreExpr)
  | var         (idx : Nat)
  | pair        (fst snd : CoreExpr)
  | fst         (p : CoreExpr)
  | snd         (p : CoreExpr)
  | lam         (body : CoreExpr)
  | app         (fn arg : CoreExpr)
  | letIn       (valExpr body : CoreExpr)
  | tailBind    (valExpr body : CoreExpr)
  | tyLam       (body : CoreExpr)
  | tyApp       (poly : CoreExpr)
  | rowLam      (body : CoreExpr)
  | rowApp      (poly : CoreExpr)
  | recEmpty
  | recExtend   (lbl : String) (val rec : CoreExpr)
  | recSelect   (rec : CoreExpr) (lbl : String)
  | recRestrict (rec : CoreExpr) (lbl : String)
  | inj         (lbl : String) (val : CoreExpr)
  | matchVar    (scr : CoreExpr) (lbl : String) (branch restBranch : CoreExpr)
  | absurdVar   (scr : CoreExpr)
  | perform     (eff : String) (arg : CoreExpr)
  | handle      (eff : String) (body retClause opClause : CoreExpr)
  | handleTail  (eff : String) (body opClause : CoreExpr)
  | mask        (eff : String) (body : CoreExpr)
  | runSt       (fnExpr : CoreExpr)
  | stToken     (h : Nat)
  | refLoc      (h : Nat) (addr : Nat)
  | refNew      (st init : CoreExpr)
  | refGet      (r : CoreExpr)
  | refSet      (r val : CoreExpr)
  | stFrame     (h : Nat) (body : CoreExpr)
  | asyncScope  (fnExpr : CoreExpr)
  | scopeToken  (h : Nat)
  | taskRef     (h : Nat) (tid : Nat)
  | spawn       (sc thunk : CoreExpr)
  | awaitTask   (tk : CoreExpr)
  | scopeFrame  (h : Nat) (body : CoreExpr)
  deriving Repr

/-- Syntactic values (note that active frames `.letIn`, `.stFrame`, `.scopeFrame` are **not** values). -/
inductive IsValue : CoreExpr → Prop where
  | unit                     : IsValue .unit
  | lit        (n : Int)     : IsValue (.lit n)
  | int64Lit   (s : String)  : IsValue (.int64Lit s)
  | floatLit   (s : String)  : IsValue (.floatLit s)
  | boolLit    (b : Bool)    : IsValue (.boolLit b)
  | strLit     (s : String)  : IsValue (.strLit s)
  | pair       {v₁ v₂}       : IsValue v₁ → IsValue v₂ → IsValue (.pair v₁ v₂)
  | lam        (b)           : IsValue (.lam b)
  | tyLam      (b)           : IsValue (.tyLam b)
  | rowLam     (b)           : IsValue (.rowLam b)
  | recEmpty                 : IsValue .recEmpty
  | recExtend  {l v r}       : IsValue v → IsValue r → IsValue (.recExtend l v r)
  | inj        {l v}         : IsValue v → IsValue (.inj l v)
  | stToken    (h : Nat)     : IsValue (.stToken h)
  | refLoc     (h a : Nat)   : IsValue (.refLoc h a)
  | scopeToken (h : Nat)     : IsValue (.scopeToken h)
  | taskRef    (h tid : Nat) : IsValue (.taskRef h tid)

/-- Observable absence of leaked region-`h` capability handles (`stToken h`, `refLoc h _`,
    `scopeToken h`, `taskRef h _`) anywhere in an observable data value. -/
def NoLeakedRegionHandle (h : Nat) : CoreExpr → Bool
  | .stToken h'       => h != h'
  | .refLoc h' _      => h != h'
  | .scopeToken h'    => h != h'
  | .taskRef h' _     => h != h'
  | .pair e₁ e₂       => NoLeakedRegionHandle h e₁ && NoLeakedRegionHandle h e₂
  | .recExtend _ v r  => NoLeakedRegionHandle h v && NoLeakedRegionHandle h r
  | .inj _ v          => NoLeakedRegionHandle h v
  | _                 => true

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

def rename (ρ : Nat → Nat) : CoreExpr → CoreExpr
  | .unit                     => .unit
  | .lit n                    => .lit n
  | .int64Lit s               => .int64Lit s
  | .floatLit s               => .floatLit s
  | .boolLit b                => .boolLit b
  | .strLit s                 => .strLit s
  | .add e₁ e₂                => .add (rename ρ e₁) (rename ρ e₂)
  | .ifElse c tb eb           => .ifElse (rename ρ c) (rename ρ tb) (rename ρ eb)
  | .var i                    => .var (ρ i)
  | .pair e₁ e₂               => .pair (rename ρ e₁) (rename ρ e₂)
  | .fst p                    => .fst (rename ρ p)
  | .snd p                    => .snd (rename ρ p)
  | .lam b                    => .lam (rename (liftRen ρ) b)
  | .app f a                  => .app (rename ρ f) (rename ρ a)
  | .letIn v b                => .letIn (rename ρ v) (rename (liftRen ρ) b)
  | .tailBind v b             => .tailBind (rename ρ v) (rename (liftRen ρ) b)
  | .tyLam b                  => .tyLam (rename ρ b)
  | .tyApp p                  => .tyApp (rename ρ p)
  | .rowLam b                 => .rowLam (rename ρ b)
  | .rowApp p                 => .rowApp (rename ρ p)
  | .recEmpty                 => .recEmpty
  | .recExtend l v r          => .recExtend l (rename ρ v) (rename ρ r)
  | .recSelect r l            => .recSelect (rename ρ r) l
  | .recRestrict r l          => .recRestrict (rename ρ r) l
  | .inj l v                  => .inj l (rename ρ v)
  | .matchVar s l br rest     => .matchVar (rename ρ s) l (rename (liftRen ρ) br) (rename (liftRen ρ) rest)
  | .absurdVar s              => .absurdVar (rename ρ s)
  | .perform eff a            => .perform eff (rename ρ a)
  | .handle eff b retCl opCl  => .handle eff (rename ρ b) (rename ρ retCl) (rename ρ opCl)
  | .handleTail eff b opCl    => .handleTail eff (rename ρ b) (rename (liftRen ρ) opCl)
  | .mask eff b               => .mask eff (rename ρ b)
  | .runSt f                  => .runSt (rename ρ f)
  | .stToken h                => .stToken h
  | .refLoc h a               => .refLoc h a
  | .refNew st init           => .refNew (rename ρ st) (rename ρ init)
  | .refGet r                 => .refGet (rename ρ r)
  | .refSet r v               => .refSet (rename ρ r) (rename ρ v)
  | .stFrame h b              => .stFrame h (rename ρ b)
  | .asyncScope f             => .asyncScope (rename ρ f)
  | .scopeToken h             => .scopeToken h
  | .taskRef h tid            => .taskRef h tid
  | .spawn sc th              => .spawn (rename ρ sc) (rename ρ th)
  | .awaitTask tk             => .awaitTask (rename ρ tk)
  | .scopeFrame h b           => .scopeFrame h (rename ρ b)

def liftSubst (σs : Nat → CoreExpr) : Nat → CoreExpr
  | 0     => .var 0
  | n + 1 => rename (· + 1) (σs n)

def subst (σs : Nat → CoreExpr) : CoreExpr → CoreExpr
  | .unit                     => .unit
  | .lit n                    => .lit n
  | .int64Lit s               => .int64Lit s
  | .floatLit s               => .floatLit s
  | .boolLit b                => .boolLit b
  | .strLit s                 => .strLit s
  | .add e₁ e₂                => .add (subst σs e₁) (subst σs e₂)
  | .ifElse c tb eb           => .ifElse (subst σs c) (subst σs tb) (subst σs eb)
  | .var i                    => σs i
  | .pair e₁ e₂               => .pair (subst σs e₁) (subst σs e₂)
  | .fst p                    => .fst (subst σs p)
  | .snd p                    => .snd (subst σs p)
  | .lam b                    => .lam (subst (liftSubst σs) b)
  | .app f a                  => .app (subst σs f) (subst σs a)
  | .letIn v b                => .letIn (subst σs v) (subst (liftSubst σs) b)
  | .tailBind v b             => .tailBind (subst σs v) (subst (liftSubst σs) b)
  | .tyLam b                  => .tyLam (subst σs b)
  | .tyApp p                  => .tyApp (subst σs p)
  | .rowLam b                 => .rowLam (subst σs b)
  | .rowApp p                 => .rowApp (subst σs p)
  | .recEmpty                 => .recEmpty
  | .recExtend l v r          => .recExtend l (subst σs v) (subst σs r)
  | .recSelect r l            => .recSelect (subst σs r) l
  | .recRestrict r l          => .recRestrict (subst σs r) l
  | .inj l v                  => .inj l (subst σs v)
  | .matchVar s l br rest     => .matchVar (subst σs s) l (subst (liftSubst σs) br) (subst (liftSubst σs) rest)
  | .absurdVar s              => .absurdVar (subst σs s)
  | .perform eff a            => .perform eff (subst σs a)
  | .handle eff b retCl opCl  => .handle eff (subst σs b) (subst σs retCl) (subst σs opCl)
  | .handleTail eff b opCl    => .handleTail eff (subst σs b) (subst (liftSubst σs) opCl)
  | .mask eff b               => .mask eff (subst σs b)
  | .runSt f                  => .runSt (subst σs f)
  | .stToken h                => .stToken h
  | .refLoc h a               => .refLoc h a
  | .refNew st init           => .refNew (subst σs st) (subst σs init)
  | .refGet r                 => .refGet (subst σs r)
  | .refSet r v               => .refSet (subst σs r) (subst σs v)
  | .stFrame h b              => .stFrame h (subst σs b)
  | .asyncScope f             => .asyncScope (subst σs f)
  | .scopeToken h             => .scopeToken h
  | .taskRef h tid            => .taskRef h tid
  | .spawn sc th              => .spawn (subst σs sc) (subst σs th)
  | .awaitTask tk             => .awaitTask (subst σs tk)
  | .scopeFrame h b           => .scopeFrame h (subst σs b)

def singleSubst (v : CoreExpr) : Nat → CoreExpr
  | 0     => v
  | n + 1 => .var n

/-- Substitute `v` for De Bruijn index `0`. -/
def subst0 (v : CoreExpr) (body : CoreExpr) : CoreExpr :=
  subst (singleSubst v) body

theorem isValue_rename {v : CoreExpr} (ρ : Nat → Nat) (hv : IsValue v) : IsValue (rename ρ v) := by
  induction hv generalizing ρ with
  | unit => exact .unit
  | lit n => exact .lit n
  | int64Lit s => exact .int64Lit s
  | floatLit s => exact .floatLit s
  | boolLit b => exact .boolLit b
  | strLit s => exact .strLit s
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ρ) (ih₂ ρ)
  | lam _ => exact .lam _
  | tyLam _ => exact .tyLam _
  | rowLam _ => exact .rowLam _
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ ρ) (ih₂ ρ)
  | inj _ ih => exact .inj (ih ρ)
  | stToken h => exact .stToken h
  | refLoc h a => exact .refLoc h a
  | scopeToken h => exact .scopeToken h
  | taskRef h tid => exact .taskRef h tid

theorem isValue_subst {v : CoreExpr} (σs : Nat → CoreExpr) (hv : IsValue v)
    (hvar : ∀ i, IsValue (σs i)) : IsValue (subst σs v) := by
  induction hv generalizing σs with
  | unit => exact .unit
  | lit n => exact .lit n
  | int64Lit s => exact .int64Lit s
  | floatLit s => exact .floatLit s
  | boolLit b => exact .boolLit b
  | strLit s => exact .strLit s
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ σs hvar) (ih₂ σs hvar)
  | lam _ => exact .lam _
  | tyLam _ => exact .tyLam _
  | rowLam _ => exact .rowLam _
  | recEmpty => exact .recEmpty
  | recExtend _ _ ih₁ ih₂ => exact .recExtend (ih₁ σs hvar) (ih₂ σs hvar)
  | inj _ ih => exact .inj (ih σs hvar)
  | stToken h => exact .stToken h
  | refLoc h a => exact .refLoc h a
  | scopeToken h => exact .scopeToken h
  | taskRef h tid => exact .taskRef h tid

theorem subst_id (e : CoreExpr) {σs : Nat → CoreExpr} (hσ : ∀ i, σs i = .var i) :
    subst σs e = e := by
  induction e generalizing σs with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | var i => exact hσ i
  | add a b | pair a b | app a b | recExtend _ a b | refNew a b | refSet a b | spawn a b =>
    rename_i iha ihb
    simp [subst, iha hσ, ihb hσ]
  | fst p | snd p | tyLam p | tyApp p | rowLam p | rowApp p | recSelect p _ | recRestrict p _
  | inj _ p | absurdVar p | perform _ p | mask _ p | runSt p | refGet p | stFrame _ p
  | asyncScope p | awaitTask p | scopeFrame _ p =>
    rename_i ih
    simp [subst, ih hσ]
  | lam b ih =>
    simp only [subst, CoreExpr.lam.injEq]
    apply ih
    intro n; cases n with
    | zero => rfl
    | succ m => simp [liftSubst, hσ m, rename]
  | letIn v b ihv ihb =>
    simp only [subst, ihv hσ, CoreExpr.letIn.injEq, true_and]
    apply ihb
    intro n; cases n with
    | zero => rfl
    | succ m => simp [liftSubst, hσ m, rename]
  | tailBind v b ihv ihb =>
    simp only [subst, ihv hσ, CoreExpr.tailBind.injEq, true_and]
    apply ihb
    intro n; cases n with
    | zero => rfl
    | succ m => simp [liftSubst, hσ m, rename]
  | matchVar s l br rest ihs ihbr ihrest =>
    have hLift : ∀ n, liftSubst σs n = .var n := by
      intro n; cases n with
      | zero => rfl
      | succ m => simp [liftSubst, hσ m, rename]
    simp [subst, ihs hσ, ihbr hLift, ihrest hLift]
  | handle _ b retCl opCl ihb ihr iho | ifElse b retCl opCl ihb ihr iho =>
    simp [subst, ihb hσ, ihr hσ, iho hσ]
  | handleTail _ b opCl ihb iho =>
    have hLift : ∀ n, liftSubst σs n = .var n := by
      intro n; cases n with
      | zero => rfl
      | succ m => simp [liftSubst, hσ m, rename]
    simp [subst, ihb hσ, iho hLift]

theorem subst_rename (e : CoreExpr) (ρ : Nat → Nat) (σs : Nat → CoreExpr) :
    subst σs (rename ρ e) = subst (σs ∘ ρ) e := by
  induction e generalizing ρ σs with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add a b | pair a b | app a b | recExtend _ a b | refNew a b | refSet a b | spawn a b =>
    rename_i iha ihb
    simp [rename, subst, iha, ihb]
  | fst p | snd p | tyLam p | tyApp p | rowLam p | rowApp p | recSelect p _ | recRestrict p _
  | inj _ p | absurdVar p | perform _ p | mask _ p | runSt p | refGet p | stFrame _ p
  | asyncScope p | awaitTask p | scopeFrame _ p =>
    rename_i ih
    simp [rename, subst, ih]
  | lam b ih =>
    have hLift : (liftSubst σs ∘ liftRen ρ) = liftSubst (σs ∘ ρ) := by
      funext n; cases n <;> rfl
    simp [rename, subst, ih, hLift]
  | letIn v b ihv ihb | tailBind v b ihv ihb =>
    have hLift : (liftSubst σs ∘ liftRen ρ) = liftSubst (σs ∘ ρ) := by
      funext n; cases n <;> rfl
    simp [rename, subst, ihv, ihb, hLift]
  | matchVar s _ br rest ihs ihbr ihrest =>
    have hLift : (liftSubst σs ∘ liftRen ρ) = liftSubst (σs ∘ ρ) := by
      funext n; cases n <;> rfl
    simp [rename, subst, ihs, ihbr, ihrest, hLift]
  | handle _ b retCl opCl ihb ihr iho | ifElse b retCl opCl ihb ihr iho =>
    simp [rename, subst, ihb, ihr, iho]
  | handleTail _ b opCl ihb iho =>
    have hLift : (liftSubst σs ∘ liftRen ρ) = liftSubst (σs ∘ ρ) := by
      funext n; cases n <;> rfl
    simp [rename, subst, ihb, iho, hLift]

theorem subst0_shift (w e : CoreExpr) :
    subst0 w (rename (· + 1) e) = e := by
  unfold subst0
  rw [subst_rename]
  exact subst_id e (fun _ => rfl)

theorem subst_liftSubst_shift (w e : CoreExpr) :
    subst (liftSubst (singleSubst w)) (rename (liftRen (· + 1)) e) = e := by
  rw [subst_rename]
  apply subst_id e
  intro n; cases n with
  | zero => rfl
  | succ m => rfl


end Rowa.Soundness
