import Config

namespace Rowa.Soundness

/-! ### 8d. First-Order Data Non-Escape, Closure Arrow-Effect Non-Escape & Smuggling Rejection -/

/-- Any well-typed closed value `v` of a `h`-region-free type `τ` (`RegionFreeTy h τ = true`)
    contains **zero** leaked `St<h>` or `AsyncScope<h>` handles (`stToken h`, `refLoc h _`,
    `scopeToken h`, `taskRef h _`) anywhere in observable data structures! -/
theorem value_no_leaked_region {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h : Nat} {v : CoreExpr} {τ : CoreTy}
    (hv : IsValue v)
    (ht : HasType sig S [] ε v τ)
    (hrf : RegionFreeTy h τ = true) :
    NoLeakedRegionHandle h v = true := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | unit | lit | int64Lit | floatLit | boolLit | strLit | lam _ | tyLam _ | rowLam _ | recEmpty =>
    rfl
  | pair _ _ ih₁ ih₂ =>
    cases hv with
    | pair hv₁ hv₂ =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hrf
      simp [NoLeakedRegionHandle, ih₁ hv₁ hrf.1 hΓ, ih₂ hv₂ hrf.2 hΓ]
  | recExtend _ _ ih₁ ih₂ =>
    cases hv with
    | recExtend hv₁ hv₂ =>
      simp only [RegionFreeTy, RegionFreeRow, Bool.and_eq_true] at hrf
      simp [NoLeakedRegionHandle, ih₁ hv₁ hrf.1 hΓ, ih₂ hv₂ hrf.2 hΓ]
  | inj _ ih =>
    cases hv with
    | inj hv₁ =>
      simp only [RegionFreeTy, RegionFreeRow, Bool.and_eq_true] at hrf
      exact ih hv₁ hrf.1 hΓ
  | stToken _ | scopeToken _ =>
    exact hrf
  | refLoc _ _ | taskRef _ _ =>
    simp only [RegionFreeTy, Bool.and_eq_true] at hrf
    exact hrf.1
  | subEff _ _ ih =>
    exact ih hv hrf hΓ
  | conv heq _ ih =>
    rw [← heq.regionFreeTy] at hrf
    exact ih hv hrf hΓ
  | _ => cases hv

/-- If `RegionFreeRow h r = true`, no region-`h` capability effect (`effSt h` or `effScope h`,
    whose payload is `.region h`) can ever reside in `r`. -/
theorem regionFreeRow_forbids_region_eff {h : Nat} {l : String} {r : Row CoreTy}
    (hrf : RegionFreeRow h r = true)
    (hlk : LookupRow l r (.region h)) :
    False := by
  induction r with
  | empty | var _ => cases hlk
  | extend l' payload tl ih =>
    simp only [RegionFreeRow, Bool.and_eq_true] at hrf
    rcases LookupRow.extend_inv hlk with ⟨_, hPay⟩ | ⟨_, hTl⟩
    · subst hPay
      simp [RegionFreeTy] at hrf
    · exact ih hrf.2 hTl

/-- **Arrow-Effect Region Non-Escape**: Any arrow type `dom -> cod / fnEff` passing `RegionFreeTy h`
    guarantees `RegionFreeRow h fnEff = true` and forbids both `St<h>` (`effSt h`) and
    `AsyncScope<h>` (`effScope h`) from appearing in the closure's latent effect row `fnEff`! -/
theorem returned_closure_region_free_eff {h : Nat} {dom cod : CoreTy} {fnEff : Row CoreTy}
    (hrf : RegionFreeTy h (.arrow dom cod fnEff) = true) :
    RegionFreeTy h dom = true ∧
    RegionFreeTy h cod = true ∧
    RegionFreeRow h fnEff = true ∧
    ¬ LookupRow (effSt h) fnEff (.region h) ∧
    ¬ LookupRow (effScope h) fnEff (.region h) := by
  simp only [RegionFreeTy, Bool.and_eq_true] at hrf
  exact ⟨hrf.1.1, hrf.1.2, hrf.2,
    regionFreeRow_forbids_region_eff hrf.2,
    regionFreeRow_forbids_region_eff hrf.2⟩

/-- **`runSt` Region Isolation & Non-Escape (`runSt_region_non_escape`)**:
    For every well-typed `runSt fnExpr : τ` in store `S` and every fresh region `h ∉ S.regs`:
    1. `RegionFreeTy h τ = true` holds on the return type `τ`,
    2. any value `v` produced at type `τ` satisfies `NoLeakedRegionHandle h v = true`, and
    3. if `τ = .arrow dom cod fnEff` (returning a closure!), `RegionFreeRow h fnEff = true`
       and `effSt h` is strictly absent from `fnEff`! -/
theorem runSt_region_non_escape {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {fnExpr : CoreExpr} {τ : CoreTy} {h : Nat}
    (hFresh : h ∉ S.regs)
    (ht : HasType sig S Γ ε (.runSt fnExpr) τ) :
    RegionFreeTy h τ = true ∧
    (∀ {S' ε' v}, IsValue v → HasType sig S' [] ε' v τ → NoLeakedRegionHandle h v = true) ∧
    (∀ {dom cod fnEff}, τ = .arrow dom cod fnEff →
      RegionFreeRow h fnEff = true ∧ ¬ LookupRow (effSt h) fnEff (.region h)) := by
  obtain ⟨_, τ₀, _, hwτ, _, _, heq, _⟩ := runSt_inversion ht
  have hrf₀ : RegionFreeTy h τ₀ = true := wfTy_regionFree τ₀ hFresh hwτ
  have hrf : RegionFreeTy h τ = true := by rwa [← heq.regionFreeTy]
  refine ⟨hrf, fun hv htv => value_no_leaked_region hv htv hrf, fun hEqArr => ?_⟩
  subst hEqArr
  obtain ⟨_, _, hRowRf, hNoSt, _⟩ := returned_closure_region_free_eff hrf
  exact ⟨hRowRf, hNoSt⟩

/-- **`asyncScope` Nursery Isolation & Non-Escape (`asyncScope_region_non_escape`)**:
    For every well-typed `asyncScope fnExpr : τ` in store `S` and every fresh nursery `h ∉ S.regs`:
    1. `RegionFreeTy h τ = true` holds on the return type `τ`,
    2. any value `v` produced at type `τ` satisfies `NoLeakedRegionHandle h v = true`, and
    3. if `τ = .arrow dom cod fnEff` (returning a closure!), `RegionFreeRow h fnEff = true`
       and `effScope h` is strictly absent from `fnEff`! -/
theorem asyncScope_region_non_escape {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {fnExpr : CoreExpr} {τ : CoreTy} {h : Nat}
    (hFresh : h ∉ S.regs)
    (ht : HasType sig S Γ ε (.asyncScope fnExpr) τ) :
    RegionFreeTy h τ = true ∧
    (∀ {S' ε' v}, IsValue v → HasType sig S' [] ε' v τ → NoLeakedRegionHandle h v = true) ∧
    (∀ {dom cod fnEff}, τ = .arrow dom cod fnEff →
      RegionFreeRow h fnEff = true ∧ ¬ LookupRow (effScope h) fnEff (.region h)) := by
  obtain ⟨_, τ₀, _, hwτ, _, _, heq, _⟩ := asyncScope_inversion ht
  have hrf₀ : RegionFreeTy h τ₀ = true := wfTy_regionFree τ₀ hFresh hwτ
  have hrf : RegionFreeTy h τ = true := by rwa [← heq.regionFreeTy]
  refine ⟨hrf, fun hv htv => value_no_leaked_region hv htv hrf, fun hEqArr => ?_⟩
  subst hEqArr
  obtain ⟨_, _, hRowRf, _, hNoSc⟩ := returned_closure_region_free_eff hrf
  exact ⟨hRowRf, hNoSc⟩

private theorem lam_typing_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {body : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.lam body) τ) :
    ∃ dom cod fnEff,
      TyEquiv (.arrow dom cod fnEff) τ ∧
      HasType sig S (dom :: Γ) fnEff body cod := by
  generalize he : CoreExpr.lam body = e at ht
  induction ht with
  | lam hbody =>
    injection he with eb; subst eb
    exact ⟨_, _, _, .refl _, hbody⟩
  | subEff _ _ ih => exact ih he
  | conv heq _ ih =>
    obtain ⟨dom, cod, fnEff, heq₀, hbody⟩ := ih he
    exact ⟨dom, cod, fnEff, .trans heq₀ heq, hbody⟩
  | _ => cases he

private theorem var_typing_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {i : Nat} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.var i) τ) :
    ∃ t₀, lookupCtx Γ i = some t₀ ∧ TyEquiv t₀ τ := by
  generalize he : CoreExpr.var i = e at ht
  induction ht with
  | var hlk =>
    injection he with ei; subst ei
    exact ⟨_, hlk, .refl _⟩
  | subEff _ _ ih => exact ih he
  | conv heq _ ih =>
    obtain ⟨t₀, hlk, heq₀⟩ := ih he
    exact ⟨t₀, hlk, .trans heq₀ heq⟩
  | _ => cases he

private theorem awaitTask_any_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {tk : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.awaitTask tk) τ) :
    ∃ h valTy, LookupRow (effScope h) ε (.region h) ∧ HasType sig S Γ ε tk (.task h valTy) := by
  generalize he : CoreExpr.awaitTask tk = e at ht
  induction ht with
  | awaitTask hlk htk =>
    injection he with etk; subst etk
    exact ⟨_, _, hlk, htk⟩
  | subEff hsub _ ih =>
    obtain ⟨h, vt, hlk, htk⟩ := ih he
    exact ⟨h, vt, hsub.lookup hlk, .subEff hsub htk⟩
  | conv _ _ ih => exact ih he
  | _ => cases he

private theorem spawn_sc_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {sc th : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.spawn sc th) τ) :
    ∃ h valTy, LookupRow (effScope h) ε (.region h) ∧
      HasType sig S Γ ε sc (.scope h) ∧ TyEquiv (.task h valTy) τ := by
  generalize he : CoreExpr.spawn sc th = e at ht
  induction ht with
  | spawn hlk _ _ hsc _ =>
    injection he with e1 _; subst e1
    exact ⟨_, _, hlk, hsc, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨h, vt, hlk, hsc, heq⟩ := ih he
    exact ⟨h, vt, hsub.lookup hlk, .subEff hsub hsc, heq⟩
  | conv heq _ ih =>
    obtain ⟨h, vt, hlk, hsc, heq₀⟩ := ih he
    exact ⟨h, vt, hlk, hsc, .trans heq₀ heq⟩
  | _ => cases he

/-- **Negative Closure-Smuggling Rejection for `AsyncScope<h>` (`smuggled_scope_closure_ill_typed`)**:
    Attempting to smuggle a scope handle `sc : Scope<h>` inside a closure
    `asyncScope (λ sc. λ _. awaitTask (spawn sc (λ _. 42)))` is **ill-typed at EVERY type `τ`**! -/
theorem smuggled_scope_closure_ill_typed {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {τ : CoreTy} :
    ¬ HasType sig S [] ε
        (.asyncScope (.lam (.lam (.awaitTask (.spawn (.var 1) (.lam (.lit 42))))))) τ := by
  intro ht
  obtain ⟨_, τ₀, _, hwτ, _, _, _, hKripke⟩ := asyncScope_inversion ht
  let h : Nat := S.regs.foldr Nat.max 0 + 1
  have hFresh : h ∉ S.regs := by
    intro hMem
    have hLe : ∀ (rs : List Nat) (z : Nat), z ∈ rs → z ≤ rs.foldr Nat.max 0 := by
      intro rs z hz
      induction rs with
      | nil => cases hz
      | cons a tl ihr =>
        rcases List.mem_cons.mp hz with hza | htl
        · subst hza; exact Nat.le_max_left z _
        · exact Nat.le_trans (ihr htl) (Nat.le_max_right a _)
    have := hLe S.regs h hMem; omega
  have hrf₀ : RegionFreeTy h τ₀ = true := wfTy_regionFree τ₀ hFresh hwτ
  have hOuter := hKripke S h (StoreExt.refl S) hFresh
  obtain ⟨d₀, c₀, _, hArrEq₀, hInnerLam⟩ := lam_typing_inversion hOuter
  obtain ⟨d₀', c₀', _, hArrInv, hd₀Eq, hc₀Eq, _⟩ := TyEquiv.arrow_inv hArrEq₀.symm
  injection hArrInv with ed ec _; subst ed; subst ec
  have hd₀IsScope : d₀ = .scope h := TyEquiv.scope_inv hd₀Eq.symm
  subst hd₀IsScope
  obtain ⟨d₁, c₁, fnEff, hInnerArrEq, hBody⟩ := lam_typing_inversion hInnerLam
  have hArrToτ₀ : TyEquiv (.arrow d₁ c₁ fnEff) τ₀ := .trans hInnerArrEq hc₀Eq.symm
  have hrfArr : RegionFreeTy h (.arrow d₁ c₁ fnEff) = true := by rwa [hArrToτ₀.regionFreeTy]
  obtain ⟨_, _, _, _, hNoScopeEff⟩ := returned_closure_region_free_eff hrfArr
  obtain ⟨h', _, hlkFnEff, hSpawn⟩ := awaitTask_any_inversion hBody
  obtain ⟨h'', _, _, hScVar, hTaskEq⟩ := spawn_sc_inversion hSpawn
  obtain ⟨tVar, hLkCtx, hVarEq⟩ := var_typing_inversion hScVar
  simp only [lookupCtx, Option.some.injEq] at hLkCtx
  subst hLkCtx
  have hh'' : h = h'' := by
    have hEq := TyEquiv.scope_inv hVarEq
    injection hEq
  subst hh''
  obtain ⟨_, hTaskStrEq, _⟩ := TyEquiv.task_inv hTaskEq
  injection hTaskStrEq with hh' _
  subst hh'
  exact hNoScopeEff hlkFnEff

private theorem letIn_typing_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {v b : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.letIn v b) τ) :
    ∃ ε₀ τ₁ τ₂, RowSub ε₀ ε ∧ TyEquiv τ₂ τ ∧
      HasType sig S Γ ε₀ v τ₁ ∧ HasType sig S (τ₁ :: Γ) ε₀ b τ₂ := by
  generalize he : CoreExpr.letIn v b = e at ht
  induction ht with
  | letIn hv hb =>
    injection he with ev eb; subst ev; subst eb
    exact ⟨_, _, _, .refl _, .refl _, hv, hb⟩
  | subEff hsub _ ih =>
    obtain ⟨ε₀, τ₁, τ₂, hsub₀, heq₀, hv, hb⟩ := ih he
    exact ⟨ε₀, τ₁, τ₂, .trans hsub₀ hsub, heq₀, hv, hb⟩
  | conv heq _ ih =>
    obtain ⟨ε₀, τ₁, τ₂, hsub₀, heq₀, hv, hb⟩ := ih he
    exact ⟨ε₀, τ₁, τ₂, hsub₀, .trans heq₀ heq, hv, hb⟩
  | _ => cases he

private theorem refNew_any_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {st init : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.refNew st init) τ) :
    ∃ h valTy, HasType sig S Γ ε st (.stCap h) ∧ TyEquiv (.ref h valTy) τ := by
  generalize he : CoreExpr.refNew st init = e at ht
  induction ht with
  | refNew _ hst _ =>
    injection he with est _; subst est
    exact ⟨_, _, hst, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨h, vt, hst, heq⟩ := ih he
    exact ⟨h, vt, .subEff hsub hst, heq⟩
  | conv heq _ ih =>
    obtain ⟨h, vt, hst, heq₀⟩ := ih he
    exact ⟨h, vt, hst, .trans heq₀ heq⟩
  | _ => cases he

private theorem refGet_any_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {r : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.refGet r) τ) :
    ∃ h valTy, LookupRow (effSt h) ε (.region h) ∧ HasType sig S Γ ε r (.ref h valTy) := by
  generalize he : CoreExpr.refGet r = e at ht
  induction ht with
  | refGet hlk hr =>
    injection he with er; subst er
    exact ⟨_, _, hlk, hr⟩
  | subEff hsub _ ih =>
    obtain ⟨h, vt, hlk, hr⟩ := ih he
    exact ⟨h, vt, hsub.lookup hlk, .subEff hsub hr⟩
  | conv _ _ ih => exact ih he
  | _ => cases he

/-- **Negative Closure-Smuggling Rejection for `St<h>` (`smuggled_st_closure_ill_typed`)**:
    Attempting to smuggle a mutable reference `r : Ref<h, Int>` inside a returned closure
    `runSt (λ st. let r = refNew st 0 in λ _. refGet r)` is **ill-typed at EVERY type `τ`**! -/
theorem smuggled_st_closure_ill_typed {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {τ : CoreTy} :
    ¬ HasType sig S [] ε
        (.runSt (.lam (.letIn (.refNew (.var 0) (.lit 0)) (.lam (.refGet (.var 1)))))) τ := by
  intro ht
  obtain ⟨_, τ₀, _, hwτ, _, _, _, hKripke⟩ := runSt_inversion ht
  let h : Nat := S.regs.foldr Nat.max 0 + 1
  have hFresh : h ∉ S.regs := by
    intro hMem
    have hLe : ∀ (rs : List Nat) (z : Nat), z ∈ rs → z ≤ rs.foldr Nat.max 0 := by
      intro rs z hz
      induction rs with
      | nil => cases hz
      | cons a tl ihr =>
        rcases List.mem_cons.mp hz with hza | htl
        · subst hza; exact Nat.le_max_left z _
        · exact Nat.le_trans (ihr htl) (Nat.le_max_right a _)
    have := hLe S.regs h hMem; omega
  have hrf₀ : RegionFreeTy h τ₀ = true := wfTy_regionFree τ₀ hFresh hwτ
  have hOuter := hKripke S h (StoreExt.refl S) hFresh
  obtain ⟨d₀, c₀, _, hArrEq₀, hLet⟩ := lam_typing_inversion hOuter
  obtain ⟨_, _, _, hArrInv, hd₀Eq, hc₀Eq, _⟩ := TyEquiv.arrow_inv hArrEq₀.symm
  injection hArrInv with ed ec _; subst ed; subst ec
  have hd₀IsSt : d₀ = .stCap h := TyEquiv.stCap_inv hd₀Eq.symm
  subst hd₀IsSt
  obtain ⟨_, τ₁, τ₂, _, hτ₂Eq, hRefNew, hInnerLam⟩ := letIn_typing_inversion hLet
  obtain ⟨h₁, vt₁, hStVar, hRefEq⟩ := refNew_any_inversion hRefNew
  obtain ⟨tSt, hLkSt, hStVarEq⟩ := var_typing_inversion hStVar
  simp only [lookupCtx, Option.some.injEq] at hLkSt; subst hLkSt
  have hh₁ : h = h₁ := by
    have hEq := TyEquiv.stCap_inv hStVarEq
    injection hEq
  subst hh₁
  obtain ⟨d₁, c₁, fnEff, hInnerArrEq, hGet⟩ := lam_typing_inversion hInnerLam
  have hArrToτ₀ : TyEquiv (.arrow d₁ c₁ fnEff) τ₀ :=
    .trans hInnerArrEq (.trans hτ₂Eq hc₀Eq.symm)
  have hrfArr : RegionFreeTy h (.arrow d₁ c₁ fnEff) = true := by rwa [hArrToτ₀.regionFreeTy]
  obtain ⟨_, _, _, hNoStEff, _⟩ := returned_closure_region_free_eff hrfArr
  obtain ⟨h₂, _, hlkFnEff, hRefVar⟩ := refGet_any_inversion hGet
  obtain ⟨tRef, hLkRef, hRefVarEq⟩ := var_typing_inversion hRefVar
  simp only [lookupCtx, Option.some.injEq] at hLkRef; subst hLkRef
  obtain ⟨_, hRefStrEq, _⟩ := TyEquiv.ref_inv (.trans hRefEq hRefVarEq)
  injection hRefStrEq with hh₂ _
  subst hh₂
  exact hNoStEff hlkFnEff

/-! ## 9. Kernel-Checked Concrete Operational & Typing Examples

1. **Nested Lexical Handler Outer-Scope Evaluation (`nested_handler_outer_scope_example`)**:
   Verifies that evaluating an effect handler clause **outside** the captured delimited context
   routes effects performed by `"A"`'s clause to the **outer** `"B"` handler (`2`), never
   suffering dynamic capture by an inner `"B"` handler (`1`) inside the captured continuation.
2. **Scoped Row Polymorphism (`scoped_record_shadowing_example`, `poly_record_select_example`,
   `scoped_variant_discharge_example`)**:
   Verifies Leijen scoped duplicate-label record shadowing/restriction, row-polymorphic open
   record projection (`∀ ρ. { x : Int | ρ } -> Int`), and exhaustive variant head-label discharge.
3. **Scoped State × Multi-Shot Continuation Interaction (`scoped_state_multishot_example`)**:
   Verifies on a single shared client computation `let _ = Amb() in Inc()` that handling state
   *inside* a multi-shot `Amb` handler yields independent per-branch state `(1, 1)`, whereas
   handling state *outside* the multi-shot `Amb` handler accumulates state across branches `(1, 2)`. -/

theorem EvalCtx.plug_steps (ctx : EvalCtx) {e₁ e₂ : CoreExpr} (hs : Steps e₁ e₂) :
    Steps (ctx.plug e₁) (ctx.plug e₂) := by
  induction hs with
  | refl => exact .refl _
  | head h _ ih => exact .head (ctx.plug_step h) ih

/-! ### 9.1 Nested Handler Lexical-Scope Theorem (`nested_handler_outer_scope_example`) -/

/-- Effect signature with two control effects `"A" : Unit -> Int` and `"B" : Unit -> Int`. -/
def sigAB : EffSig
  | "A" => { paramTy := .unit, retTy := .int, mode := .control }
  | "B" => { paramTy := .unit, retTy := .int, mode := .control }
  | _   => { paramTy := .unit, retTy := .unit, mode := .oneShotTail }

/-- Exact 3-handler nested `A`/`B` test program:
    ```
    handle "B" {
      handle "A" {
        handle "B" { perform "A" () } with { return x => x | B(_) k => k 1 }
      } with { return x => x | A(_) k => k (perform "B" ()) }
    } with { return x => x | B(_) k => k 2 }
    ``` -/
def nestedABExpr : CoreExpr :=
  .handle "B"
    (.handle "A"
      (.handle "B"
        (.perform "A" .unit)
        (.lam (.var 0))
        (.lam (.lam (.app (.var 0) (.lit 1)))))
      (.lam (.var 0))
      (.lam (.lam (.app (.var 0) (.perform "B" .unit)))))
    (.lam (.var 0))
    (.lam (.lam (.app (.var 0) (.lit 2))))

/-- `nestedABExpr` is a closed, pure (`/ {}`) well-typed `Int` program under `sigAB`. -/
theorem nested_handler_outer_scope_well_typed :
    HasType sigAB emptyStore [] .empty nestedABExpr .int := by
  refine .handle (τ_body := .int) rfl rfl ?_
    (.lam (.var rfl))
    (.lam (.lam (.app (.refl _) (.var rfl) .lit)))
  refine .handle (τ_body := .int) rfl rfl ?_
    (.lam (.var rfl))
    (.lam (.lam (.app (.refl _) (.var rfl) (.perform rfl .here .unit))))
  refine .handle (τ_body := .int) rfl rfl
    (.perform rfl (.there (by decide) .here) .unit)
    (.lam (.var rfl))
    (.lam (.lam (.app (.refl _) (.var rfl) .lit)))

/-- **Nested Handler Lexical-Scope Theorem (`nested_handler_outer_scope_example`)**:
    `"A"`'s handler clause `k (perform "B" ())` executes **outside** the captured inner `"B"`
    handler (`B(_) k => k 1`), so `perform "B" ()` reaches the **outer** `"B"` handler
    (`B(_) k => k 2`) and the whole 3-handler program reduces in `Steps` to `.lit 2`! -/
theorem nested_handler_outer_scope_example :
    Steps nestedABExpr (.lit 2) := by
  unfold nestedABExpr
  -- 1. `"A"` handler captures inner `"B"` handler frame and steps to `(opA ()) kA` outside inner `"B"`
  refine .head (.handleStep
    (.handlePerform (ctx := .handleCtx "B" .hole (.lam (.var 0)) (.lam (.lam (.app (.var 0) (.lit 1)))))
      .unit (by decide))) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  -- 2. Beta-reduce `opA ()` and then `(opA ()) kA` -> `kA (perform "B" ())`
  refine .head (.handleStep (.appL (.beta .unit))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleStep (.beta (.lam _))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 3. Now `perform "B" ()` is in argument position of `kA`, directly inside the OUTER `"B"` handler!
  refine .head
    (.handlePerform
      (ctx := .appR
        (.lam (.handle "A"
          (.handle "B" (.var 0) (.lam (.var 0)) (.lam (.lam (.app (.var 0) (.lit 1)))))
          (.lam (.var 0))
          (.lam (.lam (.app (.var 0) (.perform "B" .unit))))))
        (.lam _) .hole)
      .unit (by decide)) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  -- 4. Outer `"B"` clause `B(_) k => k 2` passes `2` into `kB_outer`
  refine .head (.appL (.beta .unit)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lam _)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 5. `kA 2` resumes the inner `"B"` handler and `"A"` handler with `.lit 2`
  refine .head (.handleStep (.beta (.lit 2))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleStep (.handleStep (.handleRet (.lit 2)))) ?_
  refine .head (.handleStep (.handleStep (.beta (.lit 2)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleStep (.handleRet (.lit 2))) ?_
  refine .head (.handleStep (.beta (.lit 2))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleRet (.lit 2)) ?_
  refine .head (.beta (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  exact .refl (.lit 2)

/-! ### 9.1b Scoped Row Masking Theorem (`mask_skips_inner_handler_example`) -/

/-- Two nested `"B"` handlers around a masked `perform`:
    ```
    handle "B" {
      handle "B" { mask<"B"> { perform "B" () } } with { return x => x | B(_) k => k 1 }
    } with { return x => x | B(_) k => k 2 }
    ``` -/
def maskedBExpr : CoreExpr :=
  .handle "B"
    (.handle "B"
      (.mask "B" (.perform "B" .unit))
      (.lam (.var 0))
      (.lam (.lam (.app (.var 0) (.lit 1)))))
    (.lam (.var 0))
    (.lam (.lam (.app (.var 0) (.lit 2))))

theorem mask_skips_inner_handler_well_typed :
    HasType sigAB emptyStore [] .empty maskedBExpr .int := by
  refine .handle (τ_body := .int) rfl rfl ?_
    (.lam (.var rfl))
    (.lam (.lam (.app (.refl _) (.var rfl) .lit)))
  refine .handle (τ_body := .int) rfl rfl ?_
    (.lam (.var rfl))
    (.lam (.lam (.app (.refl _) (.var rfl) .lit)))
  exact .mask rfl rfl (.perform rfl .here .unit)

/-- **Scoped Row Masking Theorem (`mask_skips_inner_handler_example`)**:
    `mask<"B">` makes `perform "B" ()` skip the innermost `"B"` handler (`B(_) k => k 1`), so the
    **outer** handler (`B(_) k => k 2`) answers and the program reduces in `Steps` to `.lit 2`. -/
theorem mask_skips_inner_handler_example :
    Steps maskedBExpr (.lit 2) := by
  unfold maskedBExpr
  refine .head
    (.handlePerform
      (ctx := .handleCtx "B" (.maskCtx "B" .hole) (.lam (.var 0)) (.lam (.lam (.app (.var 0) (.lit 1)))))
      .unit (by decide)) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  refine .head (.appL (.beta .unit)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lam _)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleStep (.handleStep (.maskRet (.lit 2)))) ?_
  refine .head (.handleStep (.handleRet (.lit 2))) ?_
  refine .head (.handleStep (.beta (.lit 2))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.handleRet (.lit 2)) ?_
  refine .head (.beta (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  exact .refl (.lit 2)

/-- A `mask` cannot skip the last handler: with a single `"B"` handler the masked `perform` would
    escape a pure program, so the term has no type under `/ {}` (user labels form a multiset). -/
theorem mask_past_last_handler_ill_typed {S : StoreCtx} {retCl opCl : CoreExpr} {τ : CoreTy} :
    ¬ HasType sigAB S [] .empty
        (.handle "B" (.mask "B" (.perform "B" .unit)) retCl opCl) τ := by
  intro ht
  exact pure_no_unhandled_perform (n := 0)
    (ctx := .handleCtx "B" (.maskCtx "B" .hole) retCl opCl) (eff := "B") (v := .unit)
    (by simp [EvalCtx.free, handlerDepth]) ht

/-! ### 9.2 Scoped Row Polymorphism Examples (Records, Row Quantifiers & Variants) -/

/-- Scoped duplicate-label record `{ x = 10 | { x = true | {} } }`. -/
def dupRecordExpr : CoreExpr :=
  .recExtend "x" (.lit 10) (.recExtend "x" (.boolLit true) .recEmpty)

/-- Row-polymorphic open record projection `Λ ρ. λ r : { x : Int | ρ }. r.x`. -/
def polySelectX : CoreExpr :=
  .rowLam (.lam (.recSelect (.var 0) "x"))

theorem scoped_record_shadowing_example :
    HasType sigAB emptyStore [] .empty dupRecordExpr
      (.record (.extend "x" .int (.extend "x" .bool .empty))) ∧
    Steps (.recSelect dupRecordExpr "x") (.lit 10) ∧
    Steps (.recSelect (.recRestrict dupRecordExpr "x") "x") (.boolLit true) := by
  refine ⟨.recExtend .lit (.recExtend .boolLit .recEmpty), ?_, ?_⟩
  · exact .head (.recSelectHit (.lit 10) (.recExtend (.boolLit true) .recEmpty)) (.refl _)
  · exact .head
      (.recSelectStep (.recRestrictHit (.lit 10) (.recExtend (.boolLit true) .recEmpty)))
      (.head (.recSelectHit (.boolLit true) .recEmpty) (.refl _))

theorem poly_record_select_example :
    HasType sigAB emptyStore [] .empty polySelectX
      (.forallRow (.arrow (.record (.extend "x" .int (.var 0))) .int .empty)) ∧
    HasType sigAB emptyStore [] .empty (.app (.rowApp polySelectX) dupRecordExpr) .int ∧
    Steps (.app (.rowApp polySelectX) dupRecordExpr) (.lit 10) := by
  have hPoly : HasType sigAB emptyStore [] .empty polySelectX
      (.forallRow (.arrow (.record (.extend "x" .int (.var 0))) .int .empty)) :=
    .rowLam (.lam (.recSelect .here (.var rfl)))
  refine ⟨hPoly, ?_, ?_⟩
  · have hInst := HasType.rowApp (.extend "x" .bool .empty) rfl hPoly
    dsimp only [substRowInTy0, substTy, substRow, singleSubstRow] at hInst
    exact .app (.refl _) hInst (.recExtend .lit (.recExtend .boolLit .recEmpty))
  · refine .head (.appL .rowBeta) ?_
    refine .head (.beta (.recExtend (.lit 10) (.recExtend (.boolLit true) .recEmpty))) ?_
    dsimp only [subst0, subst, liftSubst, singleSubst]
    exact .head (.recSelectHit (.lit 10) (.recExtend (.boolLit true) .recEmpty)) (.refl _)

/-- Exhaustive scoped variant match discharging `"A"` then `"B"` into `absurdVar` on `[]`. -/
def variantDischargeExpr : CoreExpr :=
  .matchVar (.inj "B" (.lit 42)) "A"
    (.lit 0)
    (.matchVar (.var 0) "B"
      (.add (.var 0) (.lit 1))
      (.absurdVar (.var 0)))

theorem scoped_variant_discharge_example :
    HasType sigAB emptyStore [] .empty variantDischargeExpr .int ∧
    Steps variantDischargeExpr (.lit 43) := by
  refine ⟨?_, ?_⟩
  · have hInj : HasType sigAB emptyStore [] .empty (.inj "B" (.lit 42))
        (.variant (.extend "A" .bool (.extend "B" .int .empty))) :=
      .conv (.variant (.swap (by decide))) (.inj .lit)
    exact .matchVar hInj
      .lit
      (.matchVar (.var rfl)
        (.add (.var rfl) .lit)
        (.absurdVar (.var rfl)))
  · unfold variantDischargeExpr
    refine .head (.matchVarMiss (by decide) (.lit 42)) ?_
    dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
    refine .head (.matchVarHit (.lit 42)) ?_
    dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
    exact .head .addLit (.refl (.lit 43))

/-! ### 9.3 Scoped State × Multi-Shot Continuation Theorem (`scoped_state_multishot_example`) -/

/-- Effect signature with multi-shot `Amb : Unit -> Bool` and stateful `Inc : Unit -> Int`. -/
def sigStateAmb : EffSig
  | "Amb" => { paramTy := .unit, retTy := .bool, mode := .control }
  | "Inc" => { paramTy := .unit, retTy := .int,  mode := .control }
  | _     => { paramTy := .unit, retTy := .unit, mode := .oneShotTail }

def retAmbPair : CoreExpr :=
  .lam (.pair (.var 0) (.var 0))

def opAmbPair : CoreExpr :=
  .lam (.lam
    (.pair (.fst (.app (.var 0) (.boolLit true)))
           (.fst (.app (.var 0) (.boolLit false)))))

/-- Multi-shot `Amb` handler running both `true` and `false` resumptions and collecting their
    results as a pair `(branch_true, branch_false) : Int × Int`. -/
def runAmbPair (body : CoreExpr) : CoreExpr :=
  .handle "Amb" body retAmbPair opAmbPair

def retIncState : CoreExpr :=
  .lam (.lam (.var 1))

def opIncState : CoreExpr :=
  .lam (.lam (.lam
    (.letIn (.add (.var 0) (.lit 1))
            (.app (.app (.var 2) (.var 0)) (.var 0)))))

/-- State-passing deep handler for `Inc` initialized at state `0`:
    `Inc()` increments the current state `s ↦ s + 1` and yields `s + 1`. -/
def runInc0 (body : CoreExpr) : CoreExpr :=
  .app (.handle "Inc" body retIncState opIncState) (.lit 0)

/-- Shared client computation `let _ = perform "Amb" () in perform "Inc" ()`. -/
def ambThenInc : CoreExpr :=
  .letIn (.perform "Amb" .unit) (.perform "Inc" .unit)

/-- Local state handled **inside** multi-shot `Amb`: each branch gets its own state starting at `0`. -/
def stateInsideAmb : CoreExpr :=
  runAmbPair (runInc0 ambThenInc)

/-- State handled **outside** multi-shot `Amb`: state persists across both `Amb` resumptions. -/
def stateOutsideAmb : CoreExpr :=
  runInc0 (runAmbPair ambThenInc)

private theorem runAmbPair_typing {ε : Row CoreTy} {body : CoreExpr}
    (hb : HasType sigStateAmb emptyStore [] (.extend "Amb" .unit ε) body .int) :
    HasType sigStateAmb emptyStore [] ε (runAmbPair body) (.pair .int .int) :=
  .handle (τ_body := .int) rfl rfl hb
    (.lam (.pair (.var rfl) (.var rfl)))
    (.lam (.lam
      (.pair
        (.fst (.app (.refl _) (.var rfl) .boolLit))
        (.fst (.app (.refl _) (.var rfl) .boolLit)))))

private theorem runInc0_typing {ε : Row CoreTy} {τ : CoreTy} {body : CoreExpr}
    (hb : HasType sigStateAmb emptyStore [] (.extend "Inc" .unit ε) body τ) :
    HasType sigStateAmb emptyStore [] ε (runInc0 body) τ :=
  .app (.refl _)
    (.handle (τ_body := τ) rfl rfl hb
      (.lam (.lam (.var rfl)))
      (.lam (.lam (.lam
        (.letIn (.add (.var rfl) .lit)
          (.app (.refl _)
            (.app (.refl _) (.var rfl) (.var rfl))
            (.var rfl)))))))
    .lit

private def kInsideAmb : CoreExpr :=
  .lam (.handle "Amb"
    (.app (.handle "Inc" (.letIn (.var 0) (.perform "Inc" .unit)) retIncState opIncState) (.lit 0))
    retAmbPair opAmbPair)

private theorem kInsideAmb_branch_steps (b : Bool) :
    Steps (.fst (.app kInsideAmb (.boolLit b))) (.lit 1) := by
  unfold kInsideAmb retIncState opIncState retAmbPair opAmbPair
  refine .head (.fstStep (.beta (.boolLit b))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL (.handleStep (.letVal (.boolLit b)))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL
    (.handlePerform (ctx := .hole) .unit (by decide))))) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL (.appL (.beta .unit))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL (.beta (.lam _))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.beta (.lit 0)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.letL .addLit))) ?_
  have h01 : ((0 : Int) + 1) = 1 := rfl
  rw [h01]
  refine .head (.fstStep (.handleStep (.letVal (.lit 1)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL (.beta (.lit 1))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.appL (.handleRet (.lit 1))))) ?_
  refine .head (.fstStep (.handleStep (.appL (.beta (.lit 1))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleStep (.beta (.lit 1)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.fstStep (.handleRet (.lit 1))) ?_
  refine .head (.fstStep (.beta (.lit 1))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  exact .head (.fstPair (.lit 1) (.lit 1)) (.refl (.lit 1))

theorem stateInsideAmb_steps :
    Steps stateInsideAmb (.pair (.lit 1) (.lit 1)) := by
  unfold stateInsideAmb runAmbPair runInc0 ambThenInc
  refine .head
    (.handlePerform
      (ctx := .appL
        (.handleCtx "Inc" (.letL .hole (.perform "Inc" .unit)) retIncState opIncState)
        (.lit 0))
      .unit (by decide)) ?_
  have hShiftEq :
      CoreExpr.lam (.handle "Amb"
        (((EvalCtx.appL
            (.handleCtx "Inc" (.letL .hole (.perform "Inc" .unit)) retIncState opIncState)
            (.lit 0)).shift (· + 1)).plug (.var 0))
        (rename (· + 1) retAmbPair)
        (rename (· + 1) opAmbPair)) = kInsideAmb := rfl
  rw [hShiftEq]
  unfold opAmbPair
  refine .head (.appL (.beta .unit)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lam _)) ?_
  have hSubK :
      subst0 kInsideAmb
        (.pair (.fst (.app (.var 0) (.boolLit true)))
               (.fst (.app (.var 0) (.boolLit false)))) =
      .pair (.fst (.app kInsideAmb (.boolLit true)))
            (.fst (.app kInsideAmb (.boolLit false))) := rfl
  rw [hSubK]
  exact Steps.trans
    ((EvalCtx.pairL .hole (.fst (.app kInsideAmb (.boolLit false)))).plug_steps
      (kInsideAmb_branch_steps true))
    ((EvalCtx.pairR (.lit 1) (.lit 1) .hole).plug_steps
      (kInsideAmb_branch_steps false))

theorem stateOutsideAmb_steps :
    Steps stateOutsideAmb (.pair (.lit 1) (.lit 2)) := by
  unfold stateOutsideAmb runInc0 runAmbPair ambThenInc retAmbPair opAmbPair retIncState opIncState
  -- 1. Inner `Amb` handler captures only `let _ = [·] in Inc()` (inside outer `Inc` handler!)
  refine .head (.appL (.handleStep
    (.handlePerform (ctx := .letL .hole (.perform "Inc" .unit)) .unit (by decide)))) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  refine .head (.appL (.handleStep (.appL (.beta .unit)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.handleStep (.beta (.lam _)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 2. Left branch (`true`) enters `kAmb true` and performs the FIRST `Inc()`
  refine .head (.appL (.handleStep (.pairL (.fstStep (.beta (.boolLit true)))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.handleStep (.pairL (.fstStep (.handleStep (.letVal (.boolLit true))))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 3. Outer `Inc` handler intercepts FIRST `Inc()` at state `0`, transitioning state `0 -> 1`
  refine .head (.appL
    (.handlePerform
      (ctx := .pairL
        (.fstCtx (.handleCtx "Amb" .hole
          (.lam (.pair (.var 0) (.var 0)))
          (.lam (.lam (.pair (.fst (.app (.var 0) (.boolLit true)))
                             (.fst (.app (.var 0) (.boolLit false))))))))
        (.fst (.app
          (.lam (.handle "Amb" (.letIn (.var 0) (.perform "Inc" .unit))
            (.lam (.pair (.var 0) (.var 0)))
            (.lam (.lam (.pair (.fst (.app (.var 0) (.boolLit true)))
                               (.fst (.app (.var 0) (.boolLit false))))))))
          (.boolLit false))))
      .unit (by decide))) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  refine .head (.appL (.appL (.beta .unit))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.beta (.lam _))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lit 0)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.letL .addLit) ?_
  have h01 : ((0 : Int) + 1) = 1 := rfl
  rw [h01]
  refine .head (.letVal (.lit 1)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.beta (.lit 1))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 4. Left branch finishes at `.lit 1` while outer state argument is now `.lit 1`!
  refine .head (.appL (.handleStep (.pairL (.fstStep (.handleRet (.lit 1)))))) ?_
  refine .head (.appL (.handleStep (.pairL (.fstStep (.beta (.lit 1)))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.handleStep (.pairL (.fstPair (.lit 1) (.lit 1))))) ?_
  -- 5. Right branch (`false`) enters `kAmb false` and performs the SECOND `Inc()`
  refine .head (.appL (.handleStep (.pairR (.lit 1) (.fstStep (.beta (.boolLit false)))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.handleStep (.pairR (.lit 1) (.fstStep (.handleStep (.letVal (.boolLit false))))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 6. Outer `Inc` handler intercepts SECOND `Inc()` at state `1`, transitioning state `1 -> 2`!
  refine .head (.appL
    (.handlePerform
      (ctx := .pairR (.lit 1) (.lit 1)
        (.fstCtx (.handleCtx "Amb" .hole
          (.lam (.pair (.var 0) (.var 0)))
          (.lam (.lam (.pair (.fst (.app (.var 0) (.boolLit true)))
                             (.fst (.app (.var 0) (.boolLit false)))))))))
      .unit (by decide))) ?_
  dsimp only [EvalCtx.shift, EvalCtx.plug, rename, liftRen]
  refine .head (.appL (.appL (.beta .unit))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.beta (.lam _))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lit 1)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.letL .addLit) ?_
  have h12 : ((1 : Int) + 1) = 2 := rfl
  rw [h12]
  refine .head (.letVal (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.beta (.lit 2))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  -- 7. Right branch finishes at `.lit 2`, and `handle "Inc"` returns `(.pair (.lit 1) (.lit 2))`!
  refine .head (.appL (.handleStep (.pairR (.lit 1) (.fstStep (.handleRet (.lit 2)))))) ?_
  refine .head (.appL (.handleStep (.pairR (.lit 1) (.fstStep (.beta (.lit 2)))))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.appL (.handleStep (.pairR (.lit 1) (.fstPair (.lit 2) (.lit 2))))) ?_
  refine .head (.appL (.handleRet (.pair (.lit 1) (.lit 2)))) ?_
  refine .head (.appL (.beta (.pair (.lit 1) (.lit 2)))) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  refine .head (.beta (.lit 2)) ?_
  dsimp only [subst0, subst, liftSubst, singleSubst, rename, liftRen]
  exact .refl (.pair (.lit 1) (.lit 2))

/-- **Scoped State × Multi-Shot Handler Theorem (`scoped_state_multishot_example`)**:
    For the exact same effectful client computation `ambThenInc = (let _ = Amb() in Inc())`:
    - When state (`runInc0`) is handled **inside** multi-shot `Amb` (`stateInsideAmb`), each
      resumption receives its own independent state copy and evaluates to `(1, 1)`.
    - When state (`runInc0`) is handled **outside** multi-shot `Amb` (`stateOutsideAmb`), state
      accumulates across resumptions and evaluates to `(1, 2)`. -/
theorem scoped_state_multishot_example :
    HasType sigStateAmb emptyStore [] .empty stateInsideAmb (.pair .int .int) ∧
    HasType sigStateAmb emptyStore [] .empty stateOutsideAmb (.pair .int .int) ∧
    Steps stateInsideAmb (.pair (.lit 1) (.lit 1)) ∧
    Steps stateOutsideAmb (.pair (.lit 1) (.lit 2)) := by
  refine ⟨?_, ?_, stateInsideAmb_steps, stateOutsideAmb_steps⟩
  · exact runAmbPair_typing (runInc0_typing
      (.letIn
        (.perform rfl (.there (by decide) .here) .unit)
        (.perform rfl .here .unit)))
  · exact runInc0_typing (runAmbPair_typing
      (.letIn
        (.perform rfl .here .unit)
        (.perform rfl (.there (by decide) .here) .unit)))

end Rowa.Soundness
