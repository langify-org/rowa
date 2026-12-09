import Typing

namespace Rowa.Soundness

/-! ## 7. Unified Evaluation-Context Decomposition, Fiber Linearity & Subject Reduction -/

/-- Whether `ctx` encloses an active `.stFrameCtx h _` for region `h`. -/
def EvalCtx.hasStFrame (target : Nat) : EvalCtx → Bool
  | .hole                      => false
  | .addL c _                  => c.hasStFrame target
  | .addR _ _ c                => c.hasStFrame target
  | .ifCtx c _ _               => c.hasStFrame target
  | .pairL c _                 => c.hasStFrame target
  | .pairR _ _ c               => c.hasStFrame target
  | .fstCtx c                  => c.hasStFrame target
  | .sndCtx c                  => c.hasStFrame target
  | .appL c _                  => c.hasStFrame target
  | .appR _ _ c                => c.hasStFrame target
  | .letL c _                  => c.hasStFrame target
  | .tailBindL c _             => c.hasStFrame target
  | .tyAppCtx c                => c.hasStFrame target
  | .rowAppCtx c               => c.hasStFrame target
  | .recExtendVal _ c _        => c.hasStFrame target
  | .recExtendTail _ _ _ c     => c.hasStFrame target
  | .recSelectCtx c _          => c.hasStFrame target
  | .recRestrictCtx c _        => c.hasStFrame target
  | .injCtx _ c                => c.hasStFrame target
  | .matchVarCtx c _ _ _       => c.hasStFrame target
  | .absurdVarCtx c            => c.hasStFrame target
  | .performArg _ c            => c.hasStFrame target
  | .handleCtx _ c _ _         => c.hasStFrame target
  | .handleTailCtx _ c _       => c.hasStFrame target
  | .maskCtx _ c               => c.hasStFrame target
  | .refNewL c _               => c.hasStFrame target
  | .refNewR _ _ c             => c.hasStFrame target
  | .refGetCtx c               => c.hasStFrame target
  | .refSetL c _               => c.hasStFrame target
  | .refSetR _ _ c             => c.hasStFrame target
  | .stFrameCtx h c            => (h == target) || c.hasStFrame target
  | .spawnL c _                => c.hasStFrame target
  | .spawnR _ _ c              => c.hasStFrame target
  | .awaitCtx c                => c.hasStFrame target
  | .scopeFrameCtx _ c         => c.hasStFrame target

/-- Whether `ctx` encloses an active `.scopeFrameCtx h _` for nursery `h`. -/
def EvalCtx.hasScopeFrame (target : Nat) : EvalCtx → Bool
  | .hole                      => false
  | .addL c _                  => c.hasScopeFrame target
  | .addR _ _ c                => c.hasScopeFrame target
  | .ifCtx c _ _               => c.hasScopeFrame target
  | .pairL c _                 => c.hasScopeFrame target
  | .pairR _ _ c               => c.hasScopeFrame target
  | .fstCtx c                  => c.hasScopeFrame target
  | .sndCtx c                  => c.hasScopeFrame target
  | .appL c _                  => c.hasScopeFrame target
  | .appR _ _ c                => c.hasScopeFrame target
  | .letL c _                  => c.hasScopeFrame target
  | .tailBindL c _             => c.hasScopeFrame target
  | .tyAppCtx c                => c.hasScopeFrame target
  | .rowAppCtx c               => c.hasScopeFrame target
  | .recExtendVal _ c _        => c.hasScopeFrame target
  | .recExtendTail _ _ _ c     => c.hasScopeFrame target
  | .recSelectCtx c _          => c.hasScopeFrame target
  | .recRestrictCtx c _        => c.hasScopeFrame target
  | .injCtx _ c                => c.hasScopeFrame target
  | .matchVarCtx c _ _ _       => c.hasScopeFrame target
  | .absurdVarCtx c            => c.hasScopeFrame target
  | .performArg _ c            => c.hasScopeFrame target
  | .handleCtx _ c _ _         => c.hasScopeFrame target
  | .handleTailCtx _ c _       => c.hasScopeFrame target
  | .maskCtx _ c               => c.hasScopeFrame target
  | .refNewL c _               => c.hasScopeFrame target
  | .refNewR _ _ c             => c.hasScopeFrame target
  | .refGetCtx c               => c.hasScopeFrame target
  | .refSetL c _               => c.hasScopeFrame target
  | .refSetR _ _ c             => c.hasScopeFrame target
  | .stFrameCtx _ c            => c.hasScopeFrame target
  | .spawnL c _                => c.hasScopeFrame target
  | .spawnR _ _ c              => c.hasScopeFrame target
  | .awaitCtx c                => c.hasScopeFrame target
  | .scopeFrameCtx h c         => (h == target) || c.hasScopeFrame target

theorem FiberHandlerSafe.rowClosed {sig : EffSig} {r : Row CoreTy}
    (hf : FiberHandlerSafe sig r) : RowClosed r = true :=
  hf.toSpawnSafe.rowClosed

theorem FiberHandlerSafe.wfEffRow {sig : EffSig} {r : Row CoreTy}
    (hf : FiberHandlerSafe sig r) : WfEffRow r := by
  induction hf with
  | empty => trivial
  | extend hu _ _ ih => exact ⟨(effPayload_user hu).symm, ih⟩

theorem SpawnSafeFor.rowClosed {h : Nat} {sig : EffSig} {r : Row CoreTy}
    (hs : SpawnSafeFor h sig r) : RowClosed r = true :=
  hs.toSpawnSafe.rowClosed

theorem SpawnSafeFor.wfEffRow {h : Nat} {sig : EffSig} {r : Row CoreTy}
    (hs : SpawnSafeFor h sig r) : WfEffRow r := by
  induction hs with
  | empty => trivial
  | extendUser hu _ _ ih => exact ⟨(effPayload_user hu).symm, ih⟩
  | extendScope _ ih => exact ⟨(effPayload_effScope h).symm, ih⟩

/-- A portable handler-clause row fits into any well-formed target row that has at least as
    many occurrences of each of its labels. -/
theorem FiberHandlerSafe.rowSub_of_count {sig : EffSig} {r ε_tgt : Row CoreTy}
    (hf : FiberHandlerSafe sig r)
    (hW : WfEffRow ε_tgt)
    (hCnt : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      rowCount l r ≤ rowCount l ε_tgt) :
    RowSub r ε_tgt := by
  induction hf generalizing ε_tgt with
  | empty => exact .empty ε_tgt
  | @extend l tl hu hm _ ih =>
    have hPos : 0 < rowCount l ε_tgt := by
      have h := hCnt l hu hm
      simp only [rowCount, ↓reduceIte] at h
      omega
    obtain ⟨p, hlk⟩ := rowCount_pos_lookup hPos
    have hp : p = .unit := by rw [hW.lookup_payload hlk, effPayload_user hu]
    subst hp
    obtain ⟨ε', hrem⟩ := hlk.toRemove
    have hTl : RowSub tl ε' := by
      refine ih (hW.remove hrem) ?_
      intro l' hu' hm'
      have h := hCnt l' hu' hm'
      by_cases hEq : l' = l
      · subst hEq
        have h1 := hrem.rowCount_self
        simp only [rowCount, ↓reduceIte] at h
        omega
      · have h1 := hrem.rowCount_other hEq
        simp only [rowCount, hEq, ↓reduceIte, Nat.zero_add] at h
        omega
    exact .trans (.lift hTl) (.equiv (.symm (RowEquiv.from_remove hrem)))

theorem FiberHandlerSafe.rowSub_target {sig : EffSig} {r ε_src ε_tgt : Row CoreTy}
    (hf : FiberHandlerSafe sig r)
    (hsub : RowSub r ε_src)
    (hW : WfEffRow ε_tgt)
    (hMap : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      rowCount l ε_src ≤ rowCount l ε_tgt) :
    RowSub r ε_tgt :=
  hf.rowSub_of_count hW (fun l hu hm => Nat.le_trans (hsub.rowCount_le hu) (hMap l hu hm))

theorem SpawnSafeFor.rowSub_of_count {h : Nat} {sig : EffSig} {r ε_tgt : Row CoreTy}
    (hs : SpawnSafeFor h sig r)
    (hScopeTgt : LookupRow (effScope h) ε_tgt (.region h))
    (hW : WfEffRow ε_tgt)
    (hCnt : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      rowCount l r ≤ rowCount l ε_tgt) :
    RowSub r ε_tgt := by
  induction hs generalizing ε_tgt with
  | empty => exact .empty ε_tgt
  | @extendUser l tl hu hm _ ih =>
    have hPos : 0 < rowCount l ε_tgt := by
      have h := hCnt l hu hm
      simp only [rowCount, ↓reduceIte] at h
      omega
    obtain ⟨p, hlk⟩ := rowCount_pos_lookup hPos
    have hp : p = .unit := by rw [hW.lookup_payload hlk, effPayload_user hu]
    subst hp
    obtain ⟨ε', hrem⟩ := hlk.toRemove
    have hTl : RowSub tl ε' := by
      refine ih (hrem.lookup_other (Ne.symm (userEff_ne_effScope hu h)) hScopeTgt) (hW.remove hrem) ?_
      intro l' hu' hm'
      have h := hCnt l' hu' hm'
      by_cases hEq : l' = l
      · subst hEq
        have h1 := hrem.rowCount_self
        simp only [rowCount, ↓reduceIte] at h
        omega
      · have h1 := hrem.rowCount_other hEq
        simp only [rowCount, hEq, ↓reduceIte, Nat.zero_add] at h
        omega
    exact .trans (.lift hTl) (.equiv (.symm (RowEquiv.from_remove hrem)))
  | @extendScope tl _ ih =>
    have hTl : RowSub tl ε_tgt := by
      refine ih hScopeTgt hW ?_
      intro l' hu' hm'
      have hc := hCnt l' hu' hm'
      simp only [rowCount, userEff_ne_effScope hu' h, ↓reduceIte, Nat.zero_add] at hc
      exact hc
    exact .trans (.lift hTl) (.drop_dup (not_isUserEff_effScope h) hScopeTgt)

theorem SpawnSafeFor.rowSub_target {h : Nat} {sig : EffSig} {r ε_src ε_tgt : Row CoreTy}
    (hs : SpawnSafeFor h sig r)
    (hsub : RowSub r ε_src)
    (hScopeTgt : LookupRow (effScope h) ε_tgt (.region h))
    (hW : WfEffRow ε_tgt)
    (hMap : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      rowCount l ε_src ≤ rowCount l ε_tgt) :
    RowSub r ε_tgt :=
  hs.rowSub_of_count hScopeTgt hW (fun l hu hm => Nat.le_trans (hsub.rowCount_le hu) (hMap l hu hm))

theorem LookupRow.extend_inv {α : Type} {l l' : String} {a b : α} {tl : Row α}
    (hlk : LookupRow l (.extend l' b tl) a) :
    (l = l' ∧ a = b) ∨ (l ≠ l' ∧ LookupRow l tl a) := by
  generalize hr : Row.extend l' b tl = r at hlk
  cases hlk with
  | here => injection hr with e1 e2 _; exact .inl ⟨e1.symm, e2.symm⟩
  | there hne htl => injection hr with e1 _ e3; subst e1; subst e3; exact .inr ⟨hne, htl⟩

/-- Bundle of pure `Prop` guarantees produced by decomposing `HasType sig S Γ ε_out (ctx.plug focus) τ`. -/
structure CtxDecompProps (sig : EffSig) (S : StoreCtx) (Γ : Ctx)
    (ctx : EvalCtx) (focus : CoreExpr) (ε_out : Row CoreTy) (τ : CoreTy)
    (ε_in : Row CoreTy) (τ_in : CoreTy) : Prop where
  focusTy : HasType sig S Γ ε_in focus τ_in
  unhandledProp :
    ∀ eff k k', IsUserEff eff = true → ctx.free eff k = some k' →
      k < rowCount eff ε_in → k' < rowCount eff ε_out
  regionBarrier :
    ctx.crossesRegionFrame = true →
      ∀ eff k k', IsUserEff eff = true → (sig eff).mode = .control →
        ctx.free eff k = some k' →
        ¬ k < rowCount eff ε_in
  activeStProp :
    ∀ h, LookupRow (effSt h) ε_in (.region h) →
      LookupRow (effSt h) ε_out (.region h) ∨ ctx.hasStFrame h = true
  activeScopeProp :
    ∀ h, LookupRow (effScope h) ε_in (.region h) →
      LookupRow (effScope h) ε_out (.region h) ∨ ctx.hasScopeFrame h = true
  wrapTail :
    ∀ (h : Nat) (ε_tgt ε_d : Row CoreTy) (S' : StoreCtx) (d : CoreExpr) (τ_d : CoreTy),
      Γ = [] →
      StoreExt S S' →
      LookupRow (effScope h) ε_tgt (.region h) →
      WfEffRow ε_tgt →
      (∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
        rowCount l ε_out ≤ rowCount l ε_tgt) →
      SpawnSafeFor h sig ε_d →
      RowSub ε_d ε_in →
      HasType sig S' [] ε_d d τ_d →
      HasType sig S' [] ε_tgt (ctx.wrapTailHandlers d) τ_d
  replug :
    ∀ {S' : StoreCtx} {focus' : CoreExpr},
      StoreExt S S' →
      HasType sig S' Γ ε_in focus' τ_in →
      HasType sig S' Γ ε_out (ctx.plug focus') τ
  replugShift :
    ∀ {S' : StoreCtx} {Γ' : Ctx} {ρ : Nat → Nat} {focus' : CoreExpr},
      StoreExt S S' →
      (∀ i t, lookupCtx Γ i = some t → lookupCtx Γ' (ρ i) = some t) →
      (∀ ε', HasType sig S' Γ' ε' focus' τ_in) →
      HasType sig S' Γ' ε_out ((ctx.shift ρ).plug focus') τ

abbrev CtxDecomp (sig : EffSig) (S : StoreCtx) (Γ : Ctx)
    (ctx : EvalCtx) (focus : CoreExpr) (ε_out : Row CoreTy) (τ : CoreTy) : Prop :=
  ∃ ε_in τ_in, CtxDecompProps sig S Γ ctx focus ε_out τ ε_in τ_in

private theorem CtxDecomp.weakenOuter {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {focus : CoreExpr} {ε₁ ε₂ : Row CoreTy} {τ₁ τ₂ : CoreTy}
    (hsub : RowSub ε₁ ε₂) (heq : TyEquiv τ₁ τ₂)
    (hd0 : CtxDecomp sig S Γ ctx focus ε₁ τ₁) :
    CtxDecomp sig S Γ ctx focus ε₂ τ₂ := by
  obtain ⟨ε_in, τ_in, hd⟩ := hd0
  exact ⟨ε_in, τ_in,
    { focusTy := hd.focusTy
      unhandledProp := fun eff k k' hu hfr hlt =>
        Nat.lt_of_lt_of_le (hd.unhandledProp eff k k' hu hfr hlt) (hsub.rowCount_le hu)
      regionBarrier := hd.regionBarrier
      activeStProp := fun h hlk =>
        match hd.activeStProp h hlk with
        | .inl hOut => .inl (hsub.lookup hOut)
        | .inr hFr => .inr hFr
      activeScopeProp := fun h hlk =>
        match hd.activeScopeProp h hlk with
        | .inl hOut => .inl (hsub.lookup hOut)
        | .inr hFr => .inr hFr
      wrapTail := fun h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hs hsubD hTyD =>
        hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW
          (fun l hu hm => Nat.le_trans (hsub.rowCount_le hu) (hMap l hu hm)) hs hsubD hTyD
      replug := fun hext hFocus' => .conv heq (.subEff hsub (hd.replug hext hFocus'))
      replugShift := fun hext hρ hFocus' => .conv heq (.subEff hsub (hd.replugShift hext hρ hFocus')) }⟩

private theorem liftRen_lookup {Γ Γ' : Ctx} {ρ : Nat → Nat} {t₀ : CoreTy}
    (hρ : ∀ i t, lookupCtx Γ i = some t → lookupCtx Γ' (ρ i) = some t) :
    ∀ i t, lookupCtx (t₀ :: Γ) i = some t → lookupCtx (t₀ :: Γ') (liftRen ρ i) = some t := by
  intro i t hlk
  cases i with
  | zero => exact hlk
  | succ n => exact hρ n t hlk

/-- **Master Evaluation-Context Decomposition Theorem**:
    decomposes any well-typed `ctx.plug focus` into typing at the hole plus effect propagation,
    linear region-frame barriers, active region witnesses, concurrent fiber tail-handler
    wrapping, and direct + De Bruijn-shifted context replugging. -/
theorem EvalCtx.decomp_typing {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {focus : CoreExpr} {ε : Row CoreTy} {τ : CoreTy}
    (ht : HasType sig S Γ ε (ctx.plug focus) τ) :
    CtxDecomp sig S Γ ctx focus ε τ := by
  induction ctx generalizing Γ ε τ with
  | hole =>
    exact ⟨ε, τ,
      { focusTy := ht
        unhandledProp := fun _ _ _ _ hfr hlt => by
          simp only [EvalCtx.free, Option.some.injEq] at hfr
          subst hfr
          exact hlt
        regionBarrier := fun hCr => by cases hCr
        activeStProp := fun _ hlk => .inl hlk
        activeScopeProp := fun _ hlk => .inl hlk
        wrapTail := fun _ _ _ _ _ _ _ _ hScope hW hMap hs hsubD hTyD =>
          .subEff (SpawnSafeFor.rowSub_target hs hsubD hScope hW hMap) hTyD
        replug := fun _ hFocus' => hFocus'
        replugShift := fun _ _ hFocus' => hFocus' ε }⟩
  | addL c rhs ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .add (c.plug focus) rhs →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.addL c rhs) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | add h₁ h₂ =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC h₁
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .add (hd.replug hext hf) (h₂.weakenStore hext)
            replugShift := fun hext hρ hf => .add (hd.replugShift hext hρ hf) (rename_typing (h₂.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | addR lhs hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .add lhs (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.addR lhs hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | add h₁ h₂ =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC h₂
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .add (h₁.weakenStore hext) (hd.replug hext hf)
            replugShift := fun hext hρ hf => .add (rename_typing (h₁.weakenStore hext) hρ) (hd.replugShift hext hρ hf) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | ifCtx c tb eb ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .ifElse (c.plug focus) tb eb →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.ifCtx c tb eb) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | ifElse hc htb heb =>
        subst hSig; subst hS; injection hFull with ec et ee; subst ec; subst et; subst ee
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hc
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .ifElse (hd.replug hext hf) (htb.weakenStore hext) (heb.weakenStore hext)
            replugShift := fun hext hρ hf => .ifElse (hd.replugShift hext hρ hf)
              (rename_typing (htb.weakenStore hext) hρ)
              (rename_typing (heb.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | pairL c snd ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .pair (c.plug focus) snd →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.pairL c snd) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | pair h₁ h₂ =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC h₁
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .pair (hd.replug hext hf) (h₂.weakenStore hext)
            replugShift := fun hext hρ hf => .pair (hd.replugShift hext hρ hf) (rename_typing (h₂.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | pairR fst hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .pair fst (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.pairR fst hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | pair h₁ h₂ =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC h₂
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .pair (h₁.weakenStore hext) (hd.replug hext hf)
            replugShift := fun hext hρ hf => .pair (rename_typing (h₁.weakenStore hext) hρ) (hd.replugShift hext hρ hf) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | fstCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .fst (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.fstCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | fst hp =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hp
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .fst (hd.replug hext hf)
            replugShift := fun hext hρ hf => .fst (hd.replugShift hext hρ hf) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | sndCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .snd (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.sndCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | snd hp =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hp
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf => .snd (hd.replug hext hf)
            replugShift := fun hext hρ hf => .snd (hd.replugShift hext hρ hf) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | appL c arg ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .app (c.plug focus) arg →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.appL c arg) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | app hsub hf ha =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hf
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hf' => .app hsub (hd.replug hext hf') (ha.weakenStore hext)
            replugShift := fun hext hρ hf' => .app hsub (hd.replugShift hext hρ hf') (rename_typing (ha.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | appR fn hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .app fn (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.appR fn hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | app hsub hf ha =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC ha
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext ha' => .app hsub (hf.weakenStore hext) (hd.replug hext ha')
            replugShift := fun hext hρ ha' => .app hsub (rename_typing (hf.weakenStore hext) hρ) (hd.replugShift hext hρ ha') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | letL c body ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .letIn (c.plug focus) body →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.letL c body) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | letIn hv hb =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hv
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hv' => .letIn (hd.replug hext hv') (hb.weakenStore hext)
            replugShift := fun hext hρ hv' =>
              .letIn (hd.replugShift hext hρ hv') (rename_typing (hb.weakenStore hext) (liftRen_lookup hρ)) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | tailBindL c body ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .tailBind (c.plug focus) body →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.tailBindL c body) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | tailBind hf hsub hv hb =>
        cases hSig; cases hS; injection hFull with e1 e2; cases e1; cases e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hv
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := fun eff k k' hu hfr hlt =>
        Nat.lt_of_lt_of_le (hd.unhandledProp eff k k' hu hfr hlt) (hsub.rowCount_le hu)
            regionBarrier := fun _ eff k k' huEff hMode hfr hlt => by
              have h1 := hd.unhandledProp eff k k' huEff hfr hlt
              rw [SpawnSafe.rowCount_control hf.toSpawnSafe huEff hMode] at h1
              exact Nat.not_lt_zero _ h1
            activeStProp := fun h hlk =>
              match hd.activeStProp h hlk with
              | .inl hOut => .inl (hsub.lookup hOut)
              | .inr hFr => .inr hFr
            activeScopeProp := fun h hlk =>
              match hd.activeScopeProp h hlk with
              | .inl hOut => .inl (hsub.lookup hOut)
              | .inr hFr => .inr hFr
            wrapTail := fun h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hs hsubD hTyD =>
              hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW
                (fun l hu hm => Nat.le_trans (hsub.rowCount_le hu) (hMap l hu hm)) hs hsubD hTyD
            replug := fun hext hv' => .tailBind hf hsub (hd.replug hext hv') (hb.weakenStore hext)
            replugShift := fun hext hρ hv' =>
              .tailBind hf hsub (hd.replugShift hext hρ hv') (rename_typing (hb.weakenStore hext) (liftRen_lookup hρ)) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | tyAppCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .tyApp (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.tyAppCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | tyApp τ_arg hwf hp =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hp
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hp' => .tyApp τ_arg (wfTy_mono τ_arg hext.regs_sub hwf) (hd.replug hext hp')
            replugShift := fun hext hρ hp' => .tyApp τ_arg (wfTy_mono τ_arg hext.regs_sub hwf) (hd.replugShift hext hρ hp') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | rowAppCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .rowApp (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.rowAppCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | rowApp r_arg hwf hp =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hp
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hp' => .rowApp r_arg (wfRow_mono r_arg hext.regs_sub hwf) (hd.replug hext hp')
            replugShift := fun hext hρ hp' => .rowApp r_arg (wfRow_mono r_arg hext.regs_sub hwf) (hd.replugShift hext hρ hp') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | recExtendVal l c recExpr ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .recExtend l (c.plug focus) recExpr →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.recExtendVal l c recExpr) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | recExtend hv hr =>
        subst hSig; subst hS; injection hFull with el ev er; subst el; subst ev; subst er
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hv
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hv' => .recExtend (hd.replug hext hv') (hr.weakenStore hext)
            replugShift := fun hext hρ hv' => .recExtend (hd.replugShift hext hρ hv') (rename_typing (hr.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | recExtendTail l val hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .recExtend l val (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.recExtendTail l val hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | recExtend hval hr =>
        subst hSig; subst hS; injection hFull with el ev er; subst el; subst ev; subst er
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hr
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hr' => .recExtend (hval.weakenStore hext) (hd.replug hext hr')
            replugShift := fun hext hρ hr' => .recExtend (rename_typing (hval.weakenStore hext) hρ) (hd.replugShift hext hρ hr') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | recSelectCtx c l ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .recSelect (c.plug focus) l →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.recSelectCtx c l) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | recSelect hlk hr =>
        subst hSig; subst hS; injection hFull with er el; subst er; subst el
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hr
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hr' => .recSelect hlk (hd.replug hext hr')
            replugShift := fun hext hρ hr' => .recSelect hlk (hd.replugShift hext hρ hr') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | recRestrictCtx c l ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .recRestrict (c.plug focus) l →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.recRestrictCtx c l) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | recRestrict hrem hr =>
        subst hSig; subst hS; injection hFull with er el; subst er; subst el
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hr
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hr' => .recRestrict hrem (hd.replug hext hr')
            replugShift := fun hext hρ hr' => .recRestrict hrem (hd.replugShift hext hρ hr') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | injCtx l c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .inj l (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.injCtx l c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | inj hv =>
        subst hSig; subst hS; injection hFull with el ev; subst el; subst ev
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hv
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hv' => .inj (hd.replug hext hv')
            replugShift := fun hext hρ hv' => .inj (hd.replugShift hext hρ hv') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | matchVarCtx c l br rest ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .matchVar (c.plug focus) l br rest →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.matchVarCtx c l br rest) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | matchVar hs hbr hrest =>
        subst hSig; subst hS; injection hFull with es el e1 e2; subst es; subst el; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hs
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hs' => .matchVar (hd.replug hext hs') (hbr.weakenStore hext) (hrest.weakenStore hext)
            replugShift := fun hext hρ hs' =>
              .matchVar (hd.replugShift hext hρ hs')
                (rename_typing (hbr.weakenStore hext) (liftRen_lookup hρ))
                (rename_typing (hrest.weakenStore hext) (liftRen_lookup hρ)) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | absurdVarCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .absurdVar (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.absurdVarCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | absurdVar hs =>
        subst hSig; subst hS; injection hFull with es; subst es
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hs
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hs' => .absurdVar (hd.replug hext hs')
            replugShift := fun hext hρ hs' => .absurdVar (hd.replugShift hext hρ hs') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | performArg eff c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .perform eff (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.performArg eff c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | perform hu hlk ha =>
        subst hSig; subst hS; injection hFull with ee ea; subst ee; subst ea
        obtain ⟨ε_in, τ_in, hd⟩ := ihC ha
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext ha' => .perform hu hlk (hd.replug hext ha')
            replugShift := fun hext hρ ha' => .perform hu hlk (hd.replugShift hext hρ ha') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | handleCtx hEff c retCl opCl ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .handle hEff (c.plug focus) retCl opCl →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.handleCtx hEff c retCl opCl) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | handle hu hm hb hret hop =>
        cases hSig; cases hS; injection hFull with ee eb er eo; cases ee; cases eb; cases er; cases eo
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hb
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := by
              intro eff k k' huEff hfr hlt
              obtain ⟨n, hn, hDepth⟩ := EvalCtx.free_handleCtx_inv hfr
              exact handlerDepth_rowCount hDepth (hd.unhandledProp eff k n huEff hn hlt)
            regionBarrier := by
              intro hCr eff k k' huEff hMode hfr
              obtain ⟨n, hn, _⟩ := EvalCtx.free_handleCtx_inv hfr
              exact hd.regionBarrier hCr eff k n huEff hMode hn
            activeStProp := by
              intro h hlkIn
              rcases hd.activeStProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (userEff_ne_effSt hu h hEq.symm)
                · exact .inl htl
              · exact .inr hFr
            activeScopeProp := by
              intro h hlkIn
              rcases hd.activeScopeProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (userEff_ne_effScope hu h hEq.symm)
                · exact .inl htl
              · exact .inr hFr
            wrapTail := by
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hs hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW ?_ hs hsubD hTyD
              intro l huL hmL
              have hne : l ≠ hEff := by intro hEq; subst hEq; rw [hm] at hmL; cases hmL
              simp only [rowCount, hne, ↓reduceIte, Nat.zero_add]
              exact hMap l huL hmL
            replug := fun hext hb' =>
              .handle hu hm (hd.replug hext hb') (hret.weakenStore hext) (hop.weakenStore hext)
            replugShift := fun hext hρ hb' =>
              .handle hu hm (hd.replugShift hext hρ hb')
                (rename_typing (hret.weakenStore hext) hρ)
                (rename_typing (hop.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | handleTailCtx hEff c opCl ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .handleTail hEff (c.plug focus) opCl →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.handleTailCtx hEff c opCl) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | @handleTail _ _ _ ε_body ε_cl _ _ _ _ hu hm hf hsubCl hb hop =>
        cases hSig; cases hS; injection hFull with ee eb eo; cases ee; cases eb; cases eo
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hb
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := by
              intro eff k k' huEff hfr hlt
              obtain ⟨n, hn, hDepth⟩ := EvalCtx.free_handleTailCtx_inv hfr
              exact handlerDepth_rowCount hDepth (hd.unhandledProp eff k n huEff hn hlt)
            regionBarrier := by
              intro hCr eff k k' huEff hMode hfr
              obtain ⟨n, hn, _⟩ := EvalCtx.free_handleTailCtx_inv hfr
              exact hd.regionBarrier hCr eff k n huEff hMode hn
            activeStProp := by
              intro h hlkIn
              rcases hd.activeStProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (userEff_ne_effSt hu h hEq.symm)
                · exact .inl htl
              · exact .inr hFr
            activeScopeProp := by
              intro h hlkIn
              rcases hd.activeScopeProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (userEff_ne_effScope hu h hEq.symm)
                · exact .inl htl
              · exact .inr hFr
            wrapTail := by
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hs hsubD hTyD
              subst hΓ
              have hScopeInner : LookupRow (effScope h) (.extend hEff CoreTy.unit ε_tgt) (CoreTy.region h) :=
                .there (Ne.symm (userEff_ne_effScope hu h)) hScope
              have hWInner : WfEffRow (.extend hEff CoreTy.unit ε_tgt) :=
                ⟨(effPayload_user hu).symm, hW⟩
              have hMapInner : ∀ l, IsUserEff l = true → (sig l).mode = EffMode.oneShotTail →
                  rowCount l (.extend hEff CoreTy.unit ε_body) ≤
                  rowCount l (.extend hEff CoreTy.unit ε_tgt) := by
                intro l huL hmL
                have h1 := hMap l huL hmL
                simp only [rowCount]
                omega
              have hWrappedBody := hd.wrapTail h (.extend hEff CoreTy.unit ε_tgt) ε_d S' d τ_d rfl hext hScopeInner hWInner hMapInner hs hsubD hTyD
              have hSubClTgt : RowSub ε_cl ε_tgt := FiberHandlerSafe.rowSub_target hf hsubCl hW hMap
              exact .handleTail hu hm hf hSubClTgt hWrappedBody (hop.weakenStore hext)
            replug := fun hext hb' =>
              .handleTail hu hm hf hsubCl (hd.replug hext hb') (hop.weakenStore hext)
            replugShift := fun hext hρ hb' =>
              .handleTail hu hm hf hsubCl (hd.replugShift hext hρ hb')
                (rename_typing (hop.weakenStore hext) (liftRen_lookup hρ)) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | maskCtx mEff c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .mask mEff (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.maskCtx mEff c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | @mask _ _ _ ε_b _ _ _ hu hm hb =>
        cases hSig; cases hS; injection hFull with ee eb; cases ee; cases eb
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hb
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := by
              intro eff k k' huEff hfr hlt
              obtain ⟨n, hn, rfl⟩ := EvalCtx.free_maskCtx_inv hfr
              have h1 := hd.unhandledProp eff k n huEff hn hlt
              by_cases hEq : mEff = eff
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte, rowCount]
                omega
              · have hne : eff ≠ mEff := fun h' => hEq h'.symm
                have hb' : (mEff == eff) = false := by simpa using hEq
                simp only [hb', Bool.false_eq_true, ↓reduceIte, rowCount, hne, Nat.zero_add]
                exact h1
            regionBarrier := by
              intro hCr eff k k' huEff hMode hfr
              obtain ⟨n, hn, _⟩ := EvalCtx.free_maskCtx_inv hfr
              exact hd.regionBarrier hCr eff k n huEff hMode hn
            activeStProp := by
              intro h hlkIn
              rcases hd.activeStProp h hlkIn with hOut | hFr
              · exact .inl (.there (Ne.symm (userEff_ne_effSt hu h)) hOut)
              · exact .inr hFr
            activeScopeProp := by
              intro h hlkIn
              rcases hd.activeScopeProp h hlkIn with hOut | hFr
              · exact .inl (.there (Ne.symm (userEff_ne_effScope hu h)) hOut)
              · exact .inr hFr
            wrapTail := by
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hs hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW ?_ hs hsubD hTyD
              intro l huL hmL
              have hne : l ≠ mEff := by intro hEq; subst hEq; rw [hm] at hmL; cases hmL
              have h1 := hMap l huL hmL
              simp only [rowCount, hne, ↓reduceIte, Nat.zero_add] at h1
              exact h1
            replug := fun hext hb' => .mask hu hm (hd.replug hext hb')
            replugShift := fun hext hρ hb' => .mask hu hm (hd.replugShift hext hρ hb') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | refNewL c init ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .refNew (c.plug focus) init →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.refNewL c init) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | refNew hlk hst hinit =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hst
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hst' => .refNew hlk (hd.replug hext hst') (hinit.weakenStore hext)
            replugShift := fun hext hρ hst' => .refNew hlk (hd.replugShift hext hρ hst') (rename_typing (hinit.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | refNewR st hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .refNew st (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.refNewR st hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | refNew hlk hst hinit =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hinit
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hinit' => .refNew hlk (hst.weakenStore hext) (hd.replug hext hinit')
            replugShift := fun hext hρ hinit' => .refNew hlk (rename_typing (hst.weakenStore hext) hρ) (hd.replugShift hext hρ hinit') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | refGetCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .refGet (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.refGetCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | refGet hlk hr =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hr
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hr' => .refGet hlk (hd.replug hext hr')
            replugShift := fun hext hρ hr' => .refGet hlk (hd.replugShift hext hρ hr') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | refSetL c val ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .refSet (c.plug focus) val →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.refSetL c val) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | refSet hlk hr hval =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hr
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hr' => .refSet hlk (hd.replug hext hr') (hval.weakenStore hext)
            replugShift := fun hext hρ hr' => .refSet hlk (hd.replugShift hext hρ hr') (rename_typing (hval.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | refSetR r hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .refSet r (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.refSetR r hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | refSet hlk hr hval =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hval
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hval' => .refSet hlk (hr.weakenStore hext) (hd.replug hext hval')
            replugShift := fun hext hρ hval' => .refSet hlk (rename_typing (hr.weakenStore hext) hρ) (hd.replugShift hext hρ hval') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | stFrameCtx hReg c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .stFrame hReg (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.stFrameCtx hReg c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | stFrame hIn hs hb =>
        cases hSig; cases hS; injection hFull with eh eb; cases eh; cases eb
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hb
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := by
              intro eff k k' huEff hfr hlt
              have h1 := hd.unhandledProp eff k k' huEff hfr hlt
              simp only [rowCount, userEff_ne_effSt huEff hReg, ↓reduceIte, Nat.zero_add] at h1
              exact h1
            regionBarrier := by
              intro _ eff k k' huEff hMode hfr hlt
              have h1 := hd.unhandledProp eff k k' huEff hfr hlt
              simp only [rowCount, userEff_ne_effSt huEff hReg, ↓reduceIte, Nat.zero_add] at h1
              rw [SpawnSafe.rowCount_control hs huEff hMode] at h1
              exact Nat.not_lt_zero _ h1
            activeStProp := by
              intro h hlkIn
              rcases hd.activeStProp h hlkIn with hExt | hFr
              · by_cases hEq : hReg = h
                · subst hEq
                  simp [EvalCtx.hasStFrame]
                · rcases LookupRow.extend_inv hExt with ⟨hStrEq, _⟩ | ⟨_, htl⟩
                  · exact False.elim (hEq (effSt_injective hStrEq.symm))
                  · exact .inl htl
              · simp [EvalCtx.hasStFrame, hFr]
            activeScopeProp := by
              intro h hlkIn
              rcases hd.activeScopeProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hStrEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (effSt_ne_effScope hReg h hStrEq.symm)
                · exact .inl htl
              · exact .inr hFr
            wrapTail := by
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hsD hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW ?_ hsD hsubD hTyD
              intro l huL hmL
              simp only [rowCount, userEff_ne_effSt huL hReg, ↓reduceIte, Nat.zero_add]
              exact hMap l huL hmL
            replug := fun hext hb' =>
              .stFrame (hext.regs_sub _ hIn) hs (hd.replug hext hb')
            replugShift := fun hext hρ hb' =>
              .stFrame (hext.regs_sub _ hIn) hs (hd.replugShift hext hρ hb') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | spawnL c thunk ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .spawn (c.plug focus) thunk →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.spawnL c thunk) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | spawn hlk hs hsub hsc hth =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hsc
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hsc' => .spawn hlk hs hsub (hd.replug hext hsc') (hth.weakenStore hext)
            replugShift := fun hext hρ hsc' => .spawn hlk hs hsub (hd.replugShift hext hρ hsc') (rename_typing (hth.weakenStore hext) hρ) }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | spawnR sc hv c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .spawn sc (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.spawnR sc hv c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | spawn hlk hs hsub hsc hth =>
        subst hSig; subst hS; injection hFull with e1 e2; subst e1; subst e2
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hth
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext hth' => .spawn hlk hs hsub (hsc.weakenStore hext) (hd.replug hext hth')
            replugShift := fun hext hρ hth' => .spawn hlk hs hsub (rename_typing (hsc.weakenStore hext) hρ) (hd.replugShift hext hρ hth') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | awaitCtx c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .awaitTask (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.awaitCtx c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | awaitTask hlk htk =>
        subst hSig; subst hS; injection hFull with e1; subst e1
        obtain ⟨ε_in, τ_in, hd⟩ := ihC htk
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy, unhandledProp := hd.unhandledProp, regionBarrier := hd.regionBarrier
            activeStProp := hd.activeStProp, activeScopeProp := hd.activeScopeProp, wrapTail := hd.wrapTail
            replug := fun hext htk' => .awaitTask hlk (hd.replug hext htk')
            replugShift := fun hext hρ htk' => .awaitTask hlk (hd.replugShift hext hρ htk') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)
  | scopeFrameCtx hReg c ih =>
    have hAux : ∀ {sig₀ S₀ Γ₀ ε₀ τ₀ full},
        HasType sig₀ S₀ Γ₀ ε₀ full τ₀ → sig₀ = sig → S₀ = S → full = .scopeFrame hReg (c.plug focus) →
        (∀ {Γ₁ ε₁ τ₁}, HasType sig S Γ₁ ε₁ (c.plug focus) τ₁ → CtxDecomp sig S Γ₁ c focus ε₁ τ₁) →
        CtxDecomp sig S Γ₀ (.scopeFrameCtx hReg c) focus ε₀ τ₀ := by
      intro sig₀ S₀ Γ₀ ε₀ τ₀ full ht0 hSig hS hFull ihC
      induction ht0 with
      | scopeFrame hIn hs hb =>
        cases hSig; cases hS; injection hFull with eh eb; cases eh; cases eb
        obtain ⟨ε_in, τ_in, hd⟩ := ihC hb
        exact ⟨ε_in, τ_in,
          { focusTy := hd.focusTy
            unhandledProp := by
              intro eff k k' huEff hfr hlt
              have h1 := hd.unhandledProp eff k k' huEff hfr hlt
              simp only [rowCount, userEff_ne_effScope huEff hReg, ↓reduceIte, Nat.zero_add] at h1
              exact h1
            regionBarrier := by
              intro _ eff k k' huEff hMode hfr hlt
              have h1 := hd.unhandledProp eff k k' huEff hfr hlt
              simp only [rowCount, userEff_ne_effScope huEff hReg, ↓reduceIte, Nat.zero_add] at h1
              rw [SpawnSafe.rowCount_control hs huEff hMode] at h1
              exact Nat.not_lt_zero _ h1
            activeStProp := by
              intro h hlkIn
              rcases hd.activeStProp h hlkIn with hExt | hFr
              · rcases LookupRow.extend_inv hExt with ⟨hStrEq, _⟩ | ⟨_, htl⟩
                · exact False.elim (effSt_ne_effScope h hReg hStrEq)
                · exact .inl htl
              · exact .inr hFr
            activeScopeProp := by
              intro h hlkIn
              rcases hd.activeScopeProp h hlkIn with hExt | hFr
              · by_cases hEq : hReg = h
                · subst hEq
                  simp [EvalCtx.hasScopeFrame]
                · rcases LookupRow.extend_inv hExt with ⟨hStrEq, _⟩ | ⟨_, htl⟩
                  · exact False.elim (hEq (effScope_injective hStrEq.symm))
                  · exact .inl htl
              · simp [EvalCtx.hasScopeFrame, hFr]
            wrapTail := by
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hW hMap hsD hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope hW ?_ hsD hsubD hTyD
              intro l huL hmL
              simp only [rowCount, userEff_ne_effScope huL hReg, ↓reduceIte, Nat.zero_add]
              exact hMap l huL hmL
            replug := fun hext hb' =>
              .scopeFrame (hext.regs_sub _ hIn) hs (hd.replug hext hb')
            replugShift := fun hext hρ hb' =>
              .scopeFrame (hext.regs_sub _ hIn) hs (hd.replugShift hext hρ hb') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)

/-! ### Static Fiber & Region-Delimiter Linearity Corollaries -/

/-- Every `perform eff v` that leaves `ctx` with `n` handler frames still to skip (`mask`) is
    declared at least `n + 1` times in `ε`. -/
theorem plug_unhandled_in_row {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {ε : Row CoreTy} {τ : CoreTy}
    {n : Nat} (hNoCapture : ctx.free eff 0 = some n)
    (ht : HasType sig S Γ ε (ctx.plug (.perform eff v)) τ) :
    IsUserEff eff = true ∧ n < rowCount eff ε := by
  obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
  obtain ⟨hu, hlkIn, _, _⟩ := perform_inversion hd.focusTy
  exact ⟨hu, hd.unhandledProp eff 0 n hu hNoCapture hlkIn.rowCount_pos⟩

/-- **Linear Region Delimiter Theorem**: No `.control` effect (0-shot abort or multi-shot handler)
    can ever capture a delimited continuation across an active `.stFrame` or `.scopeFrame`! -/
theorem control_effect_never_crosses_region_frame {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {ε : Row CoreTy} {τ : CoreTy}
    (hMode : (sig eff).mode = .control)
    {n : Nat} (hNoCapture : ctx.free eff 0 = some n)
    (ht : HasType sig S Γ ε (ctx.plug (.perform eff v)) τ) :
    ctx.crossesRegionFrame = false := by
  cases hCr : ctx.crossesRegionFrame
  · rfl
  · obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨hu, hlkIn, _, _⟩ := perform_inversion hd.focusTy
    exact False.elim (hd.regionBarrier hCr eff 0 n hu hMode hNoCapture hlkIn.rowCount_pos)

theorem spawn_thunk_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {sc thunk : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.spawn sc thunk) τ) :
    ∃ h ε_th τ_val,
      SpawnSafeFor h sig ε_th ∧
      HasType sig S Γ ε thunk (.arrow .unit τ_val ε_th) ∧
      TyEquiv (.task h τ_val) τ := by
  generalize he : CoreExpr.spawn sc thunk = e at ht
  induction ht with
  | spawn _ hs _ _ hth =>
    injection he with e1 e2; subst e1; subst e2
    exact ⟨_, _, _, hs, hth, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨h, ε_th, τ_val, hs, hth, heq⟩ := ih he
    exact ⟨h, ε_th, τ_val, hs, .subEff hsub hth, heq⟩
  | conv hconv _ ih =>
    obtain ⟨h, ε_th, τ_val, hs, hth, heq⟩ := ih he
    exact ⟨h, ε_th, τ_val, hs, hth, .trans heq hconv⟩
  | _ => cases he

/-- **Spawn Fiber Linearity Theorem (`control_effect_never_crosses_spawn`)**:
    For any well-typed `spawn sc (.lam fiberBody)`, no unhandled `.control` effect (0-shot abort
    or multi-shot continuation capture) can **ever** occur inside the spawned fiber body `fiberBody`
    to cross the concurrent `spawn` fiber boundary! -/
theorem control_effect_never_crosses_spawn {sig : EffSig} {S : StoreCtx}
    {ε : Row CoreTy} {sc : CoreExpr} {ctx : EvalCtx} {eff : String} {v : CoreExpr} {τ : CoreTy}
    (hMode : (sig eff).mode = .control)
    {n : Nat} (hNoCapture : ctx.free eff 0 = some n)
    (ht : HasType sig S [] ε (.spawn sc (.lam (ctx.plug (.perform eff v)))) τ) :
    False := by
  obtain ⟨h, ε_th, τ_val, hs, hth, _⟩ := spawn_thunk_inversion ht
  obtain ⟨d₀, c₀, e₀, body, hLamEq, _, _, heqRow, hBodyTy⟩ := canonical_arrow (.lam _) hth
  injection hLamEq with hbEq; subst hbEq
  obtain ⟨hu, hltE0⟩ := plug_unhandled_in_row hNoCapture hBodyTy
  rw [heqRow.rowCount_eq eff, SpawnSafe.rowCount_control hs.toSpawnSafe hu hMode] at hltE0
  exact Nat.not_lt_zero _ hltE0

/-! ### Expression Subject Reduction (`preservation` & `steps_preservation`) -/

theorem preservation {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε e τ) (hs : Step e e') :
    HasType sig S [] ε e' τ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht generalizing e' with
  | unit | lit | int64Lit | floatLit | boolLit | strLit | lam _ | tyLam _ | rowLam _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ =>
    cases hs
  | var hlk => subst hΓ; cases hlk
  | subEff hsub _ ih => exact .subEff hsub (ih hs hΓ)
  | conv heq _ ih => exact .conv heq (ih hs hΓ)
  | add _ _ ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | addLit => exact .lit
    | addL hs₁ => exact .add (ih₁ hs₁ rfl) ‹_›
    | addR _ hs₂ => exact .add ‹_› (ih₂ hs₂ rfl)
  | ifElse hc htb heb ihc _ _ =>
    subst hΓ
    cases hs with
    | ifTrue => exact htb
    | ifFalse => exact heb
    | ifStep hsc => exact .ifElse (ihc hsc rfl) htb heb
  | pair h₁ h₂ ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | pairL hs₁ => exact .pair (ih₁ hs₁ rfl) h₂
    | pairR _ hs₂ => exact .pair h₁ (ih₂ hs₂ rfl)
  | fst hp ih =>
    subst hΓ
    cases hs with
    | fstPair hv₁ hv₂ =>
      obtain ⟨v₁, v₂, _, _, hEq, ht₁, _⟩ := canonical_pair (.pair hv₁ hv₂) hp
      injection hEq with e1 e2; subst e1; subst e2
      exact ht₁
    | fstStep hsp => exact .fst (ih hsp rfl)
  | snd hp ih =>
    subst hΓ
    cases hs with
    | sndPair hv₁ hv₂ =>
      obtain ⟨v₁, v₂, _, _, hEq, _, ht₂⟩ := canonical_pair (.pair hv₁ hv₂) hp
      injection hEq with e1 e2; subst e1; subst e2
      exact ht₂
    | sndStep hsp => exact .snd (ih hsp rfl)
  | app hsub hf ha ihf iha =>
    subst hΓ
    cases hs with
    | beta hv =>
      obtain ⟨d₀, c₀, e₀, body, hEq, hdEq, hcEq, heEq, hbody⟩ := canonical_arrow (.lam _) hf
      injection hEq with eb; subst eb
      have ha₀ : HasType _ _ [] _ _ d₀ := .conv (.symm hdEq) ha
      have hSubEff : RowSub e₀ _ := .trans (.equiv heEq) hsub
      exact .conv hcEq (subst0_typing hv ha₀ (.subEff hSubEff hbody))
    | appL hsf => exact .app hsub (ihf hsf rfl) ha
    | appR _ hsa => exact .app hsub hf (iha hsa rfl)
  | letIn hv hb ihv _ =>
    subst hΓ
    cases hs with
    | letVal hVal => exact subst0_typing hVal hv hb
    | letL hsv => exact .letIn (ihv hsv rfl) hb
  | tailBind hf hsub hv hb ihv _ =>
    subst hΓ
    cases hs with
    | tailBindVal hVal => exact subst0_typing hVal (.subEff hsub hv) hb
    | tailBindL hsv => exact .tailBind hf hsub (ihv hsv rfl) hb
  | @tyApp sig₀ S₀ _ ε₀ _ τ₀ τ_arg hwf hp ih =>
    subst hΓ
    cases hs with
    | @tyBeta bodyExpr =>
      obtain ⟨b₀, exprBody, hEq, hbEq, hbody⟩ := canonical_forallTy (.tyLam _) hp
      injection hEq with eb; subst eb
      have hWfSub : ∀ α, WfTy (renameStore (· + 1) id S₀).regs (singleSubstTy τ_arg α) = true := by
        intro n; cases n with
        | zero => exact hwf
        | succ _ => rfl
      have hInst := HasType.substTyRow (singleSubstTy τ_arg) Row.var hWfSub (fun _ => rfl) hbody
      rw [substSig_shiftTySig, substStore_shiftTy] at hInst
      exact .conv (hbEq.substTyRow (singleSubstTy τ_arg) Row.var) (.subEff (.empty ε₀) hInst)
    | tyAppStep hsp => exact .tyApp τ_arg hwf (ih hsp rfl)
  | @rowApp sig₀ S₀ _ ε₀ _ τ₀ r_arg hwf hp ih =>
    subst hΓ
    cases hs with
    | @rowBeta bodyExpr =>
      obtain ⟨b₀, exprBody, hEq, hbEq, hbody⟩ := canonical_forallRow (.rowLam _) hp
      injection hEq with eb; subst eb
      have hWfSub : ∀ rv, WfRow (renameStore id (· + 1) S₀).regs (singleSubstRow r_arg rv) = true := by
        intro n; cases n with
        | zero => exact hwf
        | succ _ => rfl
      have hInst := HasType.substTyRow CoreTy.tvar (singleSubstRow r_arg) (fun _ => rfl) hWfSub hbody
      rw [substSig_shiftRowSig, substStore_shiftRow] at hInst
      exact .conv (hbEq.substTyRow CoreTy.tvar (singleSubstRow r_arg)) (.subEff (.empty ε₀) hInst)
    | rowAppStep hsp => exact .rowApp r_arg hwf (ih hsp rfl)
  | recExtend hv hr ihv ihr =>
    subst hΓ
    cases hs with
    | recExtendVal hsv => exact .recExtend (ihv hsv rfl) hr
    | recExtendTail _ hsr => exact .recExtend hv (ihr hsr rfl)
  | recSelect hlk hr ihr =>
    subst hΓ
    cases hs with
    | recSelectHit hvVal hvRec =>
      rcases canonical_record (.recExtend hvVal hvRec) hr with ⟨hBad, _⟩ | ⟨l', val, recVal, t, tl, _, _, hEq, hre, htVal, _⟩
      · cases hBad
      · injection hEq with el ev _; subst el; subst ev
        have hlkExt : LookupRow _ (.extend _ t tl) _ := (RowEquiv.symm hre).lookup hlk
        cases hlkExt with
        | here => exact htVal
        | there hne _ => exact False.elim (hne rfl)
    | recSelectMiss hne hvVal hvRec =>
      rcases canonical_record (.recExtend hvVal hvRec) hr with ⟨hBad, _⟩ | ⟨l', val, recVal, t, tl, _, _, hEq, hre, _, htRec⟩
      · cases hBad
      · injection hEq with el _ er; subst el; subst er
        have hlkExt : LookupRow _ (.extend _ t tl) _ := (RowEquiv.symm hre).lookup hlk
        cases hlkExt with
        | here => exact False.elim (hne rfl)
        | there _ hlkTl => exact .recSelect hlkTl htRec
    | recSelectStep hsr => exact .recSelect hlk (ihr hsr rfl)
  | recRestrict hrem hr ihr =>
    subst hΓ
    cases hs with
    | recRestrictHit hvVal hvRec =>
      rcases canonical_record (.recExtend hvVal hvRec) hr with ⟨hBad, _⟩ | ⟨l', val, recVal, t, tl, _, _, hEq, hre, _, htRec⟩
      · cases hBad
      · injection hEq with el _ er; subst el; subst er
        obtain ⟨tl', hremExt, hreTail⟩ := (RowEquiv.symm hre).remove hrem
        cases hremExt with
        | here => exact .conv (.record hreTail.symm) htRec
        | there hne _ => exact False.elim (hne rfl)
    | recRestrictMiss hne hvVal hvRec =>
      rcases canonical_record (.recExtend hvVal hvRec) hr with ⟨hBad, _⟩ | ⟨l', val, recVal, t, tl, _, _, hEq, hre, htVal, htRec⟩
      · cases hBad
      · injection hEq with el ev er; subst el; subst ev; subst er
        obtain ⟨tl', hremExt, hreTail⟩ := (RowEquiv.symm hre).remove hrem
        cases hremExt with
        | here => exact False.elim (hne rfl)
        | there _ hremTl =>
          exact .conv (.record hreTail.symm) (.recExtend htVal (.recRestrict hremTl htRec))
    | recRestrictStep hsr => exact .recRestrict hrem (ihr hsr rfl)
  | inj hv ihv =>
    subst hΓ
    cases hs with
    | injStep hsv => exact .inj (ihv hsv rfl)
  | matchVar hscr hbr hrest ihs _ _ =>
    subst hΓ
    cases hs with
    | matchVarHit hv =>
      obtain ⟨l', val, t, tl, _, hEq, hre, htVal⟩ := canonical_variant (.inj hv) hscr
      injection hEq with el ev; subst el; subst ev
      obtain ⟨rfl, _⟩ := RowEquiv.same_head_inv hre
      exact subst0_typing hv htVal hbr
    | matchVarMiss hne hv =>
      obtain ⟨l', val, t, tl, _, hEq, hre, htVal⟩ := canonical_variant (.inj hv) hscr
      injection hEq with el ev; subst el; subst ev
      obtain ⟨r₀, hrem₀, hreTail⟩ := (RowEquiv.symm hre).remove .here
      cases hrem₀ with
      | here => exact False.elim (hne rfl)
      | there _ hremTl =>
        have htInj : HasType _ _ [] _ (.inj _ _) (.variant _) :=
          .conv (.variant (RowEquiv.symm hreTail)) (.inj htVal)
        exact subst0_typing (.inj hv) htInj hrest
    | matchVarStep hss => exact .matchVar (ihs hss rfl) hbr hrest
  | absurdVar hscr ihs =>
    subst hΓ
    cases hs with
    | absurdVarStep hss => exact .absurdVar (ihs hss rfl)
  | perform hu hlk _ iha =>
    subst hΓ
    cases hs with
    | performArg hsa => exact .perform hu hlk (iha hsa rfl)
  | @handle sig₀ S₀ _ ε₀ eff₀ _ retCl opCl τ_body τ₀ hu hm hb hret hop ihb _ _ =>
    subst hΓ
    cases hs with
    | handleRet hv =>
      exact .app (.refl ε₀) hret (value_any_eff hv hb)
    | handleStep hsb =>
      exact .handle hu hm (ihb hsb rfl) hret hop
    | @handlePerform _ ctx v _ _ hv hNoCap =>
      obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing hb
      obtain ⟨_, _, hargIn, hRetEq⟩ := perform_inversion hd.focusTy
      have hvTy : HasType sig₀ S₀ [] ε₀ v (sig₀ eff₀).paramTy := value_any_eff hv hargIn
      have hShiftedBody : HasType sig₀ S₀ [(sig₀ eff₀).retTy] (.extend eff₀ .unit ε₀)
          ((ctx.shift (· + 1)).plug (.var 0)) τ_body :=
        hd.replugShift (StoreExt.refl S₀)
          (fun _ _ hlk => by cases hlk)
          (fun ε' => .conv hRetEq (.var rfl))
      have hRetSh : HasType sig₀ S₀ [(sig₀ eff₀).retTy] ε₀ (rename (· + 1) retCl) (.arrow τ_body τ₀ ε₀) :=
        rename_typing hret (fun _ _ hlk => by cases hlk)
      have hOpSh : HasType sig₀ S₀ [(sig₀ eff₀).retTy] ε₀ (rename (· + 1) opCl)
          (.arrow (sig₀ eff₀).paramTy (.arrow (.arrow (sig₀ eff₀).retTy τ₀ ε₀) τ₀ ε₀) ε₀) :=
        rename_typing hop (fun _ _ hlk => by cases hlk)
      have hkTy : HasType sig₀ S₀ [] ε₀
          (.lam (.handle eff₀ ((ctx.shift (· + 1)).plug (.var 0)) (rename (· + 1) retCl) (rename (· + 1) opCl)))
          (.arrow (sig₀ eff₀).retTy τ₀ ε₀) :=
        .lam (.handle hu hm hShiftedBody hRetSh hOpSh)
      exact .app (.refl ε₀) (.app (.refl ε₀) hop hvTy) hkTy
  | @handleTail sig₀ S₀ _ ε₀ ε_cl eff₀ _ opCl τ₀ hu hm hf hsubCl hb hop ihb _ =>
    subst hΓ
    cases hs with
    | handleTailRet hv =>
      exact value_any_eff hv hb
    | handleTailStep hsb =>
      exact .handleTail hu hm hf hsubCl (ihb hsb rfl) hop
    | @handleTailPerform _ ctx v _ hv hNoCap =>
      obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing hb
      obtain ⟨_, _, hargIn, hRetEq⟩ := perform_inversion hd.focusTy
      have hvTy : HasType sig₀ S₀ [] ε_cl v (sig₀ eff₀).paramTy := value_any_eff hv hargIn
      have hResExpr : HasType sig₀ S₀ [] ε_cl (subst0 v opCl) (sig₀ eff₀).retTy :=
        subst0_typing hv hvTy hop
      have hShiftedBody : HasType sig₀ S₀ [(sig₀ eff₀).retTy] (.extend eff₀ .unit ε₀)
          ((ctx.shift (· + 1)).plug (.var 0)) τ₀ :=
        hd.replugShift (StoreExt.refl S₀)
          (fun _ _ hlk => by cases hlk)
          (fun ε' => .conv hRetEq (.var rfl))
      have hOpSh : HasType sig₀ S₀ [(sig₀ eff₀).paramTy, (sig₀ eff₀).retTy] ε_cl
          (rename (liftRen (· + 1)) opCl) (sig₀ eff₀).retTy :=
        rename_typing hop (fun i _ hlk => by cases i with | zero => exact hlk | succ n => cases hlk)
      exact .tailBind hf hsubCl hResExpr (.handleTail hu hm hf hsubCl hShiftedBody hOpSh)
  | mask hu hm hb ihb =>
    subst hΓ
    cases hs with
    | maskRet hv => exact value_any_eff hv hb
    | maskStep hsb => exact .mask hu hm (ihb hsb rfl)
  | runSt _ _ _ _ => cases hs
  | refNew hlk hst hinit ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | refNewL hs₁ => exact .refNew hlk (ih₁ hs₁ rfl) hinit
    | refNewR _ hs₂ => exact .refNew hlk hst (ih₂ hs₂ rfl)
  | refGet hlk hr ihr =>
    subst hΓ
    cases hs with
    | refGetStep hsr => exact .refGet hlk (ihr hsr rfl)
  | refSet hlk hr hval ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | refSetL hs₁ => exact .refSet hlk (ih₁ hs₁ rfl) hval
    | refSetR _ hs₂ => exact .refSet hlk hr (ih₂ hs₂ rfl)
  | stFrame hIn hsF _ ih =>
    subst hΓ
    cases hs with
    | stFrameStep hsb => exact .stFrame hIn hsF (ih hsb rfl)
  | asyncScope _ _ _ _ => cases hs
  | spawn hlk hsF hsub hsc hth ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | spawnL hs₁ => exact .spawn hlk hsF hsub (ih₁ hs₁ rfl) hth
    | spawnR _ hs₂ => exact .spawn hlk hsF hsub hsc (ih₂ hs₂ rfl)
  | awaitTask hlk htk ihtk =>
    subst hΓ
    cases hs with
    | awaitStep hstk => exact .awaitTask hlk (ihtk hstk rfl)
  | scopeFrame hIn hsF _ ih =>
    subst hΓ
    cases hs with
    | scopeFrameStep hsb => exact .scopeFrame hIn hsF (ih hsb rfl)

/-- Multi-step pure expression subject reduction. -/
theorem steps_preservation {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {e₁ e₂ : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε e₁ τ) (hsteps : Steps e₁ e₂) :
    HasType sig S [] ε e₂ τ := by
  induction hsteps with
  | refl => exact ht
  | head hs _ ih => exact ih (preservation ht hs)

/-! ### Expression Progress with Scoped Effects & Region Redex Decomposition (`progress_with_effects`) -/

theorem EvalCtx.free_comp (c₁ c₂ : EvalCtx) (eff : String) (k : Nat) :
    (c₁.comp c₂).free eff k = (c₂.free eff k).bind (c₁.free eff) := by
  induction c₁ with
  | hole =>
    cases h : c₂.free eff k <;> simp [EvalCtx.comp, EvalCtx.free, h]
  | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih | maskCtx _ _ ih =>
    cases h : c₂.free eff k <;> simp [EvalCtx.comp, EvalCtx.free, ih, h]
  | addL _ _ ih | addR _ _ _ ih | ifCtx _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tailBindL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refNewL _ _ ih | refNewR _ _ _ ih | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih
  | stFrameCtx _ _ ih | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.comp, EvalCtx.free, ih]

/-- Immediate region/concurrency redexes ready to execute a `ThreadStep` against a runtime `Config`. -/
inductive ActiveRegionRedex : CoreExpr → Prop where
  | runSt      (fnExpr : CoreExpr) : ActiveRegionRedex (.runSt fnExpr)
  | stFrame    (h : Nat) {v : CoreExpr} : IsValue v → ActiveRegionRedex (.stFrame h v)
  | refNew     (h : Nat) {v : CoreExpr} : IsValue v → ActiveRegionRedex (.refNew (.stToken h) v)
  | refGet     (h addr : Nat) : ActiveRegionRedex (.refGet (.refLoc h addr))
  | refSet     (h addr : Nat) {v : CoreExpr} : IsValue v → ActiveRegionRedex (.refSet (.refLoc h addr) v)
  | asyncScope (fnExpr : CoreExpr) : ActiveRegionRedex (.asyncScope fnExpr)
  | scopeFrame (h : Nat) {v : CoreExpr} : IsValue v → ActiveRegionRedex (.scopeFrame h v)
  | spawn      (h : Nat) {v : CoreExpr} : IsValue v → ActiveRegionRedex (.spawn (.scopeToken h) v)
  | awaitTask  (h tid : Nat) : ActiveRegionRedex (.awaitTask (.taskRef h tid))

/-- Expression-level progress classification under effect row `ε`:
    every closed well-typed expression is either:
    1. a value (`IsValue e`),
    2. takes a pure/handler small-step (`Step e e'`),
    3. performs an unhandled user algebraic effect `eff` declared in `ε` (`performActive`), or
    4. focuses an active `St<h>` / `AsyncScope<h>` region redex (`regionActive`). -/
inductive ProgressResult (ε : Row CoreTy) : CoreExpr → Prop where
  | val {e : CoreExpr} : IsValue e → ProgressResult ε e
  | step {e e' : CoreExpr} : Step e e' → ProgressResult ε e
  | performActive (eff : String) (v : CoreExpr) (ctx : EvalCtx) :
      IsValue v →
      IsUserEff eff = true →
      {n : Nat} → ctx.free eff 0 = some n →
      n < rowCount eff ε →
      ProgressResult ε (ctx.plug (.perform eff v))
  | regionActive (ctx : EvalCtx) (focus : CoreExpr) :
      ActiveRegionRedex focus →
      ProgressResult ε (ctx.plug focus)

private theorem ProgressResult.wrapNonVal {ε_sub ε : Row CoreTy} {sub : CoreExpr}
    (c : EvalCtx)
    (hNoH : ∀ eff k, c.free eff k = some k)
    (hMap : ∀ eff, IsUserEff eff = true → rowCount eff ε_sub ≤ rowCount eff ε)
    (hp : ProgressResult ε_sub sub)
    (hOnVal : IsValue sub → ProgressResult ε (c.plug sub)) :
    ProgressResult ε (c.plug sub) := by
  cases hp with
  | val hv => exact hOnVal hv
  | step hs => exact .step (c.plug_step hs)
  | @performActive eff v ctx hv hu n hnc hlt =>
    rw [← EvalCtx.comp_plug]
    refine .performActive eff v (c.comp ctx) hv hu (n := n) ?_ (Nat.lt_of_lt_of_le hlt (hMap eff hu))
    rw [EvalCtx.free_comp, hnc]
    exact hNoH eff n
  | regionActive ctx focus hRed =>
    rw [← EvalCtx.comp_plug]
    exact .regionActive (c.comp ctx) focus hRed

/-- **Expression Progress with Effects (`progress_with_effects`)**:
    Every closed well-typed expression `HasType sig S [] ε e τ` either is a value, takes a pure
    or delimited-handler `Step`, performs an unhandled user effect guaranteed to reside in `ε`,
    or focuses a well-formed region/concurrency redex (`ActiveRegionRedex`). -/
theorem progress_with_effects {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε e τ) :
    ProgressResult ε e := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | unit => exact .val .unit
  | lit => exact .val (.lit _)
  | int64Lit => exact .val (.int64Lit _)
  | floatLit => exact .val (.floatLit _)
  | boolLit => exact .val (.boolLit _)
  | strLit => exact .val (.strLit _)
  | var hlk => subst hΓ; cases hlk
  | lam _ => exact .val (.lam _)
  | tyLam _ => exact .val (.tyLam _)
  | rowLam _ => exact .val (.rowLam _)
  | recEmpty => exact .val .recEmpty
  | stToken _ => exact .val (.stToken _)
  | refLoc _ _ => exact .val (.refLoc _ _)
  | scopeToken _ => exact .val (.scopeToken _)
  | taskRef _ _ => exact .val (.taskRef _ _)
  | @add _ _ _ _ e₁ e₂ h₁ _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.addL .hole e₂) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.addR e₁ hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨n₁, rfl⟩ := canonical_int hv₁ h₁
    obtain ⟨n₂, rfl⟩ := canonical_int hv₂ ‹HasType _ _ [] _ e₂ .int›
    exact .step .addLit
  | @ifElse _ _ _ _ c tb eb _ hc _ _ ihc _ _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.ifCtx .hole tb eb) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihc rfl) (fun hvc => ?_)
    obtain ⟨b, rfl⟩ := canonical_bool hvc hc
    cases b
    · exact .step .ifFalse
    · exact .step .ifTrue
  | @pair _ _ _ _ e₁ e₂ _ _ _ _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.pairL .hole e₂) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.pairR e₁ hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    exact .val (.pair hv₁ hv₂)
  | fst hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.fstCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, _, hv₁, hv₂, rfl, _, _⟩ := canonical_pair hvp hp
    exact .step (.fstPair hv₁ hv₂)
  | snd hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.sndCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, _, hv₁, hv₂, rfl, _, _⟩ := canonical_pair hvp hp
    exact .step (.sndPair hv₁ hv₂)
  | @app _ _ _ _ _ _ _ f a _ hf _ ihf iha =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.appL .hole a) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihf rfl) (fun hvf => ?_)
    refine ProgressResult.wrapNonVal (.appR f hvf .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (iha rfl) (fun hva => ?_)
    obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := canonical_arrow hvf hf
    exact .step (.beta hva)
  | @letIn _ _ _ _ v b _ _ _ _ ihv _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.letL .hole b) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihv rfl) (fun hvv => ?_)
    exact .step (.letVal hvv)
  | @tailBind _ _ _ _ _ v b _ _ _ hsub _ _ ihv _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.tailBindL .hole b) (fun _ _ => rfl)
      (fun _ hu => hsub.rowCount_le hu) (ihv rfl) (fun hvv => ?_)
    exact .step (.tailBindVal hvv)
  | tyApp _ _ hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.tyAppCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, body, rfl, _, _⟩ := canonical_forallTy hvp hp
    exact .step .tyBeta
  | rowApp _ _ hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.rowAppCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, body, rfl, _, _⟩ := canonical_forallRow hvp hp
    exact .step .rowBeta
  | @recExtend _ _ _ _ l val recExpr _ _ _ _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recExtendVal l .hole recExpr) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.recExtendTail l val hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    exact .val (.recExtend hv₁ hv₂)
  | @recSelect _ _ _ _ recExpr l _ _ hlk hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recSelectCtx .hole l) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihr rfl) (fun hvr => ?_)
    rcases canonical_record hvr hr with ⟨rfl, hreEmpty⟩ | ⟨l', val, recTail, _, _, hvVal, hvTail, rfl, _, _, _⟩
    · cases (RowEquiv.symm hreEmpty).lookup hlk
    · by_cases hEq : l = l'
      · subst hEq; exact .step (.recSelectHit hvVal hvTail)
      · exact .step (.recSelectMiss hEq hvVal hvTail)
  | @recRestrict _ _ _ _ recExpr l _ _ _ hrem hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recRestrictCtx .hole l) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihr rfl) (fun hvr => ?_)
    rcases canonical_record hvr hr with ⟨rfl, hreEmpty⟩ | ⟨l', val, recTail, _, _, hvVal, hvTail, rfl, _, _, _⟩
    · obtain ⟨_, hremEmpty, _⟩ := (RowEquiv.symm hreEmpty).remove hrem
      cases hremEmpty
    · by_cases hEq : l = l'
      · subst hEq; exact .step (.recRestrictHit hvVal hvTail)
      · exact .step (.recRestrictMiss hEq hvVal hvTail)
  | @inj _ _ _ _ l val _ _ _ ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.injCtx l .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih rfl) (fun hvv => ?_)
    exact .val (.inj hvv)
  | @matchVar _ _ _ _ scr l br rest _ _ _ hscr _ _ ihs _ _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.matchVarCtx .hole l br rest) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihs rfl) (fun hvs => ?_)
    obtain ⟨l', val, _, _, hvVal, rfl, _, _⟩ := canonical_variant hvs hscr
    by_cases hEq : l' = l
    · subst hEq; exact .step (.matchVarHit hvVal)
    · exact .step (.matchVarMiss hEq hvVal)
  | absurdVar hscr ihs =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.absurdVarCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihs rfl) (fun hvs => ?_)
    obtain ⟨_, _, _, _, _, _, hre, _⟩ := canonical_variant hvs hscr
    exact False.elim (RowEquiv.not_empty_extend hre)
  | @perform _ _ _ _ eff arg hu hlk _ iha =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.performArg eff .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (iha rfl) (fun hva => ?_)
    exact .performActive eff arg .hole hva hu rfl hlk.rowCount_pos
  | @handle _ _ _ ε₀ eff₀ body retCl opCl _ _ hu _ _ _ _ ihb _ _ =>
    subst hΓ
    cases ihb rfl with
    | val hvb => exact .step (.handleRet hvb)
    | step hsb => exact .step (.handleStep hsb)
    | @performActive eff v ctx hvv huEff n hnc hlt =>
      by_cases hEq : eff₀ = eff
      · subst hEq
        cases n with
        | zero => exact .step (.handlePerform hvv hnc)
        | succ m =>
          refine .performActive eff₀ v (.handleCtx eff₀ ctx retCl opCl) hvv huEff (n := m) ?_ ?_
          · simp [EvalCtx.free, hnc, handlerDepth]
          · simp only [rowCount, ↓reduceIte] at hlt
            omega
      · have hne : eff ≠ eff₀ := fun h' => hEq h'.symm
        refine .performActive eff v (.handleCtx eff₀ ctx retCl opCl) hvv huEff (n := n) ?_ ?_
        · have hb : (eff₀ == eff) = false := by simpa using hEq
          simp [EvalCtx.free, hnc, hb, handlerDepth_false]
        · simp only [rowCount, hne, ↓reduceIte, Nat.zero_add] at hlt
          exact hlt
    | regionActive ctx focus hRed =>
      exact .regionActive (.handleCtx eff₀ ctx retCl opCl) focus hRed
  | @handleTail _ _ _ ε₀ _ eff₀ body opCl _ hu _ _ _ _ _ ihb _ =>
    subst hΓ
    cases ihb rfl with
    | val hvb => exact .step (.handleTailRet hvb)
    | step hsb => exact .step (.handleTailStep hsb)
    | @performActive eff v ctx hvv huEff n hnc hlt =>
      by_cases hEq : eff₀ = eff
      · subst hEq
        cases n with
        | zero => exact .step (.handleTailPerform hvv hnc)
        | succ m =>
          refine .performActive eff₀ v (.handleTailCtx eff₀ ctx opCl) hvv huEff (n := m) ?_ ?_
          · simp [EvalCtx.free, hnc, handlerDepth]
          · simp only [rowCount, ↓reduceIte] at hlt
            omega
      · have hne : eff ≠ eff₀ := fun h' => hEq h'.symm
        refine .performActive eff v (.handleTailCtx eff₀ ctx opCl) hvv huEff (n := n) ?_ ?_
        · have hb : (eff₀ == eff) = false := by simpa using hEq
          simp [EvalCtx.free, hnc, hb, handlerDepth_false]
        · simp only [rowCount, hne, ↓reduceIte, Nat.zero_add] at hlt
          exact hlt
    | regionActive ctx focus hRed =>
      exact .regionActive (.handleTailCtx eff₀ ctx opCl) focus hRed
  | @mask _ _ _ ε₀ eff₀ body _ hu _ _ ihb =>
    subst hΓ
    cases ihb rfl with
    | val hvb => exact .step (.maskRet hvb)
    | step hsb => exact .step (.maskStep hsb)
    | @performActive eff v ctx hvv huEff n hnc hlt =>
      refine .performActive eff v (.maskCtx eff₀ ctx) hvv huEff
        (n := if eff₀ == eff then n + 1 else n) ?_ ?_
      · simp [EvalCtx.free, hnc]
      · by_cases hEq : eff₀ = eff
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, rowCount]
          omega
        · have hne : eff ≠ eff₀ := fun h' => hEq h'.symm
          have hb : (eff₀ == eff) = false := by simpa using hEq
          simp only [hb, Bool.false_eq_true, ↓reduceIte, rowCount, hne, Nat.zero_add]
          exact hlt
    | regionActive ctx focus hRed =>
      exact .regionActive (.maskCtx eff₀ ctx) focus hRed
  | @runSt _ _ _ _ fnExpr _ _ _ _ _ _ =>
    exact .regionActive .hole (.runSt fnExpr) (.runSt fnExpr)
  | @refNew _ _ _ _ h st init _ _ hst _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refNewL .hole init) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.refNewR st hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨rfl, _⟩ := canonical_stCap hv₁ hst
    exact .regionActive .hole (.refNew (.stToken h) init) (.refNew h hv₂)
  | @refGet _ _ _ _ h r _ _ hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refGetCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihr rfl) (fun hvr => ?_)
    obtain ⟨addr, _, rfl, _, _, _⟩ := canonical_ref hvr hr
    exact .regionActive .hole (.refGet (.refLoc h addr)) (.refGet h addr)
  | @refSet _ _ _ _ h r val _ _ hr _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refSetL .hole val) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.refSetR r hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨addr, _, rfl, _, _, _⟩ := canonical_ref hv₁ hr
    exact .regionActive .hole (.refSet (.refLoc h addr) val) (.refSet h addr hv₂)
  | @stFrame _ _ _ _ h _ _ _ _ _ ihb =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.stFrameCtx h .hole) (fun _ _ => rfl)
      (fun eff huEff => by
        simp only [rowCount, userEff_ne_effSt huEff h, ↓reduceIte, Nat.zero_add]
        exact Nat.le_refl _)
      (ihb rfl) (fun hvb => ?_)
    exact .regionActive .hole (.stFrame h _) (.stFrame h hvb)
  | @asyncScope _ _ _ _ fnExpr _ _ _ _ _ _ =>
    exact .regionActive .hole (.asyncScope fnExpr) (.asyncScope fnExpr)
  | @spawn _ _ _ _ _ h sc thunk _ _ _ _ hsc _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.spawnL .hole thunk) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.spawnR sc hv₁ .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨rfl, _⟩ := canonical_scope hv₁ hsc
    exact .regionActive .hole (.spawn (.scopeToken h) thunk) (.spawn h hv₂)
  | @awaitTask _ _ _ _ h tk _ _ htk ihtk =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.awaitCtx .hole) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (ihtk rfl) (fun hvtk => ?_)
    obtain ⟨tid, _, rfl, _, _, _⟩ := canonical_task hvtk htk
    exact .regionActive .hole (.awaitTask (.taskRef h tid)) (.awaitTask h tid)
  | @scopeFrame _ _ _ _ h _ _ _ _ _ ihb =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.scopeFrameCtx h .hole) (fun _ _ => rfl)
      (fun eff huEff => by
        simp only [rowCount, userEff_ne_effScope huEff h, ↓reduceIte, Nat.zero_add]
        exact Nat.le_refl _)
      (ihb rfl) (fun hvb => ?_)
    exact .regionActive .hole (.scopeFrame h _) (.scopeFrame h hvb)
  | subEff hsub _ ih =>
    cases ih hΓ with
    | val hv => exact .val hv
    | step hs => exact .step hs
    | performActive eff v ctx hv hu hnc hlt =>
      exact .performActive eff v ctx hv hu hnc (Nat.lt_of_lt_of_le hlt (hsub.rowCount_le hu))
    | regionActive ctx focus hRed =>
      exact .regionActive ctx focus hRed
  | conv _ _ ih =>
    exact ih hΓ

/-- A closed program typed under `/ {}` (`.empty`) can **never** perform an unhandled user effect! -/
theorem pure_no_unhandled_perform {sig : EffSig} {S : StoreCtx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {τ : CoreTy}
    {n : Nat} (hNoCapture : ctx.free eff 0 = some n)
    (ht : HasType sig S [] .empty (ctx.plug (.perform eff v)) τ) :
    False := by
  obtain ⟨_, hlt⟩ := plug_unhandled_in_row hNoCapture ht
  exact Nat.not_lt_zero _ hlt


end Rowa.Soundness
