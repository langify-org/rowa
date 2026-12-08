import Typing

namespace Rowa.Soundness

/-! ## 7. Unified Evaluation-Context Decomposition, Fiber Linearity & Subject Reduction -/

/-- Whether `ctx` encloses an active `.stFrameCtx h _` for region `h`. -/
def EvalCtx.hasStFrame (target : Nat) : EvalCtx → Bool
  | .hole                      => false
  | .addL c _                  => c.hasStFrame target
  | .addR _ _ c                => c.hasStFrame target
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

theorem FiberHandlerSafe.rowSub_target {sig : EffSig} {r ε_src ε_tgt : Row CoreTy}
    (hf : FiberHandlerSafe sig r)
    (hsub : RowSub r ε_src)
    (hMap : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      LookupRow l ε_src .unit → LookupRow l ε_tgt .unit) :
    RowSub r ε_tgt := by
  induction hf with
  | empty => exact .empty ε_tgt
  | @extend l tl hu hm htl ih =>
    have hLkSrc : LookupRow l ε_src .unit := hsub.lookup .here
    have hLkTgt : LookupRow l ε_tgt .unit := hMap l hu hm hLkSrc
    have hStep : RowSub tl (.extend l .unit tl) := by
      have hStep0 := RowSub.step_wfEffRow l htl.rowClosed htl.wfEffRow
      rwa [effPayload_user hu] at hStep0
    exact .trans (.lift (ih (.trans hStep hsub))) (.drop_dup hLkTgt)

theorem SpawnSafeFor.rowSub_target {h : Nat} {sig : EffSig} {r ε_src ε_tgt : Row CoreTy}
    (hs : SpawnSafeFor h sig r)
    (hsub : RowSub r ε_src)
    (hScopeTgt : LookupRow (effScope h) ε_tgt (.region h))
    (hMap : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
      LookupRow l ε_src .unit → LookupRow l ε_tgt .unit) :
    RowSub r ε_tgt := by
  induction hs with
  | empty => exact .empty ε_tgt
  | @extendUser l tl hu hm htl ih =>
    have hLkSrc : LookupRow l ε_src .unit := hsub.lookup .here
    have hLkTgt : LookupRow l ε_tgt .unit := hMap l hu hm hLkSrc
    have hStep : RowSub tl (.extend l .unit tl) := by
      have hStep0 := RowSub.step_wfEffRow l htl.rowClosed htl.wfEffRow
      rwa [effPayload_user hu] at hStep0
    exact .trans (.lift (ih (.trans hStep hsub))) (.drop_dup hLkTgt)
  | @extendScope tl htl ih =>
    have hStep : RowSub tl (.extend (effScope h) (.region h) tl) := by
      have hStep0 := RowSub.step_wfEffRow (effScope h) htl.rowClosed htl.wfEffRow
      rwa [effPayload_effScope h] at hStep0
    exact .trans (.lift (ih (.trans hStep hsub))) (.drop_dup hScopeTgt)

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
    ∀ eff, IsUserEff eff = true → ctx.handles eff = false →
      LookupRow eff ε_in .unit → LookupRow eff ε_out .unit
  regionBarrier :
    ctx.crossesRegionFrame = true →
      ∀ eff, IsUserEff eff = true → (sig eff).mode = .control →
        ctx.handles eff = false →
        ¬ LookupRow eff ε_in .unit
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
      (∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
        LookupRow l ε_out .unit → LookupRow l ε_tgt .unit) →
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
      unhandledProp := fun eff hu hnc hlk => hsub.lookup (hd.unhandledProp eff hu hnc hlk)
      regionBarrier := hd.regionBarrier
      activeStProp := fun h hlk =>
        match hd.activeStProp h hlk with
        | .inl hOut => .inl (hsub.lookup hOut)
        | .inr hFr => .inr hFr
      activeScopeProp := fun h hlk =>
        match hd.activeScopeProp h hlk with
        | .inl hOut => .inl (hsub.lookup hOut)
        | .inr hFr => .inr hFr
      wrapTail := fun h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hs hsubD hTyD =>
        hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope
          (fun l hu hm hlk1 => hMap l hu hm (hsub.lookup hlk1)) hs hsubD hTyD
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
        unhandledProp := fun _ _ _ hlk => hlk
        regionBarrier := fun hCr => by cases hCr
        activeStProp := fun _ hlk => .inl hlk
        activeScopeProp := fun _ hlk => .inl hlk
        wrapTail := fun _ _ _ _ _ _ _ _ hScope hMap hs hsubD hTyD =>
          .subEff (SpawnSafeFor.rowSub_target hs hsubD hScope hMap) hTyD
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
            unhandledProp := fun eff hu hnc hlk => hsub.lookup (hd.unhandledProp eff hu hnc hlk)
            regionBarrier := fun _ eff huEff hMode hnc hlkIn =>
              SpawnSafe.not_control_lookup hf.toSpawnSafe huEff hMode (hd.unhandledProp eff huEff hnc hlkIn)
            activeStProp := fun h hlk =>
              match hd.activeStProp h hlk with
              | .inl hOut => .inl (hsub.lookup hOut)
              | .inr hFr => .inr hFr
            activeScopeProp := fun h hlk =>
              match hd.activeScopeProp h hlk with
              | .inl hOut => .inl (hsub.lookup hOut)
              | .inr hFr => .inr hFr
            wrapTail := fun h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hs hsubD hTyD =>
              hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope
                (fun l hu hm hlk1 => hMap l hu hm (hsub.lookup hlk1)) hs hsubD hTyD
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
              intro eff huEff hnc hlkIn
              simp only [EvalCtx.handles, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc.2 hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (hnc.1 hEq.symm)
              · exact htl
            regionBarrier := by
              intro hCr eff huEff hMode hnc
              simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hnc
              exact hd.regionBarrier hCr eff huEff hMode hnc.2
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
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hs hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope ?_ hs hsubD hTyD
              intro l huL hmL hlkExt
              rcases LookupRow.extend_inv hlkExt with ⟨rfl, _⟩ | ⟨_, htl⟩
              · rw [hm] at hmL; cases hmL
              · exact hMap l huL hmL htl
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
              intro eff huEff hnc hlkIn
              simp only [EvalCtx.handles, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc.2 hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (hnc.1 hEq.symm)
              · exact htl
            regionBarrier := by
              intro hCr eff huEff hMode hnc
              simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hnc
              exact hd.regionBarrier hCr eff huEff hMode hnc.2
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
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hs hsubD hTyD
              subst hΓ
              have hScopeInner : LookupRow (effScope h) (.extend hEff CoreTy.unit ε_tgt) (CoreTy.region h) :=
                .there (Ne.symm (userEff_ne_effScope hu h)) hScope
              have hMapInner : ∀ l, IsUserEff l = true → (sig l).mode = EffMode.oneShotTail →
                  LookupRow l (.extend hEff CoreTy.unit ε_body) CoreTy.unit →
                  LookupRow l (.extend hEff CoreTy.unit ε_tgt) CoreTy.unit := by
                intro l huL hmL hlkExt
                by_cases hEq : l = hEff
                · subst hEq; exact .here
                · rcases LookupRow.extend_inv hlkExt with ⟨hEq', _⟩ | ⟨_, htl⟩
                  · exact False.elim (hEq hEq')
                  · exact .there hEq (hMap l huL hmL htl)
              have hWrappedBody := hd.wrapTail h (.extend hEff CoreTy.unit ε_tgt) ε_d S' d τ_d rfl hext hScopeInner hMapInner hs hsubD hTyD
              have hSubClTgt : RowSub ε_cl ε_tgt := FiberHandlerSafe.rowSub_target hf hsubCl hMap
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
              intro eff huEff hnc hlkIn
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (userEff_ne_effSt huEff hReg hEq)
              · exact htl
            regionBarrier := by
              intro _ eff huEff hMode hnc hlkIn
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact userEff_ne_effSt huEff hReg hEq
              · exact SpawnSafe.not_control_lookup hs huEff hMode htl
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
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hsD hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope ?_ hsD hsubD hTyD
              intro l huL hmL hlkExt
              rcases LookupRow.extend_inv hlkExt with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (userEff_ne_effSt huL hReg hEq)
              · exact hMap l huL hmL htl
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
              intro eff huEff hnc hlkIn
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (userEff_ne_effScope huEff hReg hEq)
              · exact htl
            regionBarrier := by
              intro _ eff huEff hMode hnc hlkIn
              rcases LookupRow.extend_inv (hd.unhandledProp eff huEff hnc hlkIn) with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact userEff_ne_effScope huEff hReg hEq
              · exact SpawnSafe.not_control_lookup hs huEff hMode htl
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
              intro h ε_tgt ε_d S' d τ_d hΓ hext hScope hMap hsD hsubD hTyD
              refine hd.wrapTail h ε_tgt ε_d S' d τ_d hΓ hext hScope ?_ hsD hsubD hTyD
              intro l huL hmL hlkExt
              rcases LookupRow.extend_inv hlkExt with ⟨hEq, _⟩ | ⟨_, htl⟩
              · exact False.elim (userEff_ne_effScope huL hReg hEq)
              · exact hMap l huL hmL htl
            replug := fun hext hb' =>
              .scopeFrame (hext.regs_sub _ hIn) hs (hd.replug hext hb')
            replugShift := fun hext hρ hb' =>
              .scopeFrame (hext.regs_sub _ hIn) hs (hd.replugShift hext hρ hb') }⟩
      | subEff hsub _ ihS => exact CtxDecomp.weakenOuter hsub (.refl _) (ihS hSig hS hFull)
      | conv heq _ ihS => exact CtxDecomp.weakenOuter (.refl _) heq (ihS hSig hS hFull)
      | _ => cases hFull
    exact hAux ht rfl rfl rfl (fun h => ih h)

/-! ### Static Fiber & Region-Delimiter Linearity Corollaries -/

/-- Every unhandled `perform eff v` inside `ctx.plug (.perform eff v)` must be declared in `ε`. -/
theorem plug_unhandled_in_row {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {ε : Row CoreTy} {τ : CoreTy}
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig S Γ ε (ctx.plug (.perform eff v)) τ) :
    IsUserEff eff = true ∧ LookupRow eff ε .unit := by
  obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
  obtain ⟨hu, hlkIn, _, _⟩ := perform_inversion hd.focusTy
  exact ⟨hu, hd.unhandledProp eff hu hNoCapture hlkIn⟩

/-- **Linear Region Delimiter Theorem**: No `.control` effect (0-shot abort or multi-shot handler)
    can ever capture a delimited continuation across an active `.stFrame` or `.scopeFrame`! -/
theorem control_effect_never_crosses_region_frame {sig : EffSig} {S : StoreCtx} {Γ : Ctx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {ε : Row CoreTy} {τ : CoreTy}
    (hMode : (sig eff).mode = .control)
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig S Γ ε (ctx.plug (.perform eff v)) τ) :
    ctx.crossesRegionFrame = false := by
  cases hCr : ctx.crossesRegionFrame
  · rfl
  · obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨hu, hlkIn, _, _⟩ := perform_inversion hd.focusTy
    exact False.elim (hd.regionBarrier hCr eff hu hMode hNoCapture hlkIn)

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
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig S [] ε (.spawn sc (.lam (ctx.plug (.perform eff v)))) τ) :
    False := by
  obtain ⟨h, ε_th, τ_val, hs, hth, _⟩ := spawn_thunk_inversion ht
  obtain ⟨d₀, c₀, e₀, body, hLamEq, _, _, heqRow, hBodyTy⟩ := canonical_arrow (.lam _) hth
  injection hLamEq with hbEq; subst hbEq
  obtain ⟨hu, hlkE0⟩ := plug_unhandled_in_row hNoCapture hBodyTy
  have hlkTh : LookupRow eff ε_th .unit := heqRow.lookup hlkE0
  exact SpawnSafe.not_control_lookup hs.toSpawnSafe hu hMode hlkTh

/-! ### Expression Subject Reduction (`preservation` & `steps_preservation`) -/

theorem preservation {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε e τ) (hs : Step e e') :
    HasType sig S [] ε e' τ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht generalizing e' with
  | unit | lit | boolLit | lam _ | tyLam _ | rowLam _ | recEmpty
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

theorem EvalCtx.handles_comp (c₁ c₂ : EvalCtx) (eff : String) :
    (c₁.comp c₂).handles eff = (c₁.handles eff || c₂.handles eff) := by
  induction c₁ with
  | hole =>
    simp [EvalCtx.comp, EvalCtx.handles]
  | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih =>
    simp [EvalCtx.comp, EvalCtx.handles, ih, Bool.or_assoc]
  | addL _ _ ih | addR _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tailBindL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refNewL _ _ ih | refNewR _ _ _ ih | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih
  | stFrameCtx _ _ ih | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.comp, EvalCtx.handles, ih]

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
      ctx.handles eff = false →
      LookupRow eff ε .unit →
      ProgressResult ε (ctx.plug (.perform eff v))
  | regionActive (ctx : EvalCtx) (focus : CoreExpr) :
      ActiveRegionRedex focus →
      ProgressResult ε (ctx.plug focus)

private theorem ProgressResult.wrapNonVal {ε_sub ε : Row CoreTy} {sub : CoreExpr}
    (c : EvalCtx)
    (hNoH : ∀ eff, c.handles eff = false)
    (hMap : ∀ eff, IsUserEff eff = true → LookupRow eff ε_sub .unit → LookupRow eff ε .unit)
    (hp : ProgressResult ε_sub sub)
    (hOnVal : IsValue sub → ProgressResult ε (c.plug sub)) :
    ProgressResult ε (c.plug sub) := by
  cases hp with
  | val hv => exact hOnVal hv
  | step hs => exact .step (c.plug_step hs)
  | performActive eff v ctx hv hu hnc hlk =>
    rw [← EvalCtx.comp_plug]
    refine .performActive eff v (c.comp ctx) hv hu ?_ (hMap eff hu hlk)
    rw [EvalCtx.handles_comp, hNoH eff, Bool.false_or]
    exact hnc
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
  | boolLit => exact .val (.boolLit _)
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
    refine ProgressResult.wrapNonVal (.addL .hole e₂) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.addR e₁ hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨n₁, rfl⟩ := canonical_int hv₁ h₁
    obtain ⟨n₂, rfl⟩ := canonical_int hv₂ ‹HasType _ _ [] _ e₂ .int›
    exact .step .addLit
  | @pair _ _ _ _ e₁ e₂ _ _ _ _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.pairL .hole e₂) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.pairR e₁ hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    exact .val (.pair hv₁ hv₂)
  | fst hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.fstCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, _, hv₁, hv₂, rfl, _, _⟩ := canonical_pair hvp hp
    exact .step (.fstPair hv₁ hv₂)
  | snd hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.sndCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, _, hv₁, hv₂, rfl, _, _⟩ := canonical_pair hvp hp
    exact .step (.sndPair hv₁ hv₂)
  | @app _ _ _ _ _ _ _ f a _ hf _ ihf iha =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.appL .hole a) (fun _ => rfl) (fun _ _ h => h) (ihf rfl) (fun hvf => ?_)
    refine ProgressResult.wrapNonVal (.appR f hvf .hole) (fun _ => rfl) (fun _ _ h => h) (iha rfl) (fun hva => ?_)
    obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := canonical_arrow hvf hf
    exact .step (.beta hva)
  | @letIn _ _ _ _ v b _ _ _ _ ihv _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.letL .hole b) (fun _ => rfl) (fun _ _ h => h) (ihv rfl) (fun hvv => ?_)
    exact .step (.letVal hvv)
  | @tailBind _ _ _ _ _ v b _ _ _ hsub _ _ ihv _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.tailBindL .hole b) (fun _ => rfl)
      (fun _ _ hlk => hsub.lookup hlk) (ihv rfl) (fun hvv => ?_)
    exact .step (.tailBindVal hvv)
  | tyApp _ _ hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.tyAppCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, body, rfl, _, _⟩ := canonical_forallTy hvp hp
    exact .step .tyBeta
  | rowApp _ _ hp ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.rowAppCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ih rfl) (fun hvp => ?_)
    obtain ⟨_, body, rfl, _, _⟩ := canonical_forallRow hvp hp
    exact .step .rowBeta
  | @recExtend _ _ _ _ l val recExpr _ _ _ _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recExtendVal l .hole recExpr) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.recExtendTail l val hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    exact .val (.recExtend hv₁ hv₂)
  | @recSelect _ _ _ _ recExpr l _ _ hlk hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recSelectCtx .hole l) (fun _ => rfl) (fun _ _ h => h) (ihr rfl) (fun hvr => ?_)
    rcases canonical_record hvr hr with ⟨rfl, hreEmpty⟩ | ⟨l', val, recTail, _, _, hvVal, hvTail, rfl, _, _, _⟩
    · cases (RowEquiv.symm hreEmpty).lookup hlk
    · by_cases hEq : l = l'
      · subst hEq; exact .step (.recSelectHit hvVal hvTail)
      · exact .step (.recSelectMiss hEq hvVal hvTail)
  | @recRestrict _ _ _ _ recExpr l _ _ _ hrem hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.recRestrictCtx .hole l) (fun _ => rfl) (fun _ _ h => h) (ihr rfl) (fun hvr => ?_)
    rcases canonical_record hvr hr with ⟨rfl, hreEmpty⟩ | ⟨l', val, recTail, _, _, hvVal, hvTail, rfl, _, _, _⟩
    · obtain ⟨_, hremEmpty, _⟩ := (RowEquiv.symm hreEmpty).remove hrem
      cases hremEmpty
    · by_cases hEq : l = l'
      · subst hEq; exact .step (.recRestrictHit hvVal hvTail)
      · exact .step (.recRestrictMiss hEq hvVal hvTail)
  | @inj _ _ _ _ l val _ _ _ ih =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.injCtx l .hole) (fun _ => rfl) (fun _ _ h => h) (ih rfl) (fun hvv => ?_)
    exact .val (.inj hvv)
  | @matchVar _ _ _ _ scr l br rest _ _ _ hscr _ _ ihs _ _ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.matchVarCtx .hole l br rest) (fun _ => rfl) (fun _ _ h => h) (ihs rfl) (fun hvs => ?_)
    obtain ⟨l', val, _, _, hvVal, rfl, _, _⟩ := canonical_variant hvs hscr
    by_cases hEq : l' = l
    · subst hEq; exact .step (.matchVarHit hvVal)
    · exact .step (.matchVarMiss hEq hvVal)
  | absurdVar hscr ihs =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.absurdVarCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ihs rfl) (fun hvs => ?_)
    obtain ⟨_, _, _, _, _, _, hre, _⟩ := canonical_variant hvs hscr
    exact False.elim (RowEquiv.not_empty_extend hre)
  | @perform _ _ _ _ eff arg hu hlk _ iha =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.performArg eff .hole) (fun _ => rfl) (fun _ _ h => h) (iha rfl) (fun hva => ?_)
    exact .performActive eff arg .hole hva hu rfl hlk
  | @handle _ _ _ ε₀ eff₀ body retCl opCl _ _ hu _ _ _ _ ihb _ _ =>
    subst hΓ
    cases ihb rfl with
    | val hvb => exact .step (.handleRet hvb)
    | step hsb => exact .step (.handleStep hsb)
    | performActive eff v ctx hvv huEff hnc hlkExt =>
      by_cases hEq : eff₀ = eff
      · subst hEq
        exact .step (.handlePerform hvv hnc)
      · rcases LookupRow.extend_inv hlkExt with ⟨hEq', _⟩ | ⟨_, hlkTl⟩
        · exact False.elim (hEq hEq'.symm)
        · refine .performActive eff v (.handleCtx eff₀ ctx retCl opCl) hvv huEff ?_ hlkTl
          simp [EvalCtx.handles, hEq, hnc]
    | regionActive ctx focus hRed =>
      exact .regionActive (.handleCtx eff₀ ctx retCl opCl) focus hRed
  | @handleTail _ _ _ ε₀ _ eff₀ body opCl _ hu _ _ _ _ _ ihb _ =>
    subst hΓ
    cases ihb rfl with
    | val hvb => exact .step (.handleTailRet hvb)
    | step hsb => exact .step (.handleTailStep hsb)
    | performActive eff v ctx hvv huEff hnc hlkExt =>
      by_cases hEq : eff₀ = eff
      · subst hEq
        exact .step (.handleTailPerform hvv hnc)
      · rcases LookupRow.extend_inv hlkExt with ⟨hEq', _⟩ | ⟨_, hlkTl⟩
        · exact False.elim (hEq hEq'.symm)
        · refine .performActive eff v (.handleTailCtx eff₀ ctx opCl) hvv huEff ?_ hlkTl
          simp [EvalCtx.handles, hEq, hnc]
    | regionActive ctx focus hRed =>
      exact .regionActive (.handleTailCtx eff₀ ctx opCl) focus hRed
  | @runSt _ _ _ _ fnExpr _ _ _ _ _ _ =>
    exact .regionActive .hole (.runSt fnExpr) (.runSt fnExpr)
  | @refNew _ _ _ _ h st init _ _ hst _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refNewL .hole init) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.refNewR st hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨rfl, _⟩ := canonical_stCap hv₁ hst
    exact .regionActive .hole (.refNew (.stToken h) init) (.refNew h hv₂)
  | @refGet _ _ _ _ h r _ _ hr ihr =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refGetCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ihr rfl) (fun hvr => ?_)
    obtain ⟨addr, _, rfl, _, _, _⟩ := canonical_ref hvr hr
    exact .regionActive .hole (.refGet (.refLoc h addr)) (.refGet h addr)
  | @refSet _ _ _ _ h r val _ _ hr _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.refSetL .hole val) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.refSetR r hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨addr, _, rfl, _, _, _⟩ := canonical_ref hv₁ hr
    exact .regionActive .hole (.refSet (.refLoc h addr) val) (.refSet h addr hv₂)
  | @stFrame _ _ _ _ h _ _ _ _ _ ihb =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.stFrameCtx h .hole) (fun _ => rfl)
      (fun eff huEff hlkExt => by
        rcases LookupRow.extend_inv hlkExt with ⟨hEq, _⟩ | ⟨_, htl⟩
        · exact False.elim (userEff_ne_effSt huEff h hEq)
        · exact htl)
      (ihb rfl) (fun hvb => ?_)
    exact .regionActive .hole (.stFrame h _) (.stFrame h hvb)
  | @asyncScope _ _ _ _ fnExpr _ _ _ _ _ _ =>
    exact .regionActive .hole (.asyncScope fnExpr) (.asyncScope fnExpr)
  | @spawn _ _ _ _ _ h sc thunk _ _ _ _ hsc _ ih₁ ih₂ =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.spawnL .hole thunk) (fun _ => rfl) (fun _ _ h => h) (ih₁ rfl) (fun hv₁ => ?_)
    refine ProgressResult.wrapNonVal (.spawnR sc hv₁ .hole) (fun _ => rfl) (fun _ _ h => h) (ih₂ rfl) (fun hv₂ => ?_)
    obtain ⟨rfl, _⟩ := canonical_scope hv₁ hsc
    exact .regionActive .hole (.spawn (.scopeToken h) thunk) (.spawn h hv₂)
  | @awaitTask _ _ _ _ h tk _ _ htk ihtk =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.awaitCtx .hole) (fun _ => rfl) (fun _ _ h => h) (ihtk rfl) (fun hvtk => ?_)
    obtain ⟨tid, _, rfl, _, _, _⟩ := canonical_task hvtk htk
    exact .regionActive .hole (.awaitTask (.taskRef h tid)) (.awaitTask h tid)
  | @scopeFrame _ _ _ _ h _ _ _ _ _ ihb =>
    subst hΓ
    refine ProgressResult.wrapNonVal (.scopeFrameCtx h .hole) (fun _ => rfl)
      (fun eff huEff hlkExt => by
        rcases LookupRow.extend_inv hlkExt with ⟨hEq, _⟩ | ⟨_, htl⟩
        · exact False.elim (userEff_ne_effScope huEff h hEq)
        · exact htl)
      (ihb rfl) (fun hvb => ?_)
    exact .regionActive .hole (.scopeFrame h _) (.scopeFrame h hvb)
  | subEff hsub _ ih =>
    cases ih hΓ with
    | val hv => exact .val hv
    | step hs => exact .step hs
    | performActive eff v ctx hv hu hnc hlk =>
      exact .performActive eff v ctx hv hu hnc (hsub.lookup hlk)
    | regionActive ctx focus hRed =>
      exact .regionActive ctx focus hRed
  | conv _ _ ih =>
    exact ih hΓ

/-- A closed program typed under `/ {}` (`.empty`) can **never** perform an unhandled user effect! -/
theorem pure_no_unhandled_perform {sig : EffSig} {S : StoreCtx}
    {ctx : EvalCtx} {eff : String} {v : CoreExpr} {τ : CoreTy}
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig S [] .empty (ctx.plug (.perform eff v)) τ) :
    False := by
  obtain ⟨_, hlk⟩ := plug_unhandled_in_row hNoCapture ht
  cases hlk

/-! ## 8. Concurrent Configuration Soundness, True Region Isolation & Zero Use-After-Scope -/

/-! ### 8a. Linear Active-Frame Algebra, `ValidFrames`, and Task-Reference Monotonicity -/

def isValueB : CoreExpr → Bool
  | .unit | .lit _ | .boolLit _ | .lam _ | .tyLam _ | .rowLam _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => true
  | .pair a b | .recExtend _ a b => isValueB a && isValueB b
  | .inj _ a => isValueB a
  | _ => false

theorem isValue_iff_isValueB {e : CoreExpr} : IsValue e ↔ isValueB e = true := by
  constructor
  · intro hv
    induction hv with
    | unit | lit _ | boolLit _ | lam _ | tyLam _ | rowLam _ | recEmpty
    | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
    | pair _ _ ih₁ ih₂ | recExtend _ _ ih₁ ih₂ => simp [isValueB, ih₁, ih₂]
    | inj _ ih => simp [isValueB, ih]
  · intro hb
    induction e with
    | unit => exact .unit
    | lit n => exact .lit n
    | boolLit b => exact .boolLit b
    | lam b => exact .lam b
    | tyLam b => exact .tyLam b
    | rowLam b => exact .rowLam b
    | recEmpty => exact .recEmpty
    | stToken h => exact .stToken h
    | refLoc h a => exact .refLoc h a
    | scopeToken h => exact .scopeToken h
    | taskRef h tid => exact .taskRef h tid
    | pair a b iha ihb =>
      simp only [isValueB, Bool.and_eq_true] at hb
      exact .pair (iha hb.1) (ihb hb.2)
    | recExtend _ a b iha ihb =>
      simp only [isValueB, Bool.and_eq_true] at hb
      exact .recExtend (iha hb.1) (ihb hb.2)
    | inj _ a iha =>
      simp only [isValueB] at hb
      exact .inj (iha hb)
    | _ => cases hb

theorem isValueB_plug_false {ctx : EvalCtx} {focus : CoreExpr}
    (hf : isValueB focus = false) : isValueB (ctx.plug focus) = false := by
  induction ctx with
  | hole => exact hf
  | pairL _ _ ih | recExtendVal _ _ _ ih =>
    simp [EvalCtx.plug, isValueB, ih]
  | pairR _ _ _ ih | recExtendTail _ _ _ _ ih =>
    simp [EvalCtx.plug, isValueB, ih]
  | injCtx _ _ ih =>
    simp [EvalCtx.plug, isValueB, ih]
  | _ => rfl

/-- Decidable syntactic spine-frame invariant: active `.stFrame` and `.scopeFrame` delimiters
    only appear along active evaluation contexts (`EvalCtx` / `.tailBind`), never inside closures,
    polymorphic abstractions, region entry thunks, handler clauses, or unevaluated RHS operands. -/
def ValidFrames : CoreExpr → Bool
  | .unit | .lit _ | .boolLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => true
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b => NoActiveFrames b
  | .fst p | .snd p | .tyApp p | .rowApp p | .recSelect p _ | .recRestrict p _
  | .inj _ p | .absurdVar p | .perform _ p | .refGet p | .awaitTask p
  | .stFrame _ p | .scopeFrame _ p =>
      ValidFrames p
  | .add a b | .pair a b | .app a b | .letIn a b | .recExtend _ a b
  | .refNew a b | .refSet a b | .spawn a b =>
      (isValueB a || NoActiveFrames b) && ValidFrames a && ValidFrames b
  | .tailBind a b =>
      ValidFrames a && ValidFrames b
  | .matchVar s _ br rest =>
      ValidFrames s && NoActiveFrames br && NoActiveFrames rest
  | .handle _ b retCl opCl =>
      ValidFrames b && NoActiveFrames retCl && NoActiveFrames opCl
  | .handleTail _ b opCl =>
      ValidFrames b && NoActiveFrames opCl

def ValidCtx : EvalCtx → Bool
  | .hole                         => true
  | .addL c rhs | .pairL c rhs | .appL c rhs | .letL c rhs
  | .recExtendVal _ c rhs | .refNewL c rhs | .refSetL c rhs | .spawnL c rhs =>
      NoActiveFrames rhs && ValidCtx c
  | .addR lhs _ c | .pairR lhs _ c | .appR lhs _ c
  | .recExtendTail _ lhs _ c | .refNewR lhs _ c | .refSetR lhs _ c | .spawnR lhs _ c =>
      ValidFrames lhs && ValidCtx c
  | .tailBindL c body             => ValidCtx c && ValidFrames body
  | .matchVarCtx c _ br rest      => ValidCtx c && NoActiveFrames br && NoActiveFrames rest
  | .handleCtx _ c retCl opCl     => ValidCtx c && NoActiveFrames retCl && NoActiveFrames opCl
  | .handleTailCtx _ c opCl       => ValidCtx c && NoActiveFrames opCl
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c
  | .refGetCtx c | .stFrameCtx _ c | .awaitCtx c | .scopeFrameCtx _ c =>
      ValidCtx c

theorem noActiveFrames_validFrames {e : CoreExpr} (h : NoActiveFrames e = true) :
    ValidFrames e = true := by
  induction e with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | lam _ | tyLam _ | rowLam _ | runSt _ | asyncScope _ => exact h
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | refGet _ ih | awaitTask _ ih =>
    exact ih h
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | recExtend _ _ _ iha ihb | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, h.2, iha h.1, ihb h.2]
  | tailBind _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, iha h.1, ihb h.2]
  | matchVar _ _ _ _ ihs _ _ | handle _ _ _ _ ihs _ _ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, ihs h.1.1, h.1.2, h.2]
  | handleTail _ _ _ ihb _ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, ihb h.1, h.2]
  | stFrame _ _ _ | scopeFrame _ _ _ => cases h

theorem isValue_validFrames_noActiveFrames {v : CoreExpr}
    (hv : IsValue v) (hvf : ValidFrames v = true) : NoActiveFrames v = true := by
  induction hv with
  | unit | lit _ | boolLit _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | lam _ | tyLam _ | rowLam _ => exact hvf
  | pair _ _ ih₁ ih₂ | recExtend _ _ ih₁ ih₂ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    simp [NoActiveFrames, ih₁ hvf.1.2, ih₂ hvf.2]
  | inj _ ih =>
    exact ih hvf

theorem noActiveFrames_rename (ρ : Nat → Nat) (e : CoreExpr) :
    NoActiveFrames (rename ρ e) = NoActiveFrames e := by
  induction e generalizing ρ with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _
  | stFrame _ _ | scopeFrame _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, NoActiveFrames, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    simp [rename, NoActiveFrames, ih]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [rename, NoActiveFrames, ih₁, ih₂, ih₃]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [rename, NoActiveFrames, ih₁, ih₂]

theorem isValueB_rename (ρ : Nat → Nat) (e : CoreExpr) :
    isValueB (rename ρ e) = isValueB e := by
  induction e generalizing ρ with
  | pair _ _ iha ihb | recExtend _ _ _ iha ihb => simp [rename, isValueB, iha, ihb]
  | inj _ _ ih => simp [rename, isValueB, ih]
  | _ => rfl

theorem validFrames_rename (ρ : Nat → Nat) (e : CoreExpr) :
    ValidFrames (rename ρ e) = ValidFrames e := by
  induction e generalizing ρ with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | lam _ | tyLam _ | rowLam _ | runSt _ | asyncScope _ =>
    simp [rename, ValidFrames, noActiveFrames_rename]
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | refGet _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, ValidFrames, ih]
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | recExtend _ _ _ iha ihb | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, ValidFrames, isValueB_rename, noActiveFrames_rename, iha, ihb]
  | tailBind _ _ iha ihb =>
    simp [rename, ValidFrames, iha, ihb]
  | matchVar _ _ _ _ ihs _ _ | handle _ _ _ _ ihs _ _ =>
    simp [rename, ValidFrames, noActiveFrames_rename, ihs]
  | handleTail _ _ _ ihb _ =>
    simp [rename, ValidFrames, noActiveFrames_rename, ihb]

private theorem liftSubst_noActiveFrames {σs : Nat → CoreExpr}
    (hσ : ∀ i, NoActiveFrames (σs i) = true) :
    ∀ i, NoActiveFrames (liftSubst σs i) = true := by
  intro i; cases i with
  | zero => rfl
  | succ n => simp [liftSubst, noActiveFrames_rename, hσ n]

theorem noActiveFrames_subst {σs : Nat → CoreExpr}
    (hσ : ∀ i, NoActiveFrames (σs i) = true) (e : CoreExpr) :
    NoActiveFrames (subst σs e) = NoActiveFrames e := by
  induction e generalizing σs with
  | unit | lit _ | boolLit _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _
  | stFrame _ _ | scopeFrame _ _ => rfl
  | var i => simp [subst, NoActiveFrames, hσ i]
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | recExtend _ _ _ iha ihb
  | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [subst, NoActiveFrames, iha hσ, ihb hσ]
  | letIn _ _ iha ihb | tailBind _ _ iha ihb =>
    simp [subst, NoActiveFrames, iha hσ, ihb (liftSubst_noActiveFrames hσ)]
  | lam _ ih =>
    simp [subst, NoActiveFrames, ih (liftSubst_noActiveFrames hσ)]
  | fst _ ih | snd _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    simp [subst, NoActiveFrames, ih hσ]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ), ih₃ (liftSubst_noActiveFrames hσ)]
  | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ hσ, ih₃ hσ]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ)]

theorem isValueB_subst_true {e : CoreExpr} (σs : Nat → CoreExpr)
    (hv : isValueB e = true) : isValueB (subst σs e) = true := by
  induction e generalizing σs with
  | unit | lit _ | boolLit _ | lam _ | tyLam _ | rowLam _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | pair _ _ iha ihb | recExtend _ _ _ iha ihb =>
    simp only [isValueB, Bool.and_eq_true] at hv
    simp [subst, isValueB, iha σs hv.1, ihb σs hv.2]
  | inj _ _ ih =>
    simp only [isValueB] at hv
    exact ih σs hv
  | _ => cases hv

theorem validFrames_subst {σs : Nat → CoreExpr}
    (hσ : ∀ i, NoActiveFrames (σs i) = true) {e : CoreExpr}
    (hvf : ValidFrames e = true) : ValidFrames (subst σs e) = true := by
  induction e generalizing σs with
  | unit | lit _ | boolLit _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | var i => exact noActiveFrames_validFrames (hσ i)
  | lam _ =>
    simp only [ValidFrames, subst] at hvf ⊢
    rwa [noActiveFrames_subst (liftSubst_noActiveFrames hσ)]
  | tyLam _ | rowLam _ | runSt _ | asyncScope _ =>
    simp only [ValidFrames, subst] at hvf ⊢
    rwa [noActiveFrames_subst hσ]
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | refGet _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    exact ih hσ hvf
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | recExtend _ _ _ iha ihb
  | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [ValidFrames, Bool.and_eq_true, Bool.or_eq_true] at hvf
    simp only [subst, ValidFrames, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨?_, iha hσ hvf.1.2⟩, ihb hσ hvf.2⟩
    rcases hvf.1.1 with hva | hnfb
    · exact .inl (isValueB_subst_true σs hva)
    · rw [noActiveFrames_subst hσ]; exact .inr hnfb
  | letIn _ _ iha ihb =>
    simp only [ValidFrames, Bool.and_eq_true, Bool.or_eq_true] at hvf
    simp only [subst, ValidFrames, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨?_, iha hσ hvf.1.2⟩, ihb (liftSubst_noActiveFrames hσ) hvf.2⟩
    rcases hvf.1.1 with hva | hnfb
    · exact .inl (isValueB_subst_true σs hva)
    · rw [noActiveFrames_subst (liftSubst_noActiveFrames hσ)]; exact .inr hnfb
  | tailBind _ _ iha ihb =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    simp [subst, ValidFrames, iha hσ hvf.1, ihb (liftSubst_noActiveFrames hσ) hvf.2]
  | matchVar _ _ _ _ ihs _ _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    simp [subst, ValidFrames, ihs hσ hvf.1.1,
      noActiveFrames_subst (liftSubst_noActiveFrames hσ), hvf.1.2, hvf.2]
  | handle _ _ _ _ ihb _ _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    simp [subst, ValidFrames, ihb hσ hvf.1.1, noActiveFrames_subst hσ, hvf.1.2, hvf.2]
  | handleTail _ _ _ ihb _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    simp [subst, ValidFrames, ihb hσ hvf.1,
      noActiveFrames_subst (liftSubst_noActiveFrames hσ), hvf.2]

theorem validFrames_subst0 {v body : CoreExpr}
    (hv : NoActiveFrames v = true) (hb : ValidFrames body = true) :
    ValidFrames (subst0 v body) = true :=
  validFrames_subst (fun i => by cases i with | zero => exact hv | succ _ => rfl) hb

theorem noActiveFrames_subst0 {v body : CoreExpr}
    (hv : NoActiveFrames v = true) :
    NoActiveFrames (subst0 v body) = NoActiveFrames body :=
  noActiveFrames_subst (fun i => by cases i with | zero => exact hv | succ _ => rfl) body

theorem validFrames_plug_nonVal {ctx : EvalCtx} {focus : CoreExpr}
    (hNotVal : isValueB focus = false)
    (hvf : ValidFrames (ctx.plug focus) = true) :
    ValidCtx ctx = true ∧ ValidFrames focus = true := by
  induction ctx with
  | hole => exact ⟨rfl, hvf⟩
  | addL c rhs ih | pairL c rhs ih | appL c rhs ih | letL c rhs ih
  | recExtendVal _ c rhs ih | refNewL c rhs ih | refSetL c rhs ih | spawnL c rhs ih =>
    simp only [EvalCtx.plug, ValidFrames, isValueB_plug_false hNotVal, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1.2
    exact ⟨by simp [ValidCtx, hvf.1.1, hc], hf⟩
  | addR lhs hv c ih | pairR lhs hv c ih | appR lhs hv c ih
  | recExtendTail _ lhs hv c ih | refNewR lhs hv c ih | refSetR lhs hv c ih | spawnR lhs hv c ih =>
    simp only [EvalCtx.plug, ValidFrames, isValue_iff_isValueB.mp hv, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.2
    exact ⟨by simp [ValidCtx, hvf.1, hc], hf⟩
  | tailBindL c body ih =>
    simp only [EvalCtx.plug, ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1
    exact ⟨by simp [ValidCtx, hc, hvf.2], hf⟩
  | matchVarCtx c _ _ _ ih | handleCtx _ c _ _ ih =>
    simp only [EvalCtx.plug, ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1.1
    exact ⟨by simp [ValidCtx, hc, hvf.1.2, hvf.2], hf⟩
  | handleTailCtx _ c _ ih =>
    simp only [EvalCtx.plug, ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1
    exact ⟨by simp [ValidCtx, hc, hvf.2], hf⟩
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih hvf

theorem validCtx_replug {ctx : EvalCtx} {focus' : CoreExpr}
    (hc : ValidCtx ctx = true) (hf : ValidFrames focus' = true) :
    ValidFrames (ctx.plug focus') = true := by
  induction ctx with
  | hole => exact hf
  | addL c rhs ih | pairL c rhs ih | appL c rhs ih | letL c rhs ih
  | recExtendVal _ c rhs ih | refNewL c rhs ih | refSetL c rhs ih | spawnL c rhs ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, hc.1, noActiveFrames_validFrames hc.1, ih hc.2]
  | addR lhs hv c ih | pairR lhs hv c ih | appR lhs hv c ih
  | recExtendTail _ lhs hv c ih | refNewR lhs hv c ih | refSetR lhs hv c ih | spawnR lhs hv c ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, isValue_iff_isValueB.mp hv, hc.1, ih hc.2]
  | tailBindL c body ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, ih hc.1, hc.2]
  | matchVarCtx c _ _ _ ih | handleCtx _ c _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, ih hc.1.1, hc.1.2, hc.2]
  | handleTailCtx _ c _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, ih hc.1, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih hc

theorem validCtx_shift (ρ : Nat → Nat) {ctx : EvalCtx} (hc : ValidCtx ctx = true) :
    ValidCtx (ctx.shift ρ) = true := by
  induction ctx with
  | hole => rfl
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, noActiveFrames_rename, hc.1, ih hc.2]
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, validFrames_rename, hc.1, ih hc.2]
  | tailBindL _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, validFrames_rename, ih hc.1, hc.2]
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, noActiveFrames_rename, ih hc.1.1, hc.1.2, hc.2]
  | handleTailCtx _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, noActiveFrames_rename, ih hc.1, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih hc

theorem validCtx_noBarrier_noActiveFrames {ctx : EvalCtx} {focus' : CoreExpr}
    (hc : ValidCtx ctx = true)
    (hNoCr : ctx.crossesRegionFrame = false)
    (hf : NoActiveFrames focus' = true) :
    NoActiveFrames (ctx.plug focus') = true := by
  induction ctx with
  | hole => exact hf
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, hc.1, ih hc.2 hNoCr]
  | addR _ hv _ ih | pairR _ hv _ ih | appR _ hv _ ih
  | recExtendTail _ _ hv _ ih | refNewR _ hv _ ih | refSetR _ hv _ ih | spawnR _ hv _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, isValue_validFrames_noActiveFrames hv hc.1, ih hc.2 hNoCr]
  | tailBindL _ _ _ | stFrameCtx _ _ _ | scopeFrameCtx _ _ _ =>
    cases hNoCr
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, ih hc.1.1 hNoCr, hc.1.2, hc.2]
  | handleTailCtx _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, ih hc.1 hNoCr, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | awaitCtx _ ih =>
    exact ih hc hNoCr

theorem shift_crossesRegionFrame (ρ : Nat → Nat) (ctx : EvalCtx) :
    (ctx.shift ρ).crossesRegionFrame = ctx.crossesRegionFrame := by
  induction ctx with
  | hole | tailBindL _ _ | stFrameCtx _ _ | scopeFrameCtx _ _ => rfl
  | addL _ _ ih | addR _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih | refNewL _ _ ih | refNewR _ _ _ ih
  | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih =>
    exact ih

theorem validCtx_wrapTailHandlers_noActiveFrames {ctx : EvalCtx} {d : CoreExpr}
    (hc : ValidCtx ctx = true) (hd : NoActiveFrames d = true) :
    NoActiveFrames (ctx.wrapTailHandlers d) = true := by
  induction ctx with
  | hole => exact hd
  | handleTailCtx _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.wrapTailHandlers, NoActiveFrames, ih hc.1, hc.2]
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    exact ih hc.2
  | tailBindL _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    exact ih hc.1
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    exact ih hc.1.1
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih hc

/-- Exact count of `.stFrame target` (`isScope = false`) or `.scopeFrame target` (`isScope = true`). -/
def countFrame (isScope : Bool) (target : Nat) : CoreExpr → Nat
  | .unit | .lit _ | .boolLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => 0
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b
  | .fst b | .snd b | .tyApp b | .rowApp b | .recSelect b _ | .recRestrict b _
  | .inj _ b | .absurdVar b | .perform _ b | .refGet b | .awaitTask b =>
      countFrame isScope target b
  | .add a b | .pair a b | .app a b | .letIn a b | .tailBind a b
  | .recExtend _ a b | .refNew a b | .refSet a b | .spawn a b =>
      countFrame isScope target a + countFrame isScope target b
  | .matchVar s _ br rest | .handle _ s br rest =>
      countFrame isScope target s + countFrame isScope target br + countFrame isScope target rest
  | .handleTail _ b opCl =>
      countFrame isScope target b + countFrame isScope target opCl
  | .stFrame h b =>
      (if !isScope && (h == target) then 1 else 0) + countFrame isScope target b
  | .scopeFrame h b =>
      (if isScope && (h == target) then 1 else 0) + countFrame isScope target b

def countCtxFrame (isScope : Bool) (target : Nat) : EvalCtx → Nat
  | .hole => 0
  | .addL c rhs | .pairL c rhs | .appL c rhs | .letL c rhs | .tailBindL c rhs
  | .recExtendVal _ c rhs | .refNewL c rhs | .refSetL c rhs | .spawnL c rhs =>
      countCtxFrame isScope target c + countFrame isScope target rhs
  | .addR lhs _ c | .pairR lhs _ c | .appR lhs _ c
  | .recExtendTail _ lhs _ c | .refNewR lhs _ c | .refSetR lhs _ c | .spawnR lhs _ c =>
      countFrame isScope target lhs + countCtxFrame isScope target c
  | .matchVarCtx c _ br rest | .handleCtx _ c br rest =>
      countCtxFrame isScope target c + countFrame isScope target br + countFrame isScope target rest
  | .handleTailCtx _ c opCl =>
      countCtxFrame isScope target c + countFrame isScope target opCl
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c
  | .refGetCtx c | .awaitCtx c =>
      countCtxFrame isScope target c
  | .stFrameCtx h c =>
      (if !isScope && (h == target) then 1 else 0) + countCtxFrame isScope target c
  | .scopeFrameCtx h c =>
      (if isScope && (h == target) then 1 else 0) + countCtxFrame isScope target c

theorem noActiveFrames_countFrame_zero (isScope : Bool) (target : Nat) {e : CoreExpr}
    (h : NoActiveFrames e = true) : countFrame isScope target e = 0 := by
  induction e with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, iha h.1, ihb h.2]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    exact ih h
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, ih₁ h.1.1, ih₂ h.1.2, ih₃ h.2]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, ih₁ h.1, ih₂ h.2]
  | stFrame _ _ _ | scopeFrame _ _ _ => cases h

theorem countFrame_rename (isScope : Bool) (target : Nat) (ρ : Nat → Nat) (e : CoreExpr) :
    countFrame isScope target (rename ρ e) = countFrame isScope target e := by
  induction e generalizing ρ with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, countFrame, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, countFrame, ih]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [rename, countFrame, ih₁, ih₂, ih₃]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [rename, countFrame, ih₁, ih₂]

theorem countFrame_subst (isScope : Bool) (target : Nat) {σs : Nat → CoreExpr}
    (hσ : ∀ i, NoActiveFrames (σs i) = true) (e : CoreExpr) :
    countFrame isScope target (subst σs e) = countFrame isScope target e := by
  induction e generalizing σs with
  | unit | lit _ | boolLit _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | var i =>
    simp [subst, countFrame, noActiveFrames_countFrame_zero isScope target (hσ i)]
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | recExtend _ _ _ iha ihb
  | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [subst, countFrame, iha hσ, ihb hσ]
  | letIn _ _ iha ihb | tailBind _ _ iha ihb =>
    simp [subst, countFrame, iha hσ, ihb (liftSubst_noActiveFrames hσ)]
  | lam _ ih =>
    simp [subst, countFrame, ih (liftSubst_noActiveFrames hσ)]
  | fst _ ih | snd _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [subst, countFrame, ih hσ]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, countFrame, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ), ih₃ (liftSubst_noActiveFrames hσ)]
  | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, countFrame, ih₁ hσ, ih₂ hσ, ih₃ hσ]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [subst, countFrame, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ)]

theorem countFrame_subst0 (isScope : Bool) (target : Nat) {v body : CoreExpr}
    (hv : NoActiveFrames v = true) :
    countFrame isScope target (subst0 v body) = countFrame isScope target body :=
  countFrame_subst isScope target (fun i => by cases i with | zero => exact hv | succ _ => rfl) body

theorem countFrame_plug (isScope : Bool) (target : Nat) (ctx : EvalCtx) (focus : CoreExpr) :
    countFrame isScope target (ctx.plug focus) =
      countCtxFrame isScope target ctx + countFrame isScope target focus := by
  induction ctx with
  | hole => simp [EvalCtx.plug, countCtxFrame]
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | handleTailCtx _ _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | awaitCtx _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
  | stFrameCtx _ _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega

theorem countCtxFrame_shift (isScope : Bool) (target : Nat) (ρ : Nat → Nat) (ctx : EvalCtx) :
    countCtxFrame isScope target (ctx.shift ρ) = countCtxFrame isScope target ctx := by
  induction ctx with
  | hole => rfl
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.shift, countCtxFrame, countFrame_rename, ih]

theorem hasStFrame_count_pos {ctx : EvalCtx} {h : Nat}
    (hHas : ctx.hasStFrame h = true) : countCtxFrame false h ctx ≥ 1 := by
  induction ctx with
  | hole => cases hHas
  | stFrameCtx h' c ih =>
    simp only [EvalCtx.hasStFrame, Bool.or_eq_true, beq_iff_eq] at hHas
    rcases hHas with rfl | hTl
    · simp [countCtxFrame]
    · have := ih hTl; simp [countCtxFrame]; omega
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    have := ih hHas; simp [countCtxFrame]; omega

theorem hasScopeFrame_count_pos {ctx : EvalCtx} {h : Nat}
    (hHas : ctx.hasScopeFrame h = true) : countCtxFrame true h ctx ≥ 1 := by
  induction ctx with
  | hole => cases hHas
  | scopeFrameCtx h' c ih =>
    simp only [EvalCtx.hasScopeFrame, Bool.or_eq_true, beq_iff_eq] at hHas
    rcases hHas with rfl | hTl
    · simp [countCtxFrame]
    · have := ih hTl; simp [countCtxFrame]; omega
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih =>
    have := ih hHas; simp [countCtxFrame]; omega

theorem handle_body_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {eff : String} {body retCl opCl : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.handle eff body retCl opCl) τ) :
    (sig eff).mode = .control ∧ ∃ ε₁ τ_b, HasType sig S Γ (.extend eff .unit ε₁) body τ_b := by
  generalize he : CoreExpr.handle eff body retCl opCl = e at ht
  induction ht with
  | handle _ hm hb _ _ =>
    injection he with ee eb _ _; subst ee; subst eb
    exact ⟨hm, _, _, hb⟩
  | subEff _ _ ih | conv _ _ ih => exact ih he
  | _ => cases he

theorem step_not_isValueB {e e' : CoreExpr} (hs : Step e e') : isValueB e = false := by
  induction hs with
  | pairL _ ih | recExtendVal _ ih => simp [isValueB, ih]
  | pairR _ _ ih | recExtendTail _ _ ih => simp [isValueB, ih]
  | injStep _ ih => simp [isValueB, ih]
  | _ => rfl

/-- Every pure/handler `Step` preserves `ValidFrames` and preserves exact active frame counts
    for every `(isScope, target)` across the entire expression! -/
theorem step_preserves_validFrames_and_count {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε e τ)
    (hvf : ValidFrames e = true)
    (hs : Step e e') :
    ValidFrames e' = true ∧ ∀ isScope target, countFrame isScope target e' = countFrame isScope target e := by
  induction hs generalizing ε τ with
  | addLit =>
    exact ⟨rfl, fun _ _ => rfl⟩
  | fstPair hv₁ hv₂ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnf₂ := isValue_validFrames_noActiveFrames hv₂ hvf.2
    exact ⟨hvf.1.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hnf₂]⟩
  | sndPair hv₁ hv₂ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnf₁ := isValue_validFrames_noActiveFrames hv₁ hvf.1.2
    exact ⟨hvf.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hnf₁]⟩
  | @beta body v hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfBody : NoActiveFrames body = true := hvf.1.2
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.2
    have hnfRes : NoActiveFrames (subst0 v body) = true := by
      rw [noActiveFrames_subst0 hnfV]; exact hnfBody
    refine ⟨noActiveFrames_validFrames hnfRes, fun s t => ?_⟩
    simp [countFrame, noActiveFrames_countFrame_zero s t hnfRes,
      noActiveFrames_countFrame_zero s t hnfBody, noActiveFrames_countFrame_zero s t hnfV]
  | letVal hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.1.2
    refine ⟨validFrames_subst0 hnfV hvf.2, fun s t => ?_⟩
    simp [countFrame, countFrame_subst0 s t hnfV, noActiveFrames_countFrame_zero s t hnfV]
  | tailBindVal hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.1
    refine ⟨validFrames_subst0 hnfV hvf.2, fun s t => ?_⟩
    simp [countFrame, countFrame_subst0 s t hnfV, noActiveFrames_countFrame_zero s t hnfV]
  | tyBeta =>
    exact ⟨noActiveFrames_validFrames hvf, fun _ _ => rfl⟩
  | rowBeta =>
    exact ⟨noActiveFrames_validFrames hvf, fun _ _ => rfl⟩
  | recSelectHit hvVal hvRec =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfRec := isValue_validFrames_noActiveFrames hvRec hvf.2
    exact ⟨hvf.1.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hnfRec]⟩
  | recSelectMiss _ hvVal _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfVal := isValue_validFrames_noActiveFrames hvVal hvf.1.2
    exact ⟨hvf.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hnfVal]⟩
  | recRestrictHit hvVal _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfVal := isValue_validFrames_noActiveFrames hvVal hvf.1.2
    exact ⟨hvf.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hnfVal]⟩
  | @recRestrictMiss l l' v recVal _ hvVal hvRec =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfRec := isValue_validFrames_noActiveFrames hvRec hvf.2
    have hnfRest : NoActiveFrames (.recRestrict recVal l) = true := hnfRec
    refine ⟨?_, fun _ _ => rfl⟩
    simp [ValidFrames, isValue_iff_isValueB.mp hvVal, hnfRest, hvf.1.2, hvf.2]
  | @matchVarHit _ v br _ hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.1.1
    have hnfRes : NoActiveFrames (subst0 v br) = true := by rw [noActiveFrames_subst0 hnfV]; exact hvf.1.2
    refine ⟨noActiveFrames_validFrames hnfRes, fun s t => ?_⟩
    simp [countFrame, noActiveFrames_countFrame_zero s t hnfRes,
      noActiveFrames_countFrame_zero s t hnfV,
      noActiveFrames_countFrame_zero s t hvf.1.2,
      noActiveFrames_countFrame_zero s t hvf.2]
  | @matchVarMiss _ l' v _ rest _ hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.1.1
    have hnfInj : NoActiveFrames (.inj l' v) = true := hnfV
    have hnfRes : NoActiveFrames (subst0 (.inj l' v) rest) = true := by
      rw [noActiveFrames_subst0 hnfInj]; exact hvf.2
    refine ⟨noActiveFrames_validFrames hnfRes, fun s t => ?_⟩
    simp [countFrame, noActiveFrames_countFrame_zero s t hnfRes,
      noActiveFrames_countFrame_zero s t hnfV,
      noActiveFrames_countFrame_zero s t hvf.1.2,
      noActiveFrames_countFrame_zero s t hvf.2]
  | handleRet hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    have hnfV := isValue_validFrames_noActiveFrames hv hvf.1.1
    refine ⟨by simp [ValidFrames, hnfV, noActiveFrames_validFrames hvf.1.2, hvf.1.1], fun s t => ?_⟩
    simp [countFrame, noActiveFrames_countFrame_zero s t hnfV,
      noActiveFrames_countFrame_zero s t hvf.1.2,
      noActiveFrames_countFrame_zero s t hvf.2]
  | @handlePerform eff ctx v retCl opCl hv hNoCap =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hm, _, _, hBodyTy⟩ := handle_body_inversion ht
    have hNoCr : ctx.crossesRegionFrame = false :=
      control_effect_never_crosses_region_frame hm hNoCap hBodyTy
    obtain ⟨hCtxValid, hPerfValid⟩ := validFrames_plug_nonVal (focus := .perform eff v) rfl hvf.1.1
    have hnfV := isValue_validFrames_noActiveFrames hv hPerfValid
    have hnfOldBody : NoActiveFrames (ctx.plug (.perform eff v)) = true :=
      validCtx_noBarrier_noActiveFrames hCtxValid hNoCr hnfV
    have hNoCrShift : (ctx.shift (· + 1)).crossesRegionFrame = false := by
      rw [shift_crossesRegionFrame]; exact hNoCr
    have hnfNewBody : NoActiveFrames ((ctx.shift (· + 1)).plug (.var 0)) = true :=
      validCtx_noBarrier_noActiveFrames (validCtx_shift (· + 1) hCtxValid) hNoCrShift rfl
    have hnfNew : NoActiveFrames
        (.app (.app opCl v)
              (.lam (.handle eff ((ctx.shift (· + 1)).plug (.var 0)) (rename (· + 1) retCl) (rename (· + 1) opCl)))) = true := by
      simp [NoActiveFrames, hvf.1.2, hvf.2, hnfV, hnfNewBody, noActiveFrames_rename]
    have hnfOld : NoActiveFrames (.handle eff (ctx.plug (.perform eff v)) retCl opCl) = true := by
      simp [NoActiveFrames, hnfOldBody, hvf.1.2, hvf.2]
    refine ⟨noActiveFrames_validFrames hnfNew, fun s t => ?_⟩
    rw [noActiveFrames_countFrame_zero s t hnfNew, noActiveFrames_countFrame_zero s t hnfOld]
  | handleTailRet hv =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    exact ⟨hvf.1, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hvf.2]⟩
  | @handleTailPerform eff ctx v opCl hv _ =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hCtxValid, hPerfValid⟩ := validFrames_plug_nonVal (focus := .perform eff v) rfl hvf.1
    have hnfV := isValue_validFrames_noActiveFrames hv hPerfValid
    have hnfRes : NoActiveFrames (subst0 v opCl) = true := by
      rw [noActiveFrames_subst0 hnfV]; exact hvf.2
    have hValidShifted : ValidFrames ((ctx.shift (· + 1)).plug (.var 0)) = true :=
      validCtx_replug (validCtx_shift (· + 1) hCtxValid) rfl
    refine ⟨?_, fun s t => ?_⟩
    · simp [ValidFrames, noActiveFrames_validFrames hnfRes, hValidShifted, noActiveFrames_rename, hvf.2]
    · simp [countFrame, noActiveFrames_countFrame_zero s t hnfRes,
        countFrame_plug s t (ctx.shift (· + 1)) (.var 0),
        countFrame_plug s t ctx (.perform eff v),
        countCtxFrame_shift, countFrame_rename,
        noActiveFrames_countFrame_zero s t hnfV,
        noActiveFrames_countFrame_zero s t hvf.2]
  | @addL e₁ _ e₂ hs₁ ih =>
    simp only [ValidFrames, step_not_isValueB hs₁, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .addL .hole e₂) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @addR v₁ e₂ _ hv₁ hs₂ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hv₁, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .addR v₁ hv₁ .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hv₁, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | @pairL e₁ _ e₂ hs₁ ih =>
    simp only [ValidFrames, step_not_isValueB hs₁, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .pairL .hole e₂) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @pairR v₁ e₂ _ hv₁ hs₂ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hv₁, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .pairR v₁ hv₁ .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hv₁, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | fstStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .fstCtx .hole) ht
    exact ih hd.focusTy hvf
  | sndStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .sndCtx .hole) ht
    exact ih hd.focusTy hvf
  | @appL f _ a hsf ih =>
    simp only [ValidFrames, step_not_isValueB hsf, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .appL .hole a) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @appR f a _ hvF _ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hvF, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .appR f hvF .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hvF, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | @letL v _ b hsv ih =>
    simp only [ValidFrames, step_not_isValueB hsv, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .letL .hole b) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @tailBindL v _ b _ ih =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .tailBindL .hole b) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1
    exact ⟨by simp [ValidFrames, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | tyAppStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .tyAppCtx .hole) ht
    exact ih hd.focusTy hvf
  | rowAppStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .rowAppCtx .hole) ht
    exact ih hd.focusTy hvf
  | @recExtendVal l v _ r hsv ih =>
    simp only [ValidFrames, step_not_isValueB hsv, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .recExtendVal l .hole r) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @recExtendTail l v r _ hvv _ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hvv, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .recExtendTail l v hvv .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hvv, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | @recSelectStep _ _ l _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .recSelectCtx .hole l) ht
    exact ih hd.focusTy hvf
  | @recRestrictStep _ _ l _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .recRestrictCtx .hole l) ht
    exact ih hd.focusTy hvf
  | @injStep l _ _ _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .injCtx l .hole) ht
    exact ih hd.focusTy hvf
  | @matchVarStep _ _ l br rest _ ih =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .matchVarCtx .hole l br rest) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.1
    exact ⟨by simp [ValidFrames, hvf₁, hvf.1.2, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | absurdVarStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .absurdVarCtx .hole) ht
    exact ih hd.focusTy hvf
  | @performArg eff _ _ _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .performArg eff .hole) ht
    exact ih hd.focusTy hvf
  | @handleStep eff _ _ retCl opCl _ ih =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .handleCtx eff .hole retCl opCl) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.1
    exact ⟨by simp [ValidFrames, hvf₁, hvf.1.2, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @handleTailStep eff _ _ opCl _ ih =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .handleTailCtx eff .hole opCl) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1
    exact ⟨by simp [ValidFrames, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @refNewL _ _ init hs₁ ih =>
    simp only [ValidFrames, step_not_isValueB hs₁, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .refNewL .hole init) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @refNewR st _ _ hv₁ _ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hv₁, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .refNewR st hv₁ .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hv₁, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | refGetStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .refGetCtx .hole) ht
    exact ih hd.focusTy hvf
  | @refSetL _ _ val hs₁ ih =>
    simp only [ValidFrames, step_not_isValueB hs₁, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .refSetL .hole val) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @refSetR r _ _ hv₁ _ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hv₁, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .refSetR r hv₁ .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hv₁, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | @stFrameStep h _ _ _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .stFrameCtx h .hole) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf
    exact ⟨hvf₁, fun s t => by simp [countFrame, hc₁ s t]⟩
  | @spawnL _ _ th hs₁ ih =>
    simp only [ValidFrames, step_not_isValueB hs₁, Bool.false_or, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .spawnL .hole th) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.2
    exact ⟨by simp [ValidFrames, hvf.1.1, hvf₁, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
  | @spawnR sc _ _ hv₁ _ ih =>
    simp only [ValidFrames, isValue_iff_isValueB.mp hv₁, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .spawnR sc hv₁ .hole) ht
    obtain ⟨hvf₂, hc₂⟩ := ih hd.focusTy hvf.2
    exact ⟨by simp [ValidFrames, isValue_iff_isValueB.mp hv₁, hvf.1, hvf₂], fun s t => by simp [countFrame, hc₂ s t]⟩
  | awaitStep _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .awaitCtx .hole) ht
    exact ih hd.focusTy hvf
  | @scopeFrameStep h _ _ _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .scopeFrameCtx h .hole) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf
    exact ⟨hvf₁, fun s t => by simp [countFrame, hc₁ s t]⟩

/-! ### 8b. Task-Reference Tracking, Store Lookup Algebra & Redex Typing Inversions -/

def hasTaskRef (targetTid : Nat) : CoreExpr → Bool
  | .taskRef _ tid => tid == targetTid
  | .unit | .lit _ | .boolLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ => false
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b
  | .fst b | .snd b | .tyApp b | .rowApp b | .recSelect b _ | .recRestrict b _
  | .inj _ b | .absurdVar b | .perform _ b | .refGet b | .awaitTask b
  | .stFrame _ b | .scopeFrame _ b =>
      hasTaskRef targetTid b
  | .add a b | .pair a b | .app a b | .letIn a b | .tailBind a b
  | .recExtend _ a b | .refNew a b | .refSet a b | .spawn a b
  | .handleTail _ a b =>
      hasTaskRef targetTid a || hasTaskRef targetTid b
  | .matchVar s _ br rest | .handle _ s br rest =>
      hasTaskRef targetTid s || hasTaskRef targetTid br || hasTaskRef targetTid rest

def ctxHasTaskRef (targetTid : Nat) : EvalCtx → Bool
  | .hole => false
  | .addL c rhs | .pairL c rhs | .appL c rhs | .letL c rhs | .tailBindL c rhs
  | .recExtendVal _ c rhs | .refNewL c rhs | .refSetL c rhs | .spawnL c rhs
  | .handleTailCtx _ c rhs =>
      ctxHasTaskRef targetTid c || hasTaskRef targetTid rhs
  | .addR lhs _ c | .pairR lhs _ c | .appR lhs _ c
  | .recExtendTail _ lhs _ c | .refNewR lhs _ c | .refSetR lhs _ c | .spawnR lhs _ c =>
      hasTaskRef targetTid lhs || ctxHasTaskRef targetTid c
  | .matchVarCtx c _ br rest | .handleCtx _ c br rest =>
      ctxHasTaskRef targetTid c || hasTaskRef targetTid br || hasTaskRef targetTid rest
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c
  | .refGetCtx c | .stFrameCtx _ c | .awaitCtx c | .scopeFrameCtx _ c =>
      ctxHasTaskRef targetTid c

theorem hasTaskRef_rename (tid : Nat) (ρ : Nat → Nat) (e : CoreExpr) :
    hasTaskRef tid (rename ρ e) = hasTaskRef tid e := by
  induction e generalizing ρ with
  | unit | lit _ | boolLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb | handleTail _ _ _ iha ihb =>
    simp [rename, hasTaskRef, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, hasTaskRef, ih]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [rename, hasTaskRef, ih₁, ih₂, ih₃]

theorem hasTaskRef_subst {tid : Nat} {σs : Nat → CoreExpr} {e : CoreExpr}
    (h : hasTaskRef tid (subst σs e) = true) :
    hasTaskRef tid e = true ∨ ∃ i, hasTaskRef tid (σs i) = true := by
  induction e generalizing σs with
  | unit | lit _ | boolLit _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ =>
    cases h
  | taskRef _ _ => exact .inl h
  | var i => exact .inr ⟨i, h⟩
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | recExtend _ _ _ iha ihb
  | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [subst, hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with ha | hb
    · rcases iha ha with h1 | h2; exact .inl (.inl h1); exact .inr h2
    · rcases ihb hb with h1 | h2; exact .inl (.inr h1); exact .inr h2
  | letIn _ _ iha ihb | tailBind _ _ iha ihb | handleTail _ _ _ iha ihb =>
    simp only [subst, hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with ha | hb
    · rcases iha ha with h1 | h2; exact .inl (.inl h1); exact .inr h2
    · rcases ihb hb with h1 | ⟨i, hi⟩
      · exact .inl (.inr h1)
      · cases i with
        | zero => cases hi
        | succ n => simp only [liftSubst, hasTaskRef_rename] at hi; exact .inr ⟨n, hi⟩
  | lam _ ih =>
    simp only [subst, hasTaskRef] at h ⊢
    rcases ih h with h1 | ⟨i, hi⟩
    · exact .inl h1
    · cases i with
      | zero => cases hi
      | succ n => simp only [liftSubst, hasTaskRef_rename] at hi; exact .inr ⟨n, hi⟩
  | fst _ ih | snd _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    exact ih h
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ =>
    simp only [subst, hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · rcases ih₁ h1 with hs | hr; exact .inl (.inl (.inl hs)); exact .inr hr
    · rcases ih₂ h2 with hs | ⟨i, hi⟩
      · exact .inl (.inl (.inr hs))
      · cases i with | zero => cases hi | succ n => simp only [liftSubst, hasTaskRef_rename] at hi; exact .inr ⟨n, hi⟩
    · rcases ih₃ h3 with hs | ⟨i, hi⟩
      · exact .inl (.inr hs)
      · cases i with | zero => cases hi | succ n => simp only [liftSubst, hasTaskRef_rename] at hi; exact .inr ⟨n, hi⟩
  | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp only [subst, hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · rcases ih₁ h1 with hs | hr; exact .inl (.inl (.inl hs)); exact .inr hr
    · rcases ih₂ h2 with hs | hr; exact .inl (.inl (.inr hs)); exact .inr hr
    · rcases ih₃ h3 with hs | hr; exact .inl (.inr hs); exact .inr hr

theorem hasTaskRef_subst0 {tid : Nat} {v body : CoreExpr}
    (h : hasTaskRef tid (subst0 v body) = true) :
    hasTaskRef tid body = true ∨ hasTaskRef tid v = true := by
  rcases hasTaskRef_subst h with hb | ⟨i, hi⟩
  · exact .inl hb
  · cases i with
    | zero => exact .inr hi
    | succ _ => cases hi

theorem hasTaskRef_plug (tid : Nat) (ctx : EvalCtx) (focus : CoreExpr) :
    hasTaskRef tid (ctx.plug focus) = (ctxHasTaskRef tid ctx || hasTaskRef tid focus) := by
  induction ctx with
  | hole => simp [EvalCtx.plug, ctxHasTaskRef]
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | handleTailCtx _ _ _ ih =>
    simp [EvalCtx.plug, hasTaskRef, ctxHasTaskRef, ih, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih =>
    simp [EvalCtx.plug, hasTaskRef, ctxHasTaskRef, ih, Bool.or_assoc]
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp [EvalCtx.plug, hasTaskRef, ctxHasTaskRef, ih, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.plug, hasTaskRef, ctxHasTaskRef, ih]

theorem ctxHasTaskRef_shift (tid : Nat) (ρ : Nat → Nat) (ctx : EvalCtx) :
    ctxHasTaskRef tid (ctx.shift ρ) = ctxHasTaskRef tid ctx := by
  induction ctx with
  | hole => rfl
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.shift, ctxHasTaskRef, hasTaskRef_rename, ih]

theorem hasTaskRef_wrapTailHandlers {tid : Nat} {ctx : EvalCtx} {d : CoreExpr}
    (h : hasTaskRef tid (ctx.wrapTailHandlers d) = true) :
    ctxHasTaskRef tid ctx = true ∨ hasTaskRef tid d = true := by
  induction ctx with
  | hole => exact .inr h
  | handleTailCtx _ _ _ ih =>
    simp only [EvalCtx.wrapTailHandlers, hasTaskRef, Bool.or_eq_true] at h
    simp only [ctxHasTaskRef, Bool.or_eq_true]
    rcases h with hBody | hOp
    · rcases ih hBody with hC | hD
      · exact .inl (.inl hC)
      · exact .inr hD
    · exact .inl (.inr hOp)
  | addL _ _ ih | pairL _ _ ih | appL _ _ ih | letL _ _ ih | tailBindL _ _ ih
  | recExtendVal _ _ _ ih | refNewL _ _ ih | refSetL _ _ ih | spawnL _ _ ih =>
    rcases ih h with hC | hD
    · simp [ctxHasTaskRef, hC]
    · exact .inr hD
  | addR _ _ _ ih | pairR _ _ _ ih | appR _ _ _ ih
  | recExtendTail _ _ _ _ ih | refNewR _ _ _ ih | refSetR _ _ _ ih | spawnR _ _ _ ih =>
    rcases ih h with hC | hD
    · simp [ctxHasTaskRef, hC]
    · exact .inr hD
  | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    rcases ih h with hC | hD
    · simp [ctxHasTaskRef, hC]
    · exact .inr hD
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih h

/-- Pure/handler reduction never synthesizes unseen task handles. -/
theorem step_hasTaskRef_sub {tid : Nat} {e e' : CoreExpr}
    (hs : Step e e') (h : hasTaskRef tid e' = true) : hasTaskRef tid e = true := by
  induction hs with
  | addLit => cases h
  | fstPair _ _ => simp [hasTaskRef, h]
  | sndPair _ _ => simp [hasTaskRef, h]
  | beta _ =>
    rcases hasTaskRef_subst0 h with hb | hv
    · simp [hasTaskRef, hb]
    · simp [hasTaskRef, hv]
  | letVal _ | tailBindVal _ =>
    rcases hasTaskRef_subst0 h with hb | hv
    · simp [hasTaskRef, hb]
    · simp [hasTaskRef, hv]
  | tyBeta | rowBeta => exact h
  | recSelectHit _ _ => simp [hasTaskRef, h]
  | recSelectMiss _ _ _ => simp [hasTaskRef] at h ⊢; simp [h]
  | recRestrictHit _ _ => simp [hasTaskRef, h]
  | recRestrictMiss _ _ _ =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    exact h
  | matchVarHit _ =>
    rcases hasTaskRef_subst0 h with hbr | hv
    · simp [hasTaskRef, hbr]
    · simp [hasTaskRef, hv]
  | matchVarMiss _ _ =>
    rcases hasTaskRef_subst0 h with hrest | hv
    · simp [hasTaskRef, hrest]
    · simp [hasTaskRef] at hv; simp [hasTaskRef, hv]
  | handleRet _ =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with hr | hv
    · exact .inl (.inr hr)
    · exact .inl (.inl hv)
  | handlePerform _ _ =>
    simp only [hasTaskRef, hasTaskRef_plug, ctxHasTaskRef_shift, hasTaskRef_rename, Bool.or_eq_true] at h ⊢
    rcases h with (hop | hv) | ((hctx | hvar) | hret) | hop2
    · exact .inr hop
    · exact .inl (.inl (.inr hv))
    · exact .inl (.inl (.inl hctx))
    · cases hvar
    · exact .inl (.inr hret)
    · exact .inr hop2
  | handleTailRet _ => simp [hasTaskRef, h]
  | handleTailPerform _ _ =>
    simp only [hasTaskRef, hasTaskRef_plug, ctxHasTaskRef_shift, hasTaskRef_rename, Bool.or_eq_true] at h ⊢
    rcases h with hres | (hctx | hvar) | hop2
    · rcases hasTaskRef_subst0 hres with hop | hv
      · exact .inr hop
      · exact .inl (.inr hv)
    · exact .inl (.inl hctx)
    · cases hvar
    · exact .inr hop2
  | addL _ ih | pairL _ ih | appL _ ih | letL _ ih | tailBindL _ ih
  | recExtendVal _ ih | refNewL _ ih | refSetL _ ih | spawnL _ ih | handleTailStep _ ih =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2; exact .inl (ih h1); exact .inr h2
  | addR _ _ ih | pairR _ _ ih | appR _ _ ih | recExtendTail _ _ ih
  | refNewR _ _ ih | refSetR _ _ ih | spawnR _ _ ih =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2; exact .inl h1; exact .inr (ih h2)
  | matchVarStep _ ih | handleStep _ ih =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact .inl (.inl (ih h1))
    · exact .inl (.inr h2)
    · exact .inr h3
  | fstStep _ ih | sndStep _ ih | tyAppStep _ ih | rowAppStep _ ih
  | recSelectStep _ ih | recRestrictStep _ ih | injStep _ ih | absurdVarStep _ ih
  | performArg _ ih | refGetStep _ ih | stFrameStep _ ih | awaitStep _ ih | scopeFrameStep _ ih =>
    exact ih h

theorem lookupAssoc_mem {κ υ : Type} [DecidableEq κ] {xs : List (κ × υ)} {k : κ} {v : υ}
    (hlk : lookupAssoc xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [lookupAssoc] at hlk
    split at hlk
    · rename_i heq; subst heq; injection hlk with hv; subst hv; exact .head _
    · exact .tail _ (ih hlk)

theorem HasType.hasTaskRef_bound {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {e : CoreExpr} {τ : CoreTy} {nextTid x : Nat}
    (ht : HasType sig S Γ ε e τ)
    (hBound : ∀ p ∈ S.tasks, p.1.2 < nextTid)
    (hRef : hasTaskRef x e = true) :
    x < nextTid := by
  induction ht with
  | unit | lit | boolLit | var _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ =>
    cases hRef
  | @taskRef _ _ _ _ h tid _ _ hlk =>
    simp only [hasTaskRef, beq_iff_eq] at hRef
    subst hRef
    exact hBound ((h, tid), _) (lookupAssoc_mem hlk)
  | lam _ ih | fst _ ih | snd _ ih | tyApp _ _ _ ih | rowApp _ _ _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ ih | absurdVar _ ih
  | perform _ _ _ ih | refGet _ _ ih | stFrame _ _ _ ih | awaitTask _ _ ih
  | scopeFrame _ _ _ ih | subEff _ _ ih | conv _ _ ih =>
    exact ih hBound hRef
  | @tyLam _ S₀ _ _ _ _ _ ih =>
    refine ih (fun p hp => ?_) hRef
    simp only [renameStore, List.mem_map] at hp
    obtain ⟨q, hqMem, rfl⟩ := hp
    exact hBound q hqMem
  | @rowLam _ S₀ _ _ _ _ _ ih =>
    refine ih (fun p hp => ?_) hRef
    simp only [renameStore, List.mem_map] at hp
    obtain ⟨q, hqMem, rfl⟩ := hp
    exact hBound q hqMem
  | @runSt _ S₀ _ _ _ _ _ _ _ _ ih =>
    exact ih S₀ (S₀.regs.foldr Nat.max 0 + 1) (StoreExt.refl S₀)
      (by
        intro hMem
        have hLe : ∀ (rs : List Nat) (z : Nat), z ∈ rs → z ≤ rs.foldr Nat.max 0 := by
          intro rs z hz
          induction rs with
          | nil => cases hz
          | cons a tl ihr =>
            rcases List.mem_cons.mp hz with hza | htl
            · subst hza; exact Nat.le_max_left z _
            · exact Nat.le_trans (ihr htl) (Nat.le_max_right a _)
        have := hLe S₀.regs _ hMem
        omega)
      hBound hRef
  | @asyncScope _ S₀ _ _ _ _ _ _ _ _ ih =>
    exact ih S₀ (S₀.regs.foldr Nat.max 0 + 1) (StoreExt.refl S₀)
      (by
        intro hMem
        have hLe : ∀ (rs : List Nat) (z : Nat), z ∈ rs → z ≤ rs.foldr Nat.max 0 := by
          intro rs z hz
          induction rs with
          | nil => cases hz
          | cons a tl ihr =>
            rcases List.mem_cons.mp hz with hza | htl
            · subst hza; exact Nat.le_max_left z _
            · exact Nat.le_trans (ihr htl) (Nat.le_max_right a _)
        have := hLe S₀.regs _ hMem
        omega)
      hBound hRef
  | add _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | app _ _ _ ih₁ ih₂ | letIn _ _ ih₁ ih₂
  | tailBind _ _ _ _ ih₁ ih₂ | recExtend _ _ ih₁ ih₂ | refNew _ _ _ ih₁ ih₂
  | refSet _ _ _ ih₁ ih₂ | spawn _ _ _ _ _ ih₁ ih₂ | handleTail _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [hasTaskRef, Bool.or_eq_true] at hRef
    rcases hRef with h1 | h2; exact ih₁ hBound h1; exact ih₂ hBound h2
  | matchVar _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ _ ih₁ ih₂ ih₃ =>
    simp only [hasTaskRef, Bool.or_eq_true] at hRef
    rcases hRef with (h1 | h2) | h3
    · exact ih₁ hBound h1
    · exact ih₂ hBound h2
    · exact ih₃ hBound h3

/-! ### Store Table & Task-Pool Lookup Lemmas -/

theorem lookupRegion_setRegion (regs : List (Nat × RegionStatus)) (h : Nat) (st : RegionStatus) (h' : Nat) :
    lookupRegion (setRegion regs h st) h' =
      if h' = h then some st else lookupRegion regs h' := by
  induction regs with
  | nil =>
    simp only [setRegion, lookupRegion]
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h ≠ h' := Ne.symm heq
      simp [heq, hne]
  | cons hd tl ih =>
    rcases hd with ⟨r, oldSt⟩
    simp only [setRegion]
    split
    · rename_i hr
      subst hr
      simp only [lookupRegion]
      by_cases hh : r = h'
      · subst hh; simp
      · have hne : h' ≠ r := Ne.symm hh
        simp [hh, hne]
    · rename_i hr
      simp only [lookupRegion, ih]
      by_cases hh : r = h'
      · subst hh; simp [hr]
      · simp [hh]

theorem setRegion_key_bound {regs : List (Nat × RegionStatus)} {h : Nat} {st : RegionStatus} {bound : Nat}
    (hh : h < bound)
    (hBound : ∀ p ∈ regs, p.1 < bound) :
    ∀ p ∈ setRegion regs h st, p.1 < bound := by
  induction regs with
  | nil =>
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact hh
  | cons hd tl ih =>
    rcases hd with ⟨r, oldSt⟩
    intro p hp
    simp only [setRegion] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact hBound (r, oldSt) (.head _)
      · exact hBound p (.tail _ htl)
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact hBound (r, oldSt) (.head _)
      · exact ih (fun q hq => hBound q (.tail _ hq)) p htl

theorem lookupHeap_updateHeap_same {heap : List HeapCell} {h a : Nat} {oldV v : CoreExpr}
    (hlk : lookupHeap heap h a = some oldV) :
    lookupHeap (updateHeap heap h a v) h a = some v := by
  induction heap with
  | nil => cases hlk
  | cons cell tl ih =>
    simp only [updateHeap]
    split
    · rename_i hc
      simp [lookupHeap, hc]
    · rename_i hc
      simp only [lookupHeap, hc, ↓reduceIte] at hlk ⊢
      exact ih hlk

theorem lookupHeap_updateHeap_other {heap : List HeapCell} {h a h' a' : Nat} {v : CoreExpr}
    (hne : ¬ (h' = h ∧ a' = a)) :
    lookupHeap (updateHeap heap h a v) h' a' = lookupHeap heap h' a' := by
  induction heap with
  | nil => rfl
  | cons cell tl ih =>
    simp only [updateHeap]
    split
    · rename_i hc
      have hne' : ¬ (cell.region = h' ∧ cell.addr = a') := by
        intro hbad; exact hne ⟨hbad.1.symm.trans hc.1, hbad.2.symm.trans hc.2⟩
      simp [lookupHeap, hne']
    · simp [lookupHeap, ih]

theorem updateHeap_addr_bound {heap : List HeapCell} {h a : Nat} {v : CoreExpr} {bound : Nat}
    (hBound : ∀ c ∈ heap, c.addr < bound) :
    ∀ c ∈ updateHeap heap h a v, c.addr < bound := by
  induction heap with
  | nil => intro c hc; cases hc
  | cons cell tl ih =>
    intro c hc
    simp only [updateHeap] at hc
    split at hc
    · rcases List.mem_cons.mp hc with hEq | htl
      · subst hEq; exact hBound cell (.head _)
      · exact hBound c (.tail _ htl)
    · rcases List.mem_cons.mp hc with hEq | htl
      · subst hEq; exact hBound c (.head _)
      · exact ih (fun d hd => hBound d (.tail _ hd)) c htl

theorem lookupTask_mem {tasks : List TaskEntry} {tid : Nat} {t : TaskEntry}
    (hlk : lookupTask tasks tid = some t) : t ∈ tasks ∧ t.tid = tid := by
  induction tasks with
  | nil => cases hlk
  | cons hd tl ih =>
    simp only [lookupTask] at hlk
    split at hlk
    · rename_i heq; injection hlk with ht; subst ht; exact ⟨.head _, heq⟩
    · obtain ⟨hm, htid⟩ := ih hlk; exact ⟨.tail _ hm, htid⟩

theorem lookupTask_append_old {tasks : List TaskEntry} {newT : TaskEntry} {nextTid tid : Nat}
    (hBound : ∀ u ∈ tasks, u.tid < nextTid)
    (hOld : tid < nextTid)
    (hNew : newT.tid = nextTid) :
    lookupTask (tasks ++ [newT]) tid = lookupTask tasks tid := by
  induction tasks with
  | nil =>
    simp only [List.nil_append, lookupTask, hNew]
    have : nextTid ≠ tid := by omega
    simp [this]
  | cons hd tl ih =>
    simp only [List.cons_append, lookupTask]
    split
    · rfl
    · exact ih (fun u hu => hBound u (.tail _ hu))

theorem lookupTask_append_new {tasks : List TaskEntry} {newT : TaskEntry}
    (hBound : ∀ u ∈ tasks, u.tid < newT.tid) :
    lookupTask (tasks ++ [newT]) newT.tid = some newT := by
  induction tasks with
  | nil => simp [lookupTask]
  | cons hd tl ih =>
    have hne : hd.tid ≠ newT.tid := Nat.ne_of_lt (hBound hd (.head _))
    simp [lookupTask, hne, ih (fun u hu => hBound u (.tail _ hu))]

theorem lookupTask_updateTaskExpr_same {tasks : List TaskEntry} {tid : Nat} {t : TaskEntry} {e' : CoreExpr}
    (hlk : lookupTask tasks tid = some t) :
    lookupTask (updateTaskExpr tasks tid e') tid = some { t with expr := e' } := by
  induction tasks with
  | nil => cases hlk
  | cons hd tl ih =>
    simp only [updateTaskExpr]
    split
    · rename_i hEq
      simp only [lookupTask, hEq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk
      simp [lookupTask, hEq]
    · rename_i hEq
      simp only [lookupTask, hEq, ↓reduceIte] at hlk ⊢
      exact ih hlk

theorem lookupTask_updateTaskExpr_other {tasks : List TaskEntry} {tid tid' : Nat} {e' : CoreExpr}
    (hne : tid' ≠ tid) :
    lookupTask (updateTaskExpr tasks tid e') tid' = lookupTask tasks tid' := by
  induction tasks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [updateTaskExpr]
    split
    · rename_i hEq
      have hne' : hd.tid ≠ tid' := by omega
      simp [lookupTask, hne']
    · simp [lookupTask, ih]

theorem updateTaskExpr_map_tid (tasks : List TaskEntry) (tid : Nat) (e' : CoreExpr) :
    (updateTaskExpr tasks tid e').map TaskEntry.tid = tasks.map TaskEntry.tid := by
  induction tasks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [updateTaskExpr]
    split <;> simp [List.map, ih]

theorem mem_updateTaskExpr {tasks : List TaskEntry} {tid : Nat} {e' : CoreExpr} {u : TaskEntry}
    (hNodup : (tasks.map TaskEntry.tid).Nodup)
    (hu : u ∈ updateTaskExpr tasks tid e') :
    (∃ t ∈ tasks, t.tid = tid ∧ u = { t with expr := e' }) ∨ (u ∈ tasks ∧ u.tid ≠ tid) := by
  induction tasks with
  | nil => cases hu
  | cons hd tl ih =>
    simp only [List.map, List.nodup_cons] at hNodup
    simp only [updateTaskExpr] at hu
    split at hu
    · rename_i hEq
      rcases List.mem_cons.mp hu with hhd | htl
      · exact .inl ⟨hd, .head _, hEq, hhd⟩
      · have huNe : u.tid ≠ tid := by
          intro hbad
          apply hNodup.1
          rw [hEq, ← hbad]
          exact List.mem_map_of_mem htl
        exact .inr ⟨.tail _ htl, huNe⟩
    · rename_i hEq
      rcases List.mem_cons.mp hu with hhd | htl
      · subst hhd; exact .inr ⟨.head _, hEq⟩
      · rcases ih hNodup.2 htl with ⟨t, htMem, htTid, rfl⟩ | ⟨htMem, htNe⟩
        · exact .inl ⟨t, .tail _ htMem, htTid, rfl⟩
        · exact .inr ⟨.tail _ htMem, htNe⟩

theorem nodup_map_tid_append {tasks : List TaskEntry} {newT : TaskEntry}
    (hNodup : (tasks.map TaskEntry.tid).Nodup)
    (hBound : ∀ u ∈ tasks, u.tid < newT.tid) :
    ((tasks ++ [newT]).map TaskEntry.tid).Nodup := by
  induction tasks with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.map, List.nodup_cons] at hNodup ⊢
    refine ⟨?_, ih hNodup.2 (fun u hu => hBound u (.tail _ hu))⟩
    rw [List.map_append, List.mem_append]
    intro hMem
    rcases hMem with hInTl | hInSing
    · exact hNodup.1 hInTl
    · simp only [List.map, List.mem_singleton] at hInSing
      exact Nat.ne_of_lt (hBound hd (.head _)) hInSing

def tasksFrameSum (isScope : Bool) (h : Nat) : List TaskEntry → Nat
  | [] => 0
  | t :: tl => countFrame isScope h t.expr + tasksFrameSum isScope h tl

theorem tasksFrameSum_append (isScope : Bool) (h : Nat) (tasks : List TaskEntry) (newT : TaskEntry) :
    tasksFrameSum isScope h (tasks ++ [newT]) =
      tasksFrameSum isScope h tasks + countFrame isScope h newT.expr := by
  induction tasks with
  | nil => simp [tasksFrameSum]
  | cons hd tl ih => simp [tasksFrameSum, ih]; omega

theorem tasksFrameSum_mem_le (isScope : Bool) (h : Nat) {tasks : List TaskEntry} {t : TaskEntry}
    (hMem : t ∈ tasks) : countFrame isScope h t.expr ≤ tasksFrameSum isScope h tasks := by
  induction tasks with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hMem with rfl | htl
    · simp [tasksFrameSum]
    · have := ih htl; simp [tasksFrameSum]; omega

theorem tasksFrameSum_eq_zero_iff (isScope : Bool) (h : Nat) (tasks : List TaskEntry) :
    tasksFrameSum isScope h tasks = 0 ↔ ∀ t ∈ tasks, countFrame isScope h t.expr = 0 := by
  induction tasks with
  | nil => simp [tasksFrameSum]
  | cons hd tl ih =>
    simp only [tasksFrameSum, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ t (rfl | htl); exact h1; exact h2 t htl
    · intro hall; exact ⟨hall hd (.inl rfl), fun t htl => hall t (.inr htl)⟩

theorem tasksFrameSum_updateTaskExpr (isScope : Bool) (h : Nat)
    {tasks : List TaskEntry} {t : TaskEntry} {e' : CoreExpr}
    (hlk : lookupTask tasks t.tid = some t) :
    tasksFrameSum isScope h (updateTaskExpr tasks t.tid e') + countFrame isScope h t.expr =
      tasksFrameSum isScope h tasks + countFrame isScope h e' := by
  induction tasks with
  | nil => cases hlk
  | cons hd tl ih =>
    simp only [lookupTask, updateTaskExpr] at hlk ⊢
    by_cases hEq : hd.tid = t.tid
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk
      simp [tasksFrameSum]; omega
    · simp only [hEq, ↓reduceIte] at hlk ⊢
      have := ih hlk
      simp [tasksFrameSum]; omega

/-! ### Region & Concurrency Redex Typing Inversions -/

theorem runSt_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {fnExpr : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.runSt fnExpr) τ) :
    ∃ ε₀ τ₀,
      SpawnSafe sig ε₀ ∧
      WfTy S.regs τ₀ = true ∧
      WfRow S.regs ε₀ = true ∧
      RowSub ε₀ ε ∧
      TyEquiv τ₀ τ ∧
      (∀ (S' : StoreCtx) (h : Nat),
        StoreExt S S' → h ∉ S'.regs →
        HasType sig { S' with regs := h :: S'.regs } Γ ε₀ fnExpr
          (.arrow (.stCap h) τ₀ (.extend (effSt h) (.region h) ε₀))) := by
  generalize he : CoreExpr.runSt fnExpr = e at ht
  induction ht with
  | runSt hs hwτ hwε hbody =>
    injection he with ef; subst ef
    exact ⟨_, _, hs, hwτ, hwε, .refl _, .refl _, hbody⟩
  | subEff hsub _ ih =>
    obtain ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hs, hwτ, hwε, .trans hsub₀ hsub, heq₀, hbody⟩
  | conv heq _ ih =>
    obtain ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, .trans heq₀ heq, hbody⟩
  | _ => cases he

theorem stFrame_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {h : Nat} {body : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.stFrame h body) τ) :
    ∃ ε₀ τ₀,
      h ∈ S.regs ∧
      SpawnSafe sig ε₀ ∧
      RowSub ε₀ ε ∧
      TyEquiv τ₀ τ ∧
      HasType sig S Γ (.extend (effSt h) (.region h) ε₀) body τ₀ := by
  generalize he : CoreExpr.stFrame h body = e at ht
  induction ht with
  | stFrame hIn hs hbody =>
    injection he with eh eb; subst eh; subst eb
    exact ⟨_, _, hIn, hs, .refl _, .refl _, hbody⟩
  | subEff hsub _ ih =>
    obtain ⟨ε₀, τ₀, hIn, hs, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hIn, hs, .trans hsub₀ hsub, heq₀, hbody⟩
  | conv heq _ ih =>
    obtain ⟨ε₀, τ₀, hIn, hs, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hIn, hs, hsub₀, .trans heq₀ heq, hbody⟩
  | _ => cases he

theorem refNew_token_inversion {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h : Nat} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε (.refNew (.stToken h) v) τ) :
    ∃ τ_cell,
      h ∈ S.regs ∧
      LookupRow (effSt h) ε (.region h) ∧
      HasType sig S [] ε v τ_cell ∧
      TyEquiv (.ref h τ_cell) τ := by
  generalize he : CoreExpr.refNew (.stToken h) v = e at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | refNew hlk hst hinit =>
    subst hΓ
    injection he with est ev; subst est; subst ev
    obtain ⟨hTokEq, hIn⟩ := canonical_stCap (.stToken h) hst
    injection hTokEq with eh; subst eh
    exact ⟨_, hIn, hlk, hinit, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hinit, heq⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hsub.lookup hlk, .subEff hsub hinit, heq⟩
  | conv heq _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hinit, heq₀⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hlk, hinit, .trans heq₀ heq⟩
  | _ => cases he

theorem refGet_loc_inversion {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h addr : Nat} {τ : CoreTy}
    (ht : HasType sig S [] ε (.refGet (.refLoc h addr)) τ) :
    ∃ τ_cell,
      h ∈ S.regs ∧
      LookupRow (effSt h) ε (.region h) ∧
      lookupAssoc S.refs (h, addr) = some τ_cell ∧
      TyEquiv τ_cell τ := by
  generalize he : CoreExpr.refGet (.refLoc h addr) = e at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | refGet hlk hr =>
    subst hΓ
    injection he with er; subst er
    obtain ⟨a', τ₀, hLocEq, hIn, hAssoc, heq₀⟩ := canonical_ref (.refLoc h addr) hr
    injection hLocEq with eh ea; subst eh; subst ea
    exact ⟨τ₀, hIn, hlk, hAssoc, heq₀⟩
  | subEff hsub _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hAssoc, heq⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hsub.lookup hlk, hAssoc, heq⟩
  | conv heq _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hAssoc, heq₀⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hlk, hAssoc, .trans heq₀ heq⟩
  | _ => cases he

theorem refSet_loc_inversion {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h addr : Nat} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε (.refSet (.refLoc h addr) v) τ) :
    ∃ τ_cell,
      h ∈ S.regs ∧
      LookupRow (effSt h) ε (.region h) ∧
      lookupAssoc S.refs (h, addr) = some τ_cell ∧
      HasType sig S [] ε v τ_cell ∧
      TyEquiv .unit τ := by
  generalize he : CoreExpr.refSet (.refLoc h addr) v = e at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | refSet hlk hr hval =>
    subst hΓ
    injection he with er ev; subst er; subst ev
    obtain ⟨a', τ₀, hLocEq, hIn, hAssoc, heq₀⟩ := canonical_ref (.refLoc h addr) hr
    injection hLocEq with eh ea; subst eh; subst ea
    exact ⟨τ₀, hIn, hlk, hAssoc, .conv heq₀.symm hval, .refl _⟩
  | subEff hsub _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hAssoc, hval, heq⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hsub.lookup hlk, hAssoc, .subEff hsub hval, heq⟩
  | conv heq _ ih =>
    obtain ⟨τ_cell, hIn, hlk, hAssoc, hval, heq₀⟩ := ih he hΓ
    exact ⟨τ_cell, hIn, hlk, hAssoc, hval, .trans heq₀ heq⟩
  | _ => cases he

theorem asyncScope_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {fnExpr : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.asyncScope fnExpr) τ) :
    ∃ ε₀ τ₀,
      SpawnSafe sig ε₀ ∧
      WfTy S.regs τ₀ = true ∧
      WfRow S.regs ε₀ = true ∧
      RowSub ε₀ ε ∧
      TyEquiv τ₀ τ ∧
      (∀ (S' : StoreCtx) (h : Nat),
        StoreExt S S' → h ∉ S'.regs →
        HasType sig { S' with regs := h :: S'.regs } Γ ε₀ fnExpr
          (.arrow (.scope h) τ₀ (.extend (effScope h) (.region h) ε₀))) := by
  generalize he : CoreExpr.asyncScope fnExpr = e at ht
  induction ht with
  | asyncScope hs hwτ hwε hbody =>
    injection he with ef; subst ef
    exact ⟨_, _, hs, hwτ, hwε, .refl _, .refl _, hbody⟩
  | subEff hsub _ ih =>
    obtain ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hs, hwτ, hwε, .trans hsub₀ hsub, heq₀, hbody⟩
  | conv heq _ ih =>
    obtain ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hs, hwτ, hwε, hsub₀, .trans heq₀ heq, hbody⟩
  | _ => cases he

theorem scopeFrame_inversion {sig : EffSig} {S : StoreCtx} {Γ : Ctx} {ε : Row CoreTy}
    {h : Nat} {body : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S Γ ε (.scopeFrame h body) τ) :
    ∃ ε₀ τ₀,
      h ∈ S.regs ∧
      SpawnSafe sig ε₀ ∧
      RowSub ε₀ ε ∧
      TyEquiv τ₀ τ ∧
      HasType sig S Γ (.extend (effScope h) (.region h) ε₀) body τ₀ := by
  generalize he : CoreExpr.scopeFrame h body = e at ht
  induction ht with
  | scopeFrame hIn hs hbody =>
    injection he with eh eb; subst eh; subst eb
    exact ⟨_, _, hIn, hs, .refl _, .refl _, hbody⟩
  | subEff hsub _ ih =>
    obtain ⟨ε₀, τ₀, hIn, hs, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hIn, hs, .trans hsub₀ hsub, heq₀, hbody⟩
  | conv heq _ ih =>
    obtain ⟨ε₀, τ₀, hIn, hs, hsub₀, heq₀, hbody⟩ := ih he
    exact ⟨ε₀, τ₀, hIn, hs, hsub₀, .trans heq₀ heq, hbody⟩
  | _ => cases he

theorem spawn_token_inversion {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h : Nat} {vThunk : CoreExpr} {τ : CoreTy}
    (ht : HasType sig S [] ε (.spawn (.scopeToken h) vThunk) τ) :
    ∃ ε_th τ_val,
      h ∈ S.regs ∧
      LookupRow (effScope h) ε (.region h) ∧
      SpawnSafeFor h sig ε_th ∧
      RowSub ε_th ε ∧
      HasType sig S [] ε vThunk (.arrow .unit τ_val ε_th) ∧
      TyEquiv (.task h τ_val) τ := by
  generalize he : CoreExpr.spawn (.scopeToken h) vThunk = e at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | spawn hlk hs hsub hsc hth =>
    subst hΓ
    injection he with esc eth; subst esc; subst eth
    obtain ⟨hTokEq, hIn⟩ := canonical_scope (.scopeToken h) hsc
    injection hTokEq with eh; subst eh
    exact ⟨_, _, hIn, hlk, hs, hsub, hth, .refl _⟩
  | subEff hsubOuter _ ih =>
    obtain ⟨ε_th, τ_val, hIn, hlk, hs, hsub, hth, heq⟩ := ih he hΓ
    exact ⟨ε_th, τ_val, hIn, hsubOuter.lookup hlk, hs, .trans hsub hsubOuter, .subEff hsubOuter hth, heq⟩
  | conv heq _ ih =>
    obtain ⟨ε_th, τ_val, hIn, hlk, hs, hsub, hth, heq₀⟩ := ih he hΓ
    exact ⟨ε_th, τ_val, hIn, hlk, hs, hsub, hth, .trans heq₀ heq⟩
  | _ => cases he

theorem awaitTask_ref_inversion {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy}
    {h tid : Nat} {τ : CoreTy}
    (ht : HasType sig S [] ε (.awaitTask (.taskRef h tid)) τ) :
    ∃ τ_task,
      h ∈ S.regs ∧
      LookupRow (effScope h) ε (.region h) ∧
      lookupAssoc S.tasks (h, tid) = some τ_task ∧
      TyEquiv τ_task τ := by
  generalize he : CoreExpr.awaitTask (.taskRef h tid) = e at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | awaitTask hlk htk =>
    subst hΓ
    injection he with etk; subst etk
    obtain ⟨tid', τ₀, hRefEq, hIn, hAssoc, heq₀⟩ := canonical_task (.taskRef h tid) htk
    injection hRefEq with eh et; subst eh; subst et
    exact ⟨τ₀, hIn, hlk, hAssoc, heq₀⟩
  | subEff hsub _ ih =>
    obtain ⟨τ_task, hIn, hlk, hAssoc, heq⟩ := ih he hΓ
    exact ⟨τ_task, hIn, hsub.lookup hlk, hAssoc, heq⟩
  | conv heq _ ih =>
    obtain ⟨τ_task, hIn, hlk, hAssoc, heq₀⟩ := ih he hΓ
    exact ⟨τ_task, hIn, hlk, hAssoc, .trans heq₀ heq⟩
  | _ => cases he

/-! ### 8c. Well-Formed Concurrent Configurations (`WfConfig`), Progress & Preservation -/

theorem lookupRegion_none_of_ge {regs : List (Nat × RegionStatus)} {bound h : Nat}
    (hBound : ∀ p ∈ regs, p.1 < bound) (hGe : bound ≤ h) :
    lookupRegion regs h = none := by
  induction regs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, st⟩
    have hr : r < bound := hBound (r, st) (.head _)
    have hne : r ≠ h := by omega
    simp [lookupRegion, hne, ih (fun p hp => hBound p (.tail _ hp))]

theorem lookupHeap_none_of_reg_ge {heap : List HeapCell} {bound h addr : Nat}
    (hBound : ∀ c ∈ heap, c.region < bound) (hGe : bound ≤ h) :
    lookupHeap heap h addr = none := by
  induction heap with
  | nil => rfl
  | cons cell tl ih =>
    have hr : cell.region < bound := hBound cell (.head _)
    have hne : ¬ (cell.region = h ∧ cell.addr = addr) := by omega
    simp [lookupHeap, hne, ih (fun c hc => hBound c (.tail _ hc))]

theorem lookupHeap_none_of_addr_ge {heap : List HeapCell} {bound h addr : Nat}
    (hBound : ∀ c ∈ heap, c.addr < bound) (hGe : bound ≤ addr) :
    lookupHeap heap h addr = none := by
  induction heap with
  | nil => rfl
  | cons cell tl ih =>
    have ha : cell.addr < bound := hBound cell (.head _)
    have hne : ¬ (cell.region = h ∧ cell.addr = addr) := by omega
    simp [lookupHeap, hne, ih (fun c hc => hBound c (.tail _ hc))]

theorem updateTaskExpr_append_of_lookup {tasks : List TaskEntry} {newT t : TaskEntry}
    {tid : Nat} {e' : CoreExpr}
    (hlk : lookupTask tasks tid = some t) :
    updateTaskExpr (tasks ++ [newT]) tid e' = updateTaskExpr tasks tid e' ++ [newT] := by
  induction tasks with
  | nil => cases hlk
  | cons hd tl ih =>
    simp only [List.cons_append, updateTaskExpr]
    split
    · rfl
    · rename_i hne
      simp only [lookupTask, hne, ↓reduceIte] at hlk
      simp [ih hlk]

/-- Full concurrent configuration invariant tying together:
    1. store-typed main fiber (`/ {}`) and spawned concurrent fibers (`/ { AsyncScope<h> }`),
    2. active/retired region lifecycle table & linear `.stFrame` / `.scopeFrame` correspondence,
    3. fiber-owned `St<h>` mutable heap cells, and
    4. topological fiber-dependency ranking `rank` guaranteeing concurrent deadlock-freedom. -/
structure WfConfigProps (sig : EffSig) (S : StoreCtx) (cfg : Config) (τ : CoreTy)
    (rank : Nat → Nat) (rankBound : Nat) : Prop where
  mainTy          : HasType sig S [] .empty cfg.main τ
  mainFrames      : ValidFrames cfg.main = true
  regBound        : ∀ r ∈ S.regs, r < cfg.nextRegion
  regTableBound   : ∀ p ∈ cfg.regions, p.1 < cfg.nextRegion
  regOwnerBound   : ∀ h tid, lookupRegion cfg.regions h = some (.activeSt (some tid)) → tid < cfg.nextTid
  refBound        : ∀ p ∈ S.refs, p.1.1 ∈ S.regs ∧ p.1.2 < cfg.nextAddr
  heapRegBound    : ∀ c ∈ cfg.heap, c.region < cfg.nextRegion
  heapAddrBound   : ∀ c ∈ cfg.heap, c.addr < cfg.nextAddr
  heapTyped       : ∀ h addr τ_cell, lookupAssoc S.refs (h, addr) = some τ_cell →
                      ∃ v, lookupHeap cfg.heap h addr = some v ∧ IsValue v ∧
                           NoActiveFrames v = true ∧ HasType sig S [] .empty v τ_cell
  taskStoreBound  : ∀ p ∈ S.tasks, p.1.1 ∈ S.regs ∧ p.1.2 < cfg.nextTid
  tasksNodup      : (cfg.tasks.map TaskEntry.tid).Nodup
  taskPoolBound   : ∀ t ∈ cfg.tasks, t.tid < cfg.nextTid ∧ lookupTask cfg.tasks t.tid = some t
  taskTyped       : ∀ t ∈ cfg.tasks, ∃ τ_t,
                      lookupAssoc S.tasks (t.region, t.tid) = some τ_t ∧
                      HasType sig S [] (.extend (effScope t.region) (.region t.region) .empty) t.expr τ_t ∧
                      ValidFrames t.expr = true
  taskComplete    : ∀ h tid τ_t, lookupAssoc S.tasks (h, tid) = some τ_t →
                      ∃ t, lookupTask cfg.tasks tid = some t ∧ t.region = h
  activeTaskScope : ∀ t ∈ cfg.tasks, ¬ IsValue t.expr →
                      lookupRegion cfg.regions t.region = some .activeScope
  stFrameMain     : ∀ h, lookupRegion cfg.regions h = some (.activeSt none) →
                      countFrame false h cfg.main = 1 ∧ tasksFrameSum false h cfg.tasks = 0
  stFrameTask     : ∀ h tid, lookupRegion cfg.regions h = some (.activeSt (some tid)) →
                      countFrame false h cfg.main = 0 ∧ tasksFrameSum false h cfg.tasks = 1 ∧
                      ∀ t ∈ cfg.tasks, countFrame false h t.expr ≥ 1 → t.tid = tid
  stFrameInactive : ∀ h, (∀ owner, lookupRegion cfg.regions h ≠ some (.activeSt owner)) →
                      countFrame false h cfg.main = 0 ∧ tasksFrameSum false h cfg.tasks = 0
  scopeFrameActive : ∀ h, lookupRegion cfg.regions h = some .activeScope →
                      countFrame true h cfg.main + tasksFrameSum true h cfg.tasks = 1
  scopeFrameInactive : ∀ h, lookupRegion cfg.regions h ≠ some .activeScope →
                      countFrame true h cfg.main = 0 ∧ tasksFrameSum true h cfg.tasks = 0
  rankUpper       : ∀ id, id < cfg.nextTid → rank id < rankBound
  rankOut         : ∀ id, cfg.nextTid ≤ id → rankBound ≤ rank id
  taskRefOrder    : ∀ t ∈ cfg.tasks, ∀ x, hasTaskRef x t.expr = true → rank x < rank t.tid
  heapRefOrder    : ∀ h addr v myTid x,
                      lookupRegion cfg.regions h = some (.activeSt (some myTid)) →
                      lookupHeap cfg.heap h addr = some v →
                      hasTaskRef x v = true → rank x < rank myTid
  nurseryOrder    : ∀ parent ∈ cfg.tasks, ∀ h, countFrame true h parent.expr ≥ 1 →
                      ∀ child ∈ cfg.tasks, child.region = h → rank child.tid < rank parent.tid

abbrev WfConfig (sig : EffSig) (S : StoreCtx) (cfg : Config) (τ : CoreTy) : Prop :=
  ∃ rank rankBound, WfConfigProps sig S cfg τ rank rankBound

/-- Every closed source expression (`NoActiveFrames prog = true`) typed under `/ {}`
    initializes a well-formed runtime configuration `initConfig prog`. -/
theorem initConfig_wf {sig : EffSig} {prog : CoreExpr} {τ : CoreTy}
    (hSource : NoActiveFrames prog = true)
    (ht : HasType sig emptyStore [] .empty prog τ) :
    WfConfig sig emptyStore (initConfig prog) τ := by
  refine ⟨fun _ => 1, 1, ?_⟩
  exact
    { mainTy := ht
      mainFrames := noActiveFrames_validFrames hSource
      regBound := fun _ h => by cases h
      regTableBound := fun _ h => by cases h
      regOwnerBound := fun _ _ h => by cases h
      refBound := fun _ h => by cases h
      heapRegBound := fun _ h => by cases h
      heapAddrBound := fun _ h => by cases h
      heapTyped := fun _ _ _ h => by cases h
      taskStoreBound := fun _ h => by cases h
      tasksNodup := .nil
      taskPoolBound := fun _ h => by cases h
      taskTyped := fun _ h => by cases h
      taskComplete := fun _ _ _ h => by cases h
      activeTaskScope := fun _ h => by cases h
      stFrameMain := fun _ h => by cases h
      stFrameTask := fun _ _ h => by cases h
      stFrameInactive := fun h _ => ⟨noActiveFrames_countFrame_zero false h hSource, rfl⟩
      scopeFrameActive := fun _ h => by cases h
      scopeFrameInactive := fun h _ => ⟨noActiveFrames_countFrame_zero true h hSource, rfl⟩
      rankUpper := fun _ h => by cases h
      rankOut := fun _ _ => Nat.le_refl 1
      taskRefOrder := fun _ h => by cases h
      heapRefOrder := fun _ _ _ _ _ h => by cases h
      nurseryOrder := fun _ h => by cases h }

private theorem WfConfigProps.activeSt_main {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound) {h : Nat}
    (hPos : countFrame false h cfg.main ≥ 1) :
    lookupRegion cfg.regions h = some (.activeSt none) := by
  cases hReg : lookupRegion cfg.regions h with
  | none =>
    have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).1; omega
  | some st =>
    cases st with
    | activeSt owner =>
      cases owner with
      | none => rfl
      | some tid =>
        have := (hwf.stFrameTask h tid hReg).1; omega
    | activeScope =>
      have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).1; omega
    | retired =>
      have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).1; omega

private theorem WfConfigProps.activeSt_task {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound) {t : TaskEntry} {h : Nat}
    (htMem : t ∈ cfg.tasks)
    (hPos : countFrame false h t.expr ≥ 1) :
    lookupRegion cfg.regions h = some (.activeSt (some t.tid)) := by
  have hSumPos : tasksFrameSum false h cfg.tasks ≥ 1 :=
    Nat.le_trans hPos (tasksFrameSum_mem_le false h htMem)
  cases hReg : lookupRegion cfg.regions h with
  | none =>
    have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).2; omega
  | some st =>
    cases st with
    | activeSt owner =>
      cases owner with
      | none =>
        have := (hwf.stFrameMain h hReg).2; omega
      | some tid =>
        have hEq := (hwf.stFrameTask h tid hReg).2.2 t htMem hPos
        subst hEq; rfl
    | activeScope =>
      have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).2; omega
    | retired =>
      have := (hwf.stFrameInactive h (fun _ => by simp [hReg])).2; omega

private theorem WfConfigProps.activeScope_of_main_pos {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound) {h : Nat}
    (hPos : countFrame true h cfg.main ≥ 1) :
    lookupRegion cfg.regions h = some .activeScope := by
  by_cases hEq : lookupRegion cfg.regions h = some .activeScope
  · exact hEq
  · have := (hwf.scopeFrameInactive h hEq).1; omega

private theorem WfConfigProps.activeScope_of_task_pos {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound) {t : TaskEntry} {h : Nat}
    (htMem : t ∈ cfg.tasks)
    (hPos : countFrame true h t.expr ≥ 1) :
    lookupRegion cfg.regions h = some .activeScope := by
  have hSumPos : tasksFrameSum true h cfg.tasks ≥ 1 :=
    Nat.le_trans hPos (tasksFrameSum_mem_le true h htMem)
  by_cases hEq : lookupRegion cfg.regions h = some .activeScope
  · exact hEq
  · have := (hwf.scopeFrameInactive h hEq).2; omega

private theorem exists_min_nonValue_task (rank : Nat → Nat) :
    ∀ (L : List TaskEntry), (∃ t ∈ L, ¬ IsValue t.expr) →
      ∃ t ∈ L, ¬ IsValue t.expr ∧ ∀ u ∈ L, rank u.tid < rank t.tid → IsValue u.expr
  | [], ⟨_, hMem, _⟩ => by cases hMem
  | hd :: tl, hEx => by
    by_cases hTl : ∃ t ∈ tl, ¬ IsValue t.expr
    · obtain ⟨t, hMemT, hNotValT, hMinT⟩ := exists_min_nonValue_task rank tl hTl
      by_cases hHdVal : isValueB hd.expr = true
      · refine ⟨t, .tail _ hMemT, hNotValT, fun u hu hLt => ?_⟩
        rcases List.mem_cons.mp hu with rfl | huTl
        · exact isValue_iff_isValueB.mpr hHdVal
        · exact hMinT u huTl hLt
      · have hHdNotVal : ¬ IsValue hd.expr := fun hv => hHdVal (isValue_iff_isValueB.mp hv)
        by_cases hCmp : rank hd.tid < rank t.tid
        · refine ⟨hd, .head _, hHdNotVal, fun u hu hLt => ?_⟩
          rcases List.mem_cons.mp hu with rfl | huTl
          · exact False.elim (Nat.lt_irrefl _ hLt)
          · exact hMinT u huTl (Nat.lt_trans hLt hCmp)
        · refine ⟨t, .tail _ hMemT, hNotValT, fun u hu hLt => ?_⟩
          rcases List.mem_cons.mp hu with rfl | huTl
          · exact False.elim (hCmp hLt)
          · exact hMinT u huTl hLt
    · rcases hEx with ⟨t, hMem, hNotVal⟩
      rcases List.mem_cons.mp hMem with rfl | hMemTl
      · refine ⟨t, .head _, hNotVal, fun u hu hLt => ?_⟩
        rcases List.mem_cons.mp hu with rfl | huTl
        · exact False.elim (Nat.lt_irrefl _ hLt)
        · by_cases huVal : isValueB u.expr = true
          · exact isValue_iff_isValueB.mpr huVal
          · exact False.elim (hTl ⟨u, huTl, fun hv => huVal (isValue_iff_isValueB.mp hv)⟩)
      · exact False.elim (hTl ⟨t, hMemTl, hNotVal⟩)

private theorem activeSt_FromCtx {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound)
    {owner : Option Nat} {e : CoreExpr} {ε_thr ε_in : Row CoreTy}
    {ctx : EvalCtx} {focus : CoreExpr} {h : Nat}
    (hOwner : (owner = none ∧ e = cfg.main ∧ ε_thr = .empty) ∨
      (∃ tid t, owner = some tid ∧ t ∈ cfg.tasks ∧ t.tid = tid ∧ e = t.expr ∧
        ε_thr = .extend (effScope t.region) (.region t.region) .empty))
    (heq : e = ctx.plug focus)
    (hlkIn : LookupRow (effSt h) ε_in (.region h))
    (hProp : LookupRow (effSt h) ε_in (.region h) →
      LookupRow (effSt h) ε_thr (.region h) ∨ ctx.hasStFrame h = true) :
    lookupRegion cfg.regions h = some (.activeSt owner) := by
  have hHasFr : ctx.hasStFrame h = true := by
    rcases hProp hlkIn with hOut | hFr
    · rcases hOwner with ⟨_, _, hε⟩ | ⟨_, t, _, _, _, _, hε⟩
      · rw [hε] at hOut; cases hOut
      · rw [hε] at hOut
        rcases LookupRow.extend_inv hOut with ⟨hStr, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (effSt_ne_effScope h t.region hStr)
        · cases hEmp
    · exact hFr
  have hPos : countFrame false h e ≥ 1 := by
    rw [heq, countFrame_plug]
    have := hasStFrame_count_pos hHasFr
    omega
  rcases hOwner with ⟨rfl, hEq, _⟩ | ⟨_, t, rfl, htMem, rfl, rfl, _⟩
  · rw [hEq] at hPos
    exact hwf.activeSt_main hPos
  · exact hwf.activeSt_task htMem hPos

private theorem activeScope_FromCtx {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound)
    {owner : Option Nat} {e : CoreExpr} {ε_thr ε_in : Row CoreTy}
    {ctx : EvalCtx} {focus : CoreExpr} {h : Nat}
    (hOwner : (owner = none ∧ e = cfg.main ∧ ε_thr = .empty) ∨
      (∃ tid t, owner = some tid ∧ t ∈ cfg.tasks ∧ t.tid = tid ∧ e = t.expr ∧ ¬ IsValue t.expr ∧
        ε_thr = .extend (effScope t.region) (.region t.region) .empty))
    (heq : e = ctx.plug focus)
    (hlkIn : LookupRow (effScope h) ε_in (.region h))
    (hProp : LookupRow (effScope h) ε_in (.region h) →
      LookupRow (effScope h) ε_thr (.region h) ∨ ctx.hasScopeFrame h = true) :
    lookupRegion cfg.regions h = some .activeScope := by
  rcases hProp hlkIn with hOut | hFr
  · rcases hOwner with ⟨_, _, hε⟩ | ⟨_, t, _, htMem, _, _, hNotVal, hε⟩
    · rw [hε] at hOut; cases hOut
    · rw [hε] at hOut
      rcases LookupRow.extend_inv hOut with ⟨hStr, _⟩ | ⟨_, hEmp⟩
      · have hEqH : h = t.region := effScope_injective hStr
        subst hEqH
        exact hwf.activeTaskScope t htMem hNotVal
      · cases hEmp
  · have hPos : countFrame true h e ≥ 1 := by
      rw [heq, countFrame_plug]
      have := hasScopeFrame_count_pos hFr
      omega
    rcases hOwner with ⟨rfl, hEq, _⟩ | ⟨_, t, rfl, htMem, _, rfl, _, _⟩
    · rw [hEq] at hPos
      exact hwf.activeScope_of_main_pos hPos
    · exact hwf.activeScope_of_task_pos htMem hPos

private theorem thread_progress_step {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound)
    (owner : Option Nat) (e : CoreExpr) (ε_thr : Row CoreTy) (τ_thr : CoreTy)
    (ht : HasType sig S [] ε_thr e τ_thr)
    (hOwner : match owner with
      | none => e = cfg.main ∧ ε_thr = .empty ∧ (∀ u ∈ cfg.tasks, IsValue u.expr)
      | some tid => ∃ t ∈ cfg.tasks, t.tid = tid ∧ e = t.expr ∧ ¬ IsValue t.expr ∧
          ε_thr = .extend (effScope t.region) (.region t.region) .empty ∧
          (∀ u ∈ cfg.tasks, rank u.tid < rank tid → IsValue u.expr)) :
    IsValue e ∨ ∃ st' e', ThreadStep owner cfg e st' e' := by
  cases progress_with_effects ht with
  | val hv => exact .inl hv
  | step hs => exact .inr ⟨cfg, _, .pureStep hs⟩
  | performActive eff v ctx _ hu _ hlk =>
    cases owner with
    | none => rw [hOwner.2.1] at hlk; cases hlk
    | some tid =>
      obtain ⟨t, _, _, _, _, hε, _⟩ := hOwner
      rw [hε] at hlk
      rcases LookupRow.extend_inv hlk with ⟨hEq, _⟩ | ⟨_, hEmpty⟩
      · exact False.elim (userEff_ne_effScope hu t.region hEq)
      · cases hEmpty
  | regionActive ctx focus hRed =>
    have hOwnerSt : (owner = none ∧ ctx.plug focus = cfg.main ∧ ε_thr = .empty) ∨
        (∃ tid t, owner = some tid ∧ t ∈ cfg.tasks ∧ t.tid = tid ∧ ctx.plug focus = t.expr ∧
          ε_thr = .extend (effScope t.region) (.region t.region) .empty) := by
      cases owner with
      | none => exact .inl ⟨rfl, hOwner.1, hOwner.2.1⟩
      | some tid =>
        obtain ⟨t, hm, h1, h2, _, h3, _⟩ := hOwner
        exact .inr ⟨tid, t, rfl, hm, h1, h2, h3⟩
    have hOwnerSc : (owner = none ∧ ctx.plug focus = cfg.main ∧ ε_thr = .empty) ∨
        (∃ tid t, owner = some tid ∧ t ∈ cfg.tasks ∧ t.tid = tid ∧ ctx.plug focus = t.expr ∧ ¬ IsValue t.expr ∧
          ε_thr = .extend (effScope t.region) (.region t.region) .empty) := by
      cases owner with
      | none => exact .inl ⟨rfl, hOwner.1, hOwner.2.1⟩
      | some tid =>
        obtain ⟨t, hm, h1, h2, hnv, h3, _⟩ := hOwner
        exact .inr ⟨tid, t, rfl, hm, h1, h2, hnv, h3⟩
    obtain ⟨ε_in, τ_in, hd⟩ := EvalCtx.decomp_typing ht
    cases hRed with
    | runSt fnExpr =>
      exact .inr ⟨_, _, .runStEnter⟩
    | asyncScope fnExpr =>
      exact .inr ⟨_, _, .asyncScopeEnter⟩
    | @stFrame h v hvv =>
      have hPos : countFrame false h (ctx.plug (.stFrame h v)) ≥ 1 := by
        rw [countFrame_plug]; simp [countFrame]; omega
      have hReg : lookupRegion cfg.regions h = some (.activeSt owner) := by
        cases owner with
        | none =>
          rw [hOwner.1] at hPos
          exact hwf.activeSt_main hPos
        | some tid =>
          obtain ⟨t, htMem, rfl, hEqE, _, _, _⟩ := hOwner
          rw [hEqE] at hPos
          exact hwf.activeSt_task htMem hPos
      exact .inr ⟨_, _, .stFrameExit hvv hReg⟩
    | @refNew h v hvv =>
      obtain ⟨_, _, hlkIn, _, _⟩ := refNew_token_inversion hd.focusTy
      have hReg := activeSt_FromCtx hwf (owner := owner) hOwnerSt rfl hlkIn (hd.activeStProp h)
      exact .inr ⟨_, _, .refNewStep hvv hReg⟩
    | refGet h addr =>
      obtain ⟨τ_cell, _, hlkIn, hAssoc, _⟩ := refGet_loc_inversion hd.focusTy
      have hReg := activeSt_FromCtx hwf (owner := owner) hOwnerSt rfl hlkIn (hd.activeStProp h)
      obtain ⟨v_cell, hHeapLk, _, _, _⟩ := hwf.heapTyped h addr τ_cell hAssoc
      exact .inr ⟨_, _, .refGetStep hReg hHeapLk⟩
    | @refSet h addr v hvv =>
      obtain ⟨τ_cell, _, hlkIn, hAssoc, _, _⟩ := refSet_loc_inversion hd.focusTy
      have hReg := activeSt_FromCtx hwf (owner := owner) hOwnerSt rfl hlkIn (hd.activeStProp h)
      obtain ⟨oldV, hHeapLk, _, _, _⟩ := hwf.heapTyped h addr τ_cell hAssoc
      exact .inr ⟨_, _, .refSetStep hvv hReg hHeapLk⟩
    | @spawn h vThunk hvv =>
      obtain ⟨_, _, _, hlkIn, _, _, _, _⟩ := spawn_token_inversion hd.focusTy
      have hReg := activeScope_FromCtx hwf (owner := owner) hOwnerSc rfl hlkIn (hd.activeScopeProp h)
      exact .inr ⟨_, _, .spawnStep hvv hReg⟩
    | awaitTask h targetTid =>
      obtain ⟨τ_task, _, hlkIn, hAssoc, _⟩ := awaitTask_ref_inversion hd.focusTy
      have hReg := activeScope_FromCtx hwf (owner := owner) hOwnerSc rfl hlkIn (hd.activeScopeProp h)
      obtain ⟨t_target, hTargetLk, _⟩ := hwf.taskComplete h targetTid τ_task hAssoc
      obtain ⟨hTargetMem, hTargetTidEq⟩ := lookupTask_mem hTargetLk
      have hTargetVal : IsValue t_target.expr := by
        cases owner with
        | none => exact hOwner.2.2 t_target hTargetMem
        | some tid =>
          obtain ⟨t, htMem, rfl, hEqE, _, _, hMin⟩ := hOwner
          have hHasRef : hasTaskRef targetTid t.expr = true := by
            rw [← hEqE, hasTaskRef_plug]
            simp [hasTaskRef]
          have hRankLt : rank t_target.tid < rank t.tid := by
            rw [hTargetTidEq]
            exact hwf.taskRefOrder t htMem targetTid hHasRef
          exact hMin t_target hTargetMem hRankLt
      exact .inr ⟨_, _, .awaitTaskStep hReg hTargetLk hTargetVal⟩
    | @scopeFrame h v hvv =>
      have hPos : countFrame true h (ctx.plug (.scopeFrame h v)) ≥ 1 := by
        rw [countFrame_plug]; simp [countFrame]; omega
      have hReg : lookupRegion cfg.regions h = some .activeScope := by
        cases owner with
        | none =>
          rw [hOwner.1] at hPos
          exact hwf.activeScope_of_main_pos hPos
        | some tid =>
          obtain ⟨t, htMem, _, hEqE, _, _, _⟩ := hOwner
          rw [hEqE] at hPos
          exact hwf.activeScope_of_task_pos htMem hPos
      have hChildrenDone : ∀ child ∈ cfg.tasks, child.region = h → IsValue child.expr := by
        intro child hChildMem hChildReg
        cases owner with
        | none => exact hOwner.2.2 child hChildMem
        | some tid =>
          obtain ⟨t, htMem, rfl, hEqE, _, _, hMin⟩ := hOwner
          rw [hEqE] at hPos
          have hRankLt := hwf.nurseryOrder t htMem h hPos child hChildMem hChildReg
          exact hMin child hChildMem hRankLt
      exact .inr ⟨_, _, .scopeFrameExit hvv hReg hChildrenDone⟩

/-- **Concurrent Configuration Progress (`config_progress`)**:
    Every well-formed configuration `WfConfig sig S cfg τ` is **either** completely evaluated
    (`IsValue cfg.main` and all spawned fibers `t ∈ cfg.tasks` satisfy `IsValue t.expr`),
    **or** takes a concurrent `ConfigStep cfg cfg'` — never deadlocking on `awaitTask` /
    `asyncScope` join barriers and **never faulting on a `.retired` `St<h>` or `AsyncScope<h>` region**! -/
theorem config_progress {sig : EffSig} {S : StoreCtx} {cfg : Config} {τ : CoreTy}
    (hwf0 : WfConfig sig S cfg τ) :
    (IsValue cfg.main ∧ ∀ t ∈ cfg.tasks, IsValue t.expr) ∨ ∃ cfg', ConfigStep cfg cfg' := by
  obtain ⟨rank, rankBound, hwf⟩ := hwf0
  by_cases hAnyTask : ∃ t ∈ cfg.tasks, ¬ IsValue t.expr
  · obtain ⟨t, htMem, htNotVal, hMin⟩ := exists_min_nonValue_task rank cfg.tasks hAnyTask
    have htkLk : lookupTask cfg.tasks t.tid = some t := (hwf.taskPoolBound t htMem).2
    obtain ⟨τ_t, _, htTy, _⟩ := hwf.taskTyped t htMem
    rcases thread_progress_step hwf (some t.tid) t.expr
      (.extend (effScope t.region) (.region t.region) .empty) τ_t htTy
      ⟨t, htMem, rfl, rfl, htNotVal, rfl, hMin⟩ with hv | ⟨st', expr', hts⟩
    · exact False.elim (htNotVal hv)
    · exact .inr ⟨_, .stepTask htkLk hts⟩
  · have hAllDone : ∀ t ∈ cfg.tasks, IsValue t.expr := by
      intro t htMem
      by_cases hv : isValueB t.expr = true
      · exact isValue_iff_isValueB.mpr hv
      · exact False.elim (hAnyTask ⟨t, htMem, fun h => hv (isValue_iff_isValueB.mp h)⟩)
    rcases thread_progress_step hwf none cfg.main .empty τ hwf.mainTy
      ⟨rfl, rfl, hAllDone⟩ with hvMain | ⟨st', main', hts⟩
    · exact .inl ⟨hvMain, hAllDone⟩
    · exact .inr ⟨_, .stepMain hts⟩

/-! ### Concurrent Configuration Subject Reduction (`config_preservation`) & Full `effect_soundness` -/

theorem tasksFrameSum_unique_pos (isScope : Bool) (h : Nat) :
    ∀ {tasks : List TaskEntry} {t₁ t₂ : TaskEntry},
      t₁ ∈ tasks → t₂ ∈ tasks →
      tasksFrameSum isScope h tasks ≤ 1 →
      countFrame isScope h t₁.expr ≥ 1 →
      countFrame isScope h t₂.expr ≥ 1 →
      t₁ = t₂
  | [], _, _, ht₁, _, _, _, _ => by cases ht₁
  | hd :: tl, t₁, t₂, ht₁, ht₂, hSum, hPos₁, hPos₂ => by
    rcases List.mem_cons.mp ht₁ with rfl | h1tl
    · rcases List.mem_cons.mp ht₂ with rfl | h2tl
      · rfl
      · have := tasksFrameSum_mem_le isScope h h2tl
        simp only [tasksFrameSum] at hSum; omega
    · rcases List.mem_cons.mp ht₂ with rfl | h2tl
      · have := tasksFrameSum_mem_le isScope h h1tl
        simp only [tasksFrameSum] at hSum; omega
      · refine tasksFrameSum_unique_pos isScope h h1tl h2tl ?_ hPos₁ hPos₂
        simp only [tasksFrameSum] at hSum; omega

def applyThreadExpr (cfg : Config) (owner : Option Nat) (e' : CoreExpr) : Config :=
  { cfg with
      main  := match owner with | none => e' | some _ => cfg.main
      tasks := match owner with | none => cfg.tasks | some tid => updateTaskExpr cfg.tasks tid e' }

@[simp] theorem applyThreadExpr_heap (cfg : Config) (owner : Option Nat) (e' : CoreExpr) :
    (applyThreadExpr cfg owner e').heap = cfg.heap := rfl

@[simp] theorem applyThreadExpr_regions (cfg : Config) (owner : Option Nat) (e' : CoreExpr) :
    (applyThreadExpr cfg owner e').regions = cfg.regions := rfl

@[simp] theorem applyThreadExpr_nextRegion (cfg : Config) (owner : Option Nat) (e' : CoreExpr) :
    (applyThreadExpr cfg owner e').nextRegion = cfg.nextRegion := rfl

@[simp] theorem applyThreadExpr_nextAddr (cfg : Config) (owner : Option Nat) (e' : CoreExpr) :
    (applyThreadExpr cfg owner e').nextAddr = cfg.nextAddr := rfl

@[simp] theorem applyThreadExpr_nextTid (cfg : Config) (owner : Option Nat) (e' : CoreExpr) :
    (applyThreadExpr cfg owner e').nextTid = cfg.nextTid := rfl

theorem threadStep_not_isValue {owner : Option Nat} {cfg st' : Config} {e e' : CoreExpr}
    (hts : ThreadStep owner cfg e st' e') : ¬ IsValue e := by
  intro hv
  have hb : isValueB e = true := isValue_iff_isValueB.mp hv
  cases hts with
  | pureStep hs => rw [step_not_isValueB hs] at hb; cases hb
  | runStEnter => rw [isValueB_plug_false (focus := .runSt _) rfl] at hb; cases hb
  | stFrameExit _ _ => rw [isValueB_plug_false (focus := .stFrame _ _) rfl] at hb; cases hb
  | refNewStep _ _ => rw [isValueB_plug_false (focus := .refNew _ _) rfl] at hb; cases hb
  | refGetStep _ _ => rw [isValueB_plug_false (focus := .refGet _) rfl] at hb; cases hb
  | refSetStep _ _ _ => rw [isValueB_plug_false (focus := .refSet _ _) rfl] at hb; cases hb
  | asyncScopeEnter => rw [isValueB_plug_false (focus := .asyncScope _) rfl] at hb; cases hb
  | scopeFrameExit _ _ _ => rw [isValueB_plug_false (focus := .scopeFrame _ _) rfl] at hb; cases hb
  | spawnStep _ _ => rw [isValueB_plug_false (focus := .spawn _ _) rfl] at hb; cases hb
  | awaitTaskStep _ _ _ => rw [isValueB_plug_false (focus := .awaitTask _) rfl] at hb; cases hb

private theorem WfConfigProps.replaceThreadSameStore {sig S cfg τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound)
    {owner : Option Nat} {e e' : CoreExpr} {ε_thr : Row CoreTy} {τ_thr : CoreTy}
    (hNotValE : ¬ IsValue e)
    (hOwner : match owner with
      | none => e = cfg.main ∧ ε_thr = .empty ∧ τ_thr = τ
      | some tid => ∃ t, lookupTask cfg.tasks tid = some t ∧ e = t.expr ∧
          ε_thr = .extend (effScope t.region) (.region t.region) .empty ∧
          lookupAssoc S.tasks (t.region, tid) = some τ_thr)
    (ht' : HasType sig S [] ε_thr e' τ_thr)
    (hvf' : ValidFrames e' = true)
    (hCount : ∀ isScope target, countFrame isScope target e' = countFrame isScope target e)
    (hRefOrd : ∀ tid, owner = some tid → ∀ x, hasTaskRef x e' = true → rank x < rank tid) :
    WfConfigProps sig S (applyThreadExpr cfg owner e') τ rank rankBound := by
  have hMainCount : ∀ isScope h,
      countFrame isScope h (applyThreadExpr cfg owner e').main = countFrame isScope h cfg.main := by
    intro isScope h
    cases owner with
    | none => simp only [applyThreadExpr, hCount, hOwner.1]
    | some _ => rfl
  have hTaskSum : ∀ isScope h,
      tasksFrameSum isScope h (applyThreadExpr cfg owner e').tasks = tasksFrameSum isScope h cfg.tasks := by
    intro isScope h
    cases owner with
    | none => rfl
    | some tid =>
      obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
      obtain ⟨_, hTidEq⟩ := lookupTask_mem hLk
      have hLkT : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
      have hUp := tasksFrameSum_updateTaskExpr isScope h (e' := e') hLkT
      rw [hTidEq, ← hEqE, hCount isScope h] at hUp
      simp only [applyThreadExpr]
      omega
  refine
    { mainTy := by
        cases owner with
        | none => simp only [applyThreadExpr]; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
        | some _ => exact hwf.mainTy
      mainFrames := by
        cases owner with
        | none => exact hvf'
        | some _ => exact hwf.mainFrames
      regBound := hwf.regBound
      regTableBound := hwf.regTableBound
      regOwnerBound := hwf.regOwnerBound
      refBound := hwf.refBound
      heapRegBound := hwf.heapRegBound
      heapAddrBound := hwf.heapAddrBound
      heapTyped := hwf.heapTyped
      taskStoreBound := hwf.taskStoreBound
      tasksNodup := by
        cases owner with
        | none => exact hwf.tasksNodup
        | some tid =>
          simp only [applyThreadExpr, updateTaskExpr_map_tid]
          exact hwf.tasksNodup
      taskPoolBound := by
        intro u hu
        cases owner with
        | none => exact hwf.taskPoolBound u hu
        | some tid =>
          simp only [applyThreadExpr] at hu ⊢
          rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
          · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
            have hL' : lookupTask cfg.tasks tid = some t₀ := by rwa [← ht₀Tid]
            exact ⟨hB, by simpa [ht₀Tid] using lookupTask_updateTaskExpr_same (e' := e') hL'⟩
          · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
            exact ⟨hB, by rw [lookupTask_updateTaskExpr_other huNe]; exact hL⟩
      taskTyped := by
        intro u hu
        cases owner with
        | none => exact hwf.taskTyped u hu
        | some tid =>
          simp only [applyThreadExpr] at hu
          obtain ⟨t, hLk, _, hε, hAssoc⟩ := hOwner
          rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
          · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
            rw [ht₀Tid] at hL0
            have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
            subst hEqT
            rw [hε] at ht'
            exact ⟨τ_thr, by simpa [ht₀Tid] using hAssoc, ht', hvf'⟩
          · exact hwf.taskTyped u huMem
      taskComplete := by
        intro h tid₀ τ_t hAssoc
        obtain ⟨t₀, hLk₀, hReg₀⟩ := hwf.taskComplete h tid₀ τ_t hAssoc
        cases owner with
        | none => exact ⟨t₀, hLk₀, hReg₀⟩
        | some tid =>
          simp only [applyThreadExpr]
          by_cases hEq : tid₀ = tid
          · subst hEq
            exact ⟨{ t₀ with expr := e' }, lookupTask_updateTaskExpr_same hLk₀, hReg₀⟩
          · exact ⟨t₀, by rw [lookupTask_updateTaskExpr_other hEq]; exact hLk₀, hReg₀⟩
      activeTaskScope := by
        intro u hu hNotValU
        cases owner with
        | none => exact hwf.activeTaskScope u hu hNotValU
        | some tid =>
          simp only [applyThreadExpr] at hu
          obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
          rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
          · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
            rw [ht₀Tid] at hL0
            have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
            subst hEqT
            rw [hEqE] at hNotValE
            exact hwf.activeTaskScope t₀ ht₀Mem hNotValE
          · exact hwf.activeTaskScope u huMem hNotValU
      stFrameMain := by
        intro h hReg
        rw [hMainCount, hTaskSum]
        exact hwf.stFrameMain h hReg
      stFrameTask := by
        intro h tid₀ hReg
        rw [hMainCount, hTaskSum]
        obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h tid₀ hReg
        refine ⟨hcM, hcT, fun u hu hPos => ?_⟩
        cases owner with
        | none => exact hUniq u hu hPos
        | some tid =>
          simp only [applyThreadExpr] at hu
          obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
          rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
          · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
            rw [ht₀Tid] at hL0
            have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
            subst hEqT
            simp only [hCount, hEqE] at hPos
            exact hUniq t₀ ht₀Mem hPos
          · exact hUniq u huMem hPos
      stFrameInactive := by
        intro h hInact
        rw [hMainCount, hTaskSum]
        exact hwf.stFrameInactive h hInact
      scopeFrameActive := by
        intro h hReg
        rw [hMainCount, hTaskSum]
        exact hwf.scopeFrameActive h hReg
      scopeFrameInactive := by
        intro h hInact
        rw [hMainCount, hTaskSum]
        exact hwf.scopeFrameInactive h hInact
      rankUpper := hwf.rankUpper
      rankOut := hwf.rankOut
      taskRefOrder := by
        intro u hu x hRef
        cases owner with
        | none => exact hwf.taskRefOrder u hu x hRef
        | some tid =>
          simp only [applyThreadExpr] at hu
          rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
          · simp only [ht₀Tid]
            exact hRefOrd tid rfl x hRef
          · exact hwf.taskRefOrder u huMem x hRef
      heapRefOrder := hwf.heapRefOrder
      nurseryOrder := by
        intro parent hpMem h hPos child hcMem hcReg
        cases owner with
        | none => exact hwf.nurseryOrder parent hpMem h hPos child hcMem hcReg
        | some tid =>
          simp only [applyThreadExpr] at hpMem hcMem
          obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
          have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h p₀.expr ≥ 1 := by
            rcases mem_updateTaskExpr hwf.tasksNodup hpMem with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpOrigMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT
              simp only [hCount, hEqE] at hPos
              exact ⟨t₀, ht₀Mem, rfl, hPos⟩
            · exact ⟨parent, hpOrigMem, rfl, hPos⟩
          have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h := by
            rcases mem_updateTaskExpr hwf.tasksNodup hcMem with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcOrigMem, _⟩
            · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
            · exact ⟨child, hcOrigMem, rfl, hcReg⟩
          obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
          obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
          rw [← hp₀Tid, ← hc₀Tid]
          exact hwf.nurseryOrder p₀ hp₀Mem h hp₀Pos c₀ hc₀Mem hc₀Reg }

private theorem threadStep_preservation {sig S cfg st' τ rank rankBound}
    (hwf : WfConfigProps sig S cfg τ rank rankBound)
    {owner : Option Nat} {e e' : CoreExpr} {ε_thr : Row CoreTy} {τ_thr : CoreTy}
    (hOwner : match owner with
      | none => e = cfg.main ∧ ε_thr = .empty ∧ τ_thr = τ
      | some tid => ∃ t, lookupTask cfg.tasks tid = some t ∧ e = t.expr ∧
          ε_thr = .extend (effScope t.region) (.region t.region) .empty ∧
          lookupAssoc S.tasks (t.region, tid) = some τ_thr)
    (hts : ThreadStep owner cfg e st' e') :
    ∃ S' rank' rankBound',
      StoreExt S S' ∧
      WfConfigProps sig S' (applyThreadExpr st' owner e') τ rank' rankBound' := by
  have hNotValE : ¬ IsValue e := threadStep_not_isValue hts
  have ht : HasType sig S [] ε_thr e τ_thr := by
    cases owner with
    | none => rw [hOwner.1, hOwner.2.1, hOwner.2.2]; exact hwf.mainTy
    | some tid =>
      obtain ⟨t, hLk, hEqE, hε, hAssoc⟩ := hOwner
      obtain ⟨htMem, htTid⟩ := lookupTask_mem hLk
      obtain ⟨τ_t, hAssoc2, htTy, _⟩ := hwf.taskTyped t htMem
      rw [htTid] at hAssoc2
      have hEqTy : τ_t = τ_thr := Option.some.inj (hAssoc2.symm.trans hAssoc)
      subst hEqTy
      rwa [hEqE, hε]
  have hvf : ValidFrames e = true := by
    cases owner with
    | none => rw [hOwner.1]; exact hwf.mainFrames
    | some tid =>
      obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
      obtain ⟨htMem, _⟩ := lookupTask_mem hLk
      obtain ⟨_, _, _, hvfT⟩ := hwf.taskTyped t htMem
      rwa [hEqE]
  have hExistingRefOrd : ∀ tid, owner = some tid → ∀ x, hasTaskRef x e = true → rank x < rank tid := by
    intro tid hOw x hRef
    subst hOw
    obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
    obtain ⟨htMem, rfl⟩ := lookupTask_mem hLk
    rw [hEqE] at hRef
    exact hwf.taskRefOrder t htMem x hRef
  cases hts with
  | pureStep hs =>
    obtain ⟨hvf', hCount⟩ := step_preserves_validFrames_and_count ht hvf hs
    refine ⟨S, rank, rankBound, StoreExt.refl S,
      hwf.replaceThreadSameStore hNotValE hOwner (preservation ht hs) hvf' hCount ?_⟩
    intro tid hOw x hRef
    exact hExistingRefOrd tid hOw x (step_hasTaskRef_sub hs hRef)
  | @refGetStep ctx h addr v hReg hHeapLk =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨τ_cell, _, _, hAssoc, heq⟩ := refGet_loc_inversion hd.focusTy
    obtain ⟨v_c, hHeapLk2, _, hnfC, hTyC⟩ := hwf.heapTyped h addr τ_cell hAssoc
    have hvEq : v = v_c := Option.some.inj (hHeapLk.symm.trans hHeapLk2)
    subst hvEq
    obtain ⟨hCtxValid, _⟩ := validFrames_plug_nonVal (focus := .refGet (.refLoc h addr)) rfl hvf
    have ht' := hd.replug (StoreExt.refl S) (.conv heq (.subEff (.empty _) hTyC))
    have hvf' := validCtx_replug hCtxValid (noActiveFrames_validFrames hnfC)
    refine ⟨S, rank, rankBound, StoreExt.refl S,
      hwf.replaceThreadSameStore hNotValE hOwner ht' hvf'
        (fun s t => by simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero s t hnfC]) ?_⟩
    intro tid hOw x hRef
    rw [hasTaskRef_plug, Bool.or_eq_true] at hRef
    rcases hRef with hInCtx | hInVal
    · refine hExistingRefOrd tid hOw x ?_
      rw [hasTaskRef_plug]; simp [hInCtx]
    · subst hOw
      exact hwf.heapRefOrder h addr v tid x hReg hHeapLk hInVal
  | @awaitTaskStep ctx h targetTid t_target hReg hTargetLk hTargetVal =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨τ_task, _, _, hAssoc, heq⟩ := awaitTask_ref_inversion hd.focusTy
    obtain ⟨hTargetMem, hTargetTid⟩ := lookupTask_mem hTargetLk
    obtain ⟨t_chk, hLk2, hRegEq⟩ := hwf.taskComplete h targetTid τ_task hAssoc
    have hSameT : t_chk = t_target := Option.some.inj (hLk2.symm.trans hTargetLk)
    rw [hSameT] at hRegEq
    obtain ⟨τ_t', hAssoc2, htTarget, hvfTarget⟩ := hwf.taskTyped t_target hTargetMem
    rw [hRegEq, hTargetTid] at hAssoc2
    have hSameTy : τ_t' = τ_task := Option.some.inj (hAssoc2.symm.trans hAssoc)
    subst hSameTy
    have hnfTarget := isValue_validFrames_noActiveFrames hTargetVal hvfTarget
    obtain ⟨hCtxValid, _⟩ := validFrames_plug_nonVal (focus := .awaitTask (.taskRef h targetTid)) rfl hvf
    have ht' := hd.replug (StoreExt.refl S) (.conv heq (value_any_eff hTargetVal htTarget))
    have hvf' := validCtx_replug hCtxValid (noActiveFrames_validFrames hnfTarget)
    refine ⟨S, rank, rankBound, StoreExt.refl S,
      hwf.replaceThreadSameStore hNotValE hOwner ht' hvf'
        (fun s t => by simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero s t hnfTarget]) ?_⟩
    intro tid hOw x hRef
    rw [hasTaskRef_plug, Bool.or_eq_true] at hRef
    rcases hRef with hInCtx | hInVal
    · refine hExistingRefOrd tid hOw x ?_
      rw [hasTaskRef_plug]; simp [hInCtx]
    · have hTargetLt : rank targetTid < rank tid := by
        refine hExistingRefOrd tid hOw targetTid ?_
        rw [hasTaskRef_plug]; simp [hasTaskRef]
      have hxLt : rank x < rank targetTid := by
        rw [← hTargetTid]
        exact hwf.taskRefOrder t_target hTargetMem x hInVal
      exact Nat.lt_trans hxLt hTargetLt
  | @refSetStep ctx h addr v oldV hv hReg hHeapLk =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨τ_cell, _, _, hAssoc, hvTy, heq⟩ := refSet_loc_inversion hd.focusTy
    obtain ⟨hCtxValid, hSetValid⟩ := validFrames_plug_nonVal (focus := .refSet (.refLoc h addr) v) rfl hvf
    simp only [ValidFrames, isValueB, Bool.true_or, Bool.true_and] at hSetValid
    have hnfV := isValue_validFrames_noActiveFrames hv hSetValid
    have hvPure : HasType sig S [] .empty v τ_cell := value_any_eff hv hvTy
    have ht' := hd.replug (StoreExt.refl S) (.conv heq .unit)
    have hvf' : ValidFrames (ctx.plug .unit) = true := validCtx_replug (focus' := .unit) hCtxValid rfl
    have hBase := hwf.replaceThreadSameStore hNotValE hOwner ht' hvf'
      (fun s t => by simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero s t hnfV])
      (fun tid hOw x hRef => by
        rw [hasTaskRef_plug, Bool.or_eq_true] at hRef
        rcases hRef with hInCtx | hInUnit
        · refine hExistingRefOrd tid hOw x ?_
          rw [hasTaskRef_plug]; simp [hInCtx]
        · cases hInUnit)
    have hCfgEq : applyThreadExpr { cfg with heap := updateHeap cfg.heap h addr v } owner (ctx.plug .unit) =
        { applyThreadExpr cfg owner (ctx.plug .unit) with heap := updateHeap cfg.heap h addr v } := by
      cases owner <;> rfl
    rw [hCfgEq]
    refine ⟨S, rank, rankBound, StoreExt.refl S,
      { hBase with
        heapRegBound := by
          intro c hc
          have hSub : ∀ {hp : List HeapCell}, (∀ d ∈ hp, d.region < cfg.nextRegion) →
              ∀ d ∈ updateHeap hp h addr v, d.region < cfg.nextRegion := by
            intro hp hB d hdMem
            induction hp with
            | nil => cases hdMem
            | cons cell tl ih =>
              simp only [updateHeap] at hdMem
              split at hdMem
              · rcases List.mem_cons.mp hdMem with hEq | htl
                · subst hEq; exact hB cell (.head _)
                · exact hB d (.tail _ htl)
              · rcases List.mem_cons.mp hdMem with hEq | htl
                · subst hEq; exact hB d (.head _)
                · exact ih (fun q hq => hB q (.tail _ hq)) htl
          exact hSub hwf.heapRegBound c hc
        heapAddrBound := updateHeap_addr_bound hwf.heapAddrBound
        heapTyped := by
          intro h₀ a₀ τ₀ hAssoc₀
          by_cases hSame : h₀ = h ∧ a₀ = addr
          · rcases hSame with ⟨rfl, rfl⟩
            have hTyEq : τ_cell = τ₀ := Option.some.inj (hAssoc.symm.trans hAssoc₀)
            subst hTyEq
            exact ⟨v, lookupHeap_updateHeap_same hHeapLk, hv, hnfV, hvPure⟩
          · rw [lookupHeap_updateHeap_other hSame]
            exact hwf.heapTyped h₀ a₀ τ₀ hAssoc₀
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          by_cases hSame : h₀ = h ∧ a₀ = addr
          · rcases hSame with ⟨rfl, rfl⟩
            rw [lookupHeap_updateHeap_same hHeapLk] at hHeap₀
            injection hHeap₀ with hvEq; subst hvEq
            have hOwEq : owner = some myTid := by
              have hEqSt := hReg.symm.trans hReg₀
              injection hEqSt with hSt; injection hSt
            refine hExistingRefOrd myTid hOwEq x ?_
            rw [hasTaskRef_plug]; simp [hasTaskRef, hRef₀]
          · rw [lookupHeap_updateHeap_other hSame] at hHeap₀
            exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀ }⟩
  | @refNewStep ctx h v hv hReg =>
    obtain ⟨ε_in, τ_in, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨τ_cell, hInRegs, _, hvTy, heq⟩ := refNew_token_inversion hd.focusTy
    obtain ⟨hCtxValid, hNewValid⟩ := validFrames_plug_nonVal (focus := .refNew (.stToken h) v) rfl hvf
    simp only [ValidFrames, isValueB, Bool.true_or, Bool.true_and] at hNewValid
    have hnfV := isValue_validFrames_noActiveFrames hv hNewValid
    let S' : StoreCtx := { S with refs := ((h, cfg.nextAddr), τ_cell) :: S.refs }
    have hext : StoreExt S S' := by
      refine ⟨fun _ hm => hm, fun k t hlk => ?_, fun _ _ hlk => hlk⟩
      have hLt : k.2 < cfg.nextAddr := (hwf.refBound (k, t) (lookupAssoc_mem hlk)).2
      have hNe : (h, cfg.nextAddr) ≠ k := by intro hbad; rw [← hbad] at hLt; exact Nat.lt_irrefl _ hLt
      simp [S', lookupAssoc, hNe, hlk]
    have hvPure : HasType sig S' [] .empty v τ_cell :=
      (value_any_eff hv hvTy).weakenStore hext
    have hLocTy : HasType sig S' [] ε_in (.refLoc h cfg.nextAddr) τ_in :=
      .conv heq (.refLoc hInRegs (by simp [S', lookupAssoc]))
    have ht' := hd.replug hext hLocTy
    have hvf' : ValidFrames (ctx.plug (.refLoc h cfg.nextAddr)) = true :=
      validCtx_replug (focus' := .refLoc h cfg.nextAddr) hCtxValid rfl
    -- Lift `hwf` to `S'` on unchanged expression first, then replace thread expression & heap
    have hwfS' : WfConfigProps sig S'
        { cfg with
            heap := { region := h, addr := cfg.nextAddr, val := v } :: cfg.heap
            nextAddr := cfg.nextAddr + 1 } τ rank rankBound :=
      { mainTy := hwf.mainTy.weakenStore hext
        mainFrames := hwf.mainFrames
        regBound := hwf.regBound
        regTableBound := hwf.regTableBound
        regOwnerBound := hwf.regOwnerBound
        refBound := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨hInRegs, Nat.lt_succ_self _⟩
          · obtain ⟨h1, h2⟩ := hwf.refBound p htl
            exact ⟨h1, Nat.lt_succ_of_lt h2⟩
        heapRegBound := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact hwf.regBound h hInRegs
          · exact hwf.heapRegBound c htl
        heapAddrBound := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hwf.heapAddrBound c htl)
        heapTyped := by
          intro h₀ a₀ τ₀ hAssoc₀
          simp only [S', lookupAssoc] at hAssoc₀
          by_cases hEq : (h, cfg.nextAddr) = (h₀, a₀)
          · injection hEq with eh ea; subst eh; subst ea
            simp only [↓reduceIte, Option.some.injEq] at hAssoc₀; subst hAssoc₀
            exact ⟨v, by simp [lookupHeap], hv, hnfV, hvPure⟩
          · simp only [hEq, ↓reduceIte] at hAssoc₀
            obtain ⟨v₀, hLk₀, hv₀, hnf₀, hTy₀⟩ := hwf.heapTyped h₀ a₀ τ₀ hAssoc₀
            have hNe' : ¬ (h = h₀ ∧ cfg.nextAddr = a₀) := by
              intro hb; exact hEq (Prod.ext hb.1 hb.2)
            exact ⟨v₀, by simp [lookupHeap, hNe', hLk₀], hv₀, hnf₀, hTy₀.weakenStore hext⟩
        taskStoreBound := hwf.taskStoreBound
        tasksNodup := hwf.tasksNodup
        taskPoolBound := hwf.taskPoolBound
        taskTyped := fun t htM => by
          obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped t htM
          exact ⟨τ_t, hA, hT.weakenStore hext, hF⟩
        taskComplete := hwf.taskComplete
        activeTaskScope := hwf.activeTaskScope
        stFrameMain := hwf.stFrameMain
        stFrameTask := hwf.stFrameTask
        stFrameInactive := hwf.stFrameInactive
        scopeFrameActive := hwf.scopeFrameActive
        scopeFrameInactive := hwf.scopeFrameInactive
        rankUpper := hwf.rankUpper
        rankOut := hwf.rankOut
        taskRefOrder := hwf.taskRefOrder
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          simp only [lookupHeap] at hHeap₀
          by_cases hEq : h = h₀ ∧ cfg.nextAddr = a₀
          · rcases hEq with ⟨rfl, rfl⟩
            simp only [true_and, ↓reduceIte, Option.some.injEq] at hHeap₀; subst hHeap₀
            have hOwEq : owner = some myTid := by
              have hEqSt := hReg.symm.trans hReg₀
              injection hEqSt with hSt; injection hSt
            refine hExistingRefOrd myTid hOwEq x ?_
            rw [hasTaskRef_plug]; simp [hasTaskRef, hRef₀]
          · simp only [hEq, ↓reduceIte] at hHeap₀
            exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
        nurseryOrder := hwf.nurseryOrder }
    refine ⟨S', rank, rankBound, hext,
      hwfS'.replaceThreadSameStore hNotValE
        (by cases owner <;> exact hOwner)
        ht' hvf'
        (fun s t => by simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero s t hnfV])
        (fun tid hOw x hRef => by
          rw [hasTaskRef_plug, Bool.or_eq_true] at hRef
          rcases hRef with hInCtx | hInLoc
          · refine hExistingRefOrd tid hOw x ?_
            rw [hasTaskRef_plug]; simp [hInCtx]
          · cases hInLoc)⟩
  | @stFrameExit ctx h v hv hReg =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨_, _, _, _, _, heq, hBodyTy⟩ := stFrame_inversion hd.focusTy
    obtain ⟨hCtxValid, hFrValid⟩ := validFrames_plug_nonVal (focus := .stFrame h v) rfl hvf
    have ht' := hd.replug (StoreExt.refl S) (.conv heq (value_any_eff hv hBodyTy))
    have hvf' : ValidFrames (ctx.plug v) = true := validCtx_replug (focus' := v) hCtxValid hFrValid
    have hLtReg : h < cfg.nextRegion := by
      have hMem : ∀ {rs : List (Nat × RegionStatus)} {st}, lookupRegion rs h = some st →
          ∃ p ∈ rs, p.1 = h := by
        intro rs st hlk
        induction rs with
        | nil => cases hlk
        | cons hd tl ih =>
          rcases hd with ⟨r, s⟩
          simp only [lookupRegion] at hlk
          split at hlk
          · rename_i hr; exact ⟨(r, s), .head _, hr⟩
          · obtain ⟨p, hp, hpe⟩ := ih hlk; exact ⟨p, .tail _ hp, hpe⟩
      obtain ⟨p, hp, rfl⟩ := hMem hReg
      exact hwf.regTableBound p hp
    have hCountOther : ∀ isScope target, ¬ (isScope = false ∧ target = h) →
        countFrame isScope target (ctx.plug v) = countFrame isScope target (ctx.plug (.stFrame h v)) := by
      intro isScope target hNe
      simp only [countFrame_plug, countFrame]
      cases isScope
      · have hNeT : (h == target) = false := beq_eq_false_iff_ne.mpr (fun he => hNe ⟨rfl, he.symm⟩)
        simp [hNeT]
      · simp
    have hCountHit : countFrame false h (ctx.plug v) + 1 = countFrame false h (ctx.plug (.stFrame h v)) := by
      simp [countFrame_plug, countFrame]; omega
    -- Build `WfConfigProps` directly via `replaceThreadSameStore` on `cfg` for all non-region fields,
    -- then update `regions := setRegion cfg.regions h .retired`!
    let cfg1 := applyThreadExpr { cfg with regions := setRegion cfg.regions h .retired } owner (ctx.plug v)
    refine ⟨S, rank, rankBound, StoreExt.refl S, ?_⟩
    exact
      { mainTy := by
          cases owner with
          | none => simp only [applyThreadExpr]; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
          | some _ => exact hwf.mainTy
        mainFrames := by
          cases owner with
          | none => exact hvf'
          | some _ => exact hwf.mainFrames
        regBound := hwf.regBound
        regTableBound := setRegion_key_bound hLtReg hwf.regTableBound
        regOwnerBound := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          split at hLk₀
          · cases hLk₀
          · exact hwf.regOwnerBound h₀ tid₀ hLk₀
        refBound := hwf.refBound
        heapRegBound := hwf.heapRegBound
        heapAddrBound := hwf.heapAddrBound
        heapTyped := hwf.heapTyped
        taskStoreBound := hwf.taskStoreBound
        tasksNodup := by
          cases owner with
          | none => exact hwf.tasksNodup
          | some _ => simp only [applyThreadExpr, updateTaskExpr_map_tid]; exact hwf.tasksNodup
        taskPoolBound := by
          intro u hu
          cases owner with
          | none => exact hwf.taskPoolBound u hu
          | some tid =>
            simp only [applyThreadExpr] at hu ⊢
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
              have hL' : lookupTask cfg.tasks tid = some t₀ := by rwa [← ht₀Tid]
              exact ⟨hB, by simpa [ht₀Tid] using lookupTask_updateTaskExpr_same hL'⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
              exact ⟨hB, by rw [lookupTask_updateTaskExpr_other huNe]; exact hL⟩
        taskTyped := by
          intro u hu
          cases owner with
          | none => exact hwf.taskTyped u hu
          | some tid =>
            simp only [applyThreadExpr] at hu
            obtain ⟨t, hLk, _, hε, hAssoc⟩ := hOwner
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT; rw [hε] at ht'; exact ⟨τ_thr, by simpa [ht₀Tid] using hAssoc, ht', hvf'⟩
            · exact hwf.taskTyped u huMem
        taskComplete := by
          intro h₀ tid₀ τ_t hAssoc
          obtain ⟨t₀, hLk₀, hReg₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc
          cases owner with
          | none => exact ⟨t₀, hLk₀, hReg₀⟩
          | some tid =>
            simp only [applyThreadExpr]
            by_cases hEq : tid₀ = tid
            · subst hEq; exact ⟨{ t₀ with expr := ctx.plug v }, lookupTask_updateTaskExpr_same hLk₀, hReg₀⟩
            · exact ⟨t₀, by rw [lookupTask_updateTaskExpr_other hEq]; exact hLk₀, hReg₀⟩
        activeTaskScope := by
          intro u hu hNotValU
          rw [applyThreadExpr_regions, lookupRegion_setRegion]
          have hOldScope : lookupRegion cfg.regions u.region = some .activeScope := by
            cases owner with
            | none => exact hwf.activeTaskScope u hu hNotValU
            | some tid =>
              simp only [applyThreadExpr] at hu
              obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
                subst hEqT; rw [hEqE] at hNotValE
                exact hwf.activeTaskScope t₀ ht₀Mem hNotValE
              · exact hwf.activeTaskScope u huMem hNotValU
          have hNeH : u.region ≠ h := by
            intro hbad; rw [hbad, hReg] at hOldScope; cases hOldScope
          simp [hNeH, hOldScope]
        stFrameMain := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = false ∧ h₀ = h) := fun hb => hEq hb.2
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
              exact hwf.stFrameMain h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hLk₀
              exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        stFrameTask := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = false ∧ h₀ = h) := fun hb => hEq hb.2
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hLk₀
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
              exact ⟨hcM, hcT, hUniq⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              refine ⟨hcM, by simp only [applyThreadExpr]; omega, fun u hu hPos => ?_⟩
              simp only [applyThreadExpr] at hu
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                simp only [hCountOther false h₀ hNe, hEqE] at hPos
                exact hUniq t₀ ht₀Mem hPos
              · exact hUniq u huMem hPos
        stFrameInactive := by
          intro h₀ hInact
          by_cases hEq : h₀ = h
          · subst hEq
            cases owner with
            | none =>
              obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hReg
              rw [← hOwner.1] at hM
              exact ⟨by simp only [applyThreadExpr]; omega, hT⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE] at hUp
              obtain ⟨hM, hT, _⟩ := hwf.stFrameTask h₀ tid hReg
              exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
          · have hOldInact : ∀ ow, lookupRegion cfg.regions h₀ ≠ some (.activeSt ow) :=
              fun ow hbad => hInact ow (by simp [lookupRegion_setRegion, hEq, hbad])
            have hNe : ¬ (false = false ∧ h₀ = h) := fun hb => hEq hb.2
            obtain ⟨hM, hT⟩ := hwf.stFrameInactive h₀ hOldInact
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
              exact ⟨hM, hT⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        scopeFrameActive := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (true = false ∧ h₀ = h) := by simp
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther true h₀ hNe, hOwner.1]
              exact hwf.scopeFrameActive h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
              have hAct := hwf.scopeFrameActive h₀ hLk₀
              simp only [applyThreadExpr]; omega
        scopeFrameInactive := by
          intro h₀ hInact
          have hOldInact : lookupRegion cfg.regions h₀ ≠ some .activeScope := by
            by_cases hEq : h₀ = h
            · subst hEq; rw [hReg]; simp
            · intro hbad; exact hInact (by simp [lookupRegion_setRegion, hEq, hbad])
          have hNe : ¬ (true = false ∧ h₀ = h) := by simp
          obtain ⟨hM, hT⟩ := hwf.scopeFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            simp only [applyThreadExpr, hCountOther true h₀ hNe, hOwner.1]
            exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
            rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
            exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        rankUpper := hwf.rankUpper
        rankOut := hwf.rankOut
        taskRefOrder := by
          intro u hu x hRef
          cases owner with
          | none => exact hwf.taskRefOrder u hu x hRef
          | some tid =>
            simp only [applyThreadExpr] at hu
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · simp only [ht₀Tid]
              refine hExistingRefOrd tid rfl x ?_
              rw [hasTaskRef_plug] at hRef ⊢; exact hRef
            · exact hwf.taskRefOrder u huMem x hRef
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hReg₀
          split at hReg₀
          · cases hReg₀
          · exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
        nurseryOrder := by
          intro parent hpMem h₀ hPos child hcMem hcReg
          have hNe : ¬ (true = false ∧ h₀ = h) := by simp
          cases owner with
          | none => exact hwf.nurseryOrder parent hpMem h₀ hPos child hcMem hcReg
          | some tid =>
            simp only [applyThreadExpr] at hpMem hcMem
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h₀ p₀.expr ≥ 1 := by
              rcases mem_updateTaskExpr hwf.tasksNodup hpMem with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpOrigMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                simp only [hCountOther true h₀ hNe, hEqE] at hPos
                exact ⟨t₀, ht₀Mem, rfl, hPos⟩
              · exact ⟨parent, hpOrigMem, rfl, hPos⟩
            have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h₀ := by
              rcases mem_updateTaskExpr hwf.tasksNodup hcMem with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcOrigMem, _⟩
              · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
              · exact ⟨child, hcOrigMem, rfl, hcReg⟩
            obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
            obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
            rw [← hp₀Tid, ← hc₀Tid]
            exact hwf.nurseryOrder p₀ hp₀Mem h₀ hp₀Pos c₀ hc₀Mem hc₀Reg }
  | @scopeFrameExit ctx h v hv hReg hChildrenDone =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨_, _, _, _, _, heq, hBodyTy⟩ := scopeFrame_inversion hd.focusTy
    obtain ⟨hCtxValid, hFrValid⟩ := validFrames_plug_nonVal (focus := .scopeFrame h v) rfl hvf
    have ht' := hd.replug (StoreExt.refl S) (.conv heq (value_any_eff hv hBodyTy))
    have hvf' : ValidFrames (ctx.plug v) = true := validCtx_replug (focus' := v) hCtxValid hFrValid
    have hLtReg : h < cfg.nextRegion := by
      have hMem : ∀ {rs : List (Nat × RegionStatus)} {st}, lookupRegion rs h = some st →
          ∃ p ∈ rs, p.1 = h := by
        intro rs st hlk
        induction rs with
        | nil => cases hlk
        | cons hd tl ih =>
          rcases hd with ⟨r, s⟩
          simp only [lookupRegion] at hlk
          split at hlk
          · rename_i hr; exact ⟨(r, s), .head _, hr⟩
          · obtain ⟨p, hp, hpe⟩ := ih hlk; exact ⟨p, .tail _ hp, hpe⟩
      obtain ⟨p, hp, rfl⟩ := hMem hReg
      exact hwf.regTableBound p hp
    have hCountOther : ∀ isScope target, ¬ (isScope = true ∧ target = h) →
        countFrame isScope target (ctx.plug v) = countFrame isScope target (ctx.plug (.scopeFrame h v)) := by
      intro isScope target hNe
      simp only [countFrame_plug, countFrame]
      cases isScope
      · simp
      · have hNeT : (h == target) = false := beq_eq_false_iff_ne.mpr (fun he => hNe ⟨rfl, he.symm⟩)
        simp [hNeT]
    have hCountHit : countFrame true h (ctx.plug v) + 1 = countFrame true h (ctx.plug (.scopeFrame h v)) := by
      simp [countFrame_plug, countFrame]; omega
    refine ⟨S, rank, rankBound, StoreExt.refl S, ?_⟩
    exact
      { mainTy := by
          cases owner with
          | none => simp only [applyThreadExpr]; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
          | some _ => exact hwf.mainTy
        mainFrames := by
          cases owner with
          | none => exact hvf'
          | some _ => exact hwf.mainFrames
        regBound := hwf.regBound
        regTableBound := setRegion_key_bound hLtReg hwf.regTableBound
        regOwnerBound := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          split at hLk₀
          · cases hLk₀
          · exact hwf.regOwnerBound h₀ tid₀ hLk₀
        refBound := hwf.refBound
        heapRegBound := hwf.heapRegBound
        heapAddrBound := hwf.heapAddrBound
        heapTyped := hwf.heapTyped
        taskStoreBound := hwf.taskStoreBound
        tasksNodup := by
          cases owner with
          | none => exact hwf.tasksNodup
          | some _ => simp only [applyThreadExpr, updateTaskExpr_map_tid]; exact hwf.tasksNodup
        taskPoolBound := by
          intro u hu
          cases owner with
          | none => exact hwf.taskPoolBound u hu
          | some tid =>
            simp only [applyThreadExpr] at hu ⊢
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
              have hL' : lookupTask cfg.tasks tid = some t₀ := by rwa [← ht₀Tid]
              exact ⟨hB, by simpa [ht₀Tid] using lookupTask_updateTaskExpr_same hL'⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
              exact ⟨hB, by rw [lookupTask_updateTaskExpr_other huNe]; exact hL⟩
        taskTyped := by
          intro u hu
          cases owner with
          | none => exact hwf.taskTyped u hu
          | some tid =>
            simp only [applyThreadExpr] at hu
            obtain ⟨t, hLk, _, hε, hAssoc⟩ := hOwner
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT; rw [hε] at ht'; exact ⟨τ_thr, by simpa [ht₀Tid] using hAssoc, ht', hvf'⟩
            · exact hwf.taskTyped u huMem
        taskComplete := by
          intro h₀ tid₀ τ_t hAssoc
          obtain ⟨t₀, hLk₀, hReg₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc
          cases owner with
          | none => exact ⟨t₀, hLk₀, hReg₀⟩
          | some tid =>
            simp only [applyThreadExpr]
            by_cases hEq : tid₀ = tid
            · subst hEq; exact ⟨{ t₀ with expr := ctx.plug v }, lookupTask_updateTaskExpr_same hLk₀, hReg₀⟩
            · exact ⟨t₀, by rw [lookupTask_updateTaskExpr_other hEq]; exact hLk₀, hReg₀⟩
        activeTaskScope := by
          intro u hu hNotValU
          rw [applyThreadExpr_regions, lookupRegion_setRegion]
          cases owner with
          | none =>
            have hOldScope := hwf.activeTaskScope u hu hNotValU
            have hNeH : u.region ≠ h := fun hb => hNotValU (hChildrenDone u hu hb)
            simp [hNeH, hOldScope]
          | some tid =>
            simp only [applyThreadExpr] at hu
            obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT; rw [hEqE] at hNotValE
              have hOldScope := hwf.activeTaskScope t₀ ht₀Mem hNotValE
              have hNeH : t₀.region ≠ h := fun hb => hNotValE (hChildrenDone t₀ ht₀Mem hb)
              simp [hNeH, hOldScope]
            · have hOldScope := hwf.activeTaskScope u huMem hNotValU
              have hNeH : u.region ≠ h := fun hb => hNotValU (hChildrenDone u huMem hb)
              simp [hNeH, hOldScope]
        stFrameMain := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = true ∧ h₀ = h) := by simp
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
              exact hwf.stFrameMain h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hLk₀
              exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        stFrameTask := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = true ∧ h₀ = h) := by simp
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hLk₀
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
              exact ⟨hcM, hcT, hUniq⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              refine ⟨hcM, by simp only [applyThreadExpr]; omega, fun u hu hPos => ?_⟩
              simp only [applyThreadExpr] at hu
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                simp only [hCountOther false h₀ hNe, hEqE] at hPos
                exact hUniq t₀ ht₀Mem hPos
              · exact hUniq u huMem hPos
        stFrameInactive := by
          intro h₀ hInact
          have hOldInact : ∀ ow, lookupRegion cfg.regions h₀ ≠ some (.activeSt ow) := by
            intro ow
            by_cases hEq : h₀ = h
            · subst hEq; rw [hReg]; simp
            · intro hbad; exact hInact ow (by simp [lookupRegion_setRegion, hEq, hbad])
          have hNe : ¬ (false = true ∧ h₀ = h) := by simp
          obtain ⟨hM, hT⟩ := hwf.stFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            simp only [applyThreadExpr, hCountOther false h₀ hNe, hOwner.1]
            exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug v) hLkT2
            rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
            exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        scopeFrameActive := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hLk₀
          by_cases hEq : h₀ = h
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (true = true ∧ h₀ = h) := fun hb => hEq hb.2
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther true h₀ hNe, hOwner.1]
              exact hwf.scopeFrameActive h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
              have hAct := hwf.scopeFrameActive h₀ hLk₀
              simp only [applyThreadExpr]; omega
        scopeFrameInactive := by
          intro h₀ hInact
          by_cases hEq : h₀ = h
          · subst hEq
            have hTot := hwf.scopeFrameActive h₀ hReg
            cases owner with
            | none =>
              rw [← hOwner.1] at hTot
              simp only [applyThreadExpr]; omega
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE] at hUp
              simp only [applyThreadExpr]; omega
          · have hOldInact : lookupRegion cfg.regions h₀ ≠ some .activeScope :=
              fun hbad => hInact (by simp [lookupRegion_setRegion, hEq, hbad])
            have hNe : ¬ (true = true ∧ h₀ = h) := fun hb => hEq hb.2
            obtain ⟨hM, hT⟩ := hwf.scopeFrameInactive h₀ hOldInact
            cases owner with
            | none =>
              simp only [applyThreadExpr, hCountOther true h₀ hNe, hOwner.1]
              exact ⟨hM, hT⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
              exact ⟨hM, by simp only [applyThreadExpr]; omega⟩
        rankUpper := hwf.rankUpper
        rankOut := hwf.rankOut
        taskRefOrder := by
          intro u hu x hRef
          cases owner with
          | none => exact hwf.taskRefOrder u hu x hRef
          | some tid =>
            simp only [applyThreadExpr] at hu
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · simp only [ht₀Tid]
              refine hExistingRefOrd tid rfl x ?_
              rw [hasTaskRef_plug] at hRef ⊢; exact hRef
            · exact hwf.taskRefOrder u huMem x hRef
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          rw [applyThreadExpr_regions, lookupRegion_setRegion] at hReg₀
          split at hReg₀
          · cases hReg₀
          · exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
        nurseryOrder := by
          intro parent hpMem h₀ hPos child hcMem hcReg
          by_cases hEq : h₀ = h
          · subst hEq
            have hTot := hwf.scopeFrameActive h₀ hReg
            cases owner with
            | none =>
              have := hCountHit; rw [hOwner.1] at this
              have hParentLe := tasksFrameSum_mem_le true h₀ hpMem
              simp only [applyThreadExpr] at hParentLe
              omega
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug v) hLkT2
              rw [hTidEq, ← hEqE] at hUp
              have hParentLe := tasksFrameSum_mem_le true h₀ hpMem
              simp only [applyThreadExpr] at hParentLe
              omega
          · have hNe : ¬ (true = true ∧ h₀ = h) := fun hb => hEq hb.2
            cases owner with
            | none => exact hwf.nurseryOrder parent hpMem h₀ hPos child hcMem hcReg
            | some tid =>
              simp only [applyThreadExpr] at hpMem hcMem
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h₀ p₀.expr ≥ 1 := by
                rcases mem_updateTaskExpr hwf.tasksNodup hpMem with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpOrigMem, _⟩
                · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                  rw [ht₀Tid] at hL0
                  have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                  subst hEqT
                  simp only [hCountOther true h₀ hNe, hEqE] at hPos
                  exact ⟨t₀, ht₀Mem, rfl, hPos⟩
                · exact ⟨parent, hpOrigMem, rfl, hPos⟩
              have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h₀ := by
                rcases mem_updateTaskExpr hwf.tasksNodup hcMem with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcOrigMem, _⟩
                · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
                · exact ⟨child, hcOrigMem, rfl, hcReg⟩
              obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
              obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
              rw [← hp₀Tid, ← hc₀Tid]
              exact hwf.nurseryOrder p₀ hp₀Mem h₀ hp₀Pos c₀ hc₀Mem hc₀Reg }
  | @runStEnter ctx fnExpr =>
    obtain ⟨ε_in, τ_in, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨ε₀, τ₀, hs₀, _, _, hsub₀, heq₀, hBodyKripke⟩ := runSt_inversion hd.focusTy
    let nr := cfg.nextRegion
    change ∃ S' rank' rankBound',
      StoreExt S S' ∧
      WfConfigProps sig S'
        (applyThreadExpr
          { cfg with
              regions    := (nr, .activeSt owner) :: cfg.regions
              nextRegion := nr + 1 }
          owner
          (ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))))
        τ rank' rankBound'
    have hFresh : nr ∉ S.regs := fun hm => Nat.lt_irrefl nr (hwf.regBound nr hm)
    let S' : StoreCtx := { S with regs := nr :: S.regs }
    have hext : StoreExt S S' := ⟨fun _ hm => .tail _ hm, fun _ _ h => h, fun _ _ h => h⟩
    have hFnTy := hBodyKripke S nr (StoreExt.refl S) hFresh
    have hStepSt : RowSub ε₀ (.extend (effSt nr) (.region nr) ε₀) := by
      have h0 := RowSub.step_wfEffRow (effSt nr) hs₀.rowClosed hs₀.wfEffRow
      rwa [effPayload_effSt nr] at h0
    have hFrameFocusTy : HasType sig S' [] ε_in (.stFrame nr (.app fnExpr (.stToken nr))) τ_in :=
      .conv heq₀ (.subEff hsub₀
        (.stFrame (.head _) hs₀
          (.app (.refl _)
            (.subEff hStepSt hFnTy)
            (.stToken (.head _)))))
    have ht' := hd.replug hext hFrameFocusTy
    obtain ⟨hCtxValid, hnfFn⟩ := validFrames_plug_nonVal (focus := .runSt fnExpr) rfl hvf
    have hFocusValid : ValidFrames (.stFrame nr (.app fnExpr (.stToken nr))) = true := by
      simp [ValidFrames, NoActiveFrames, noActiveFrames_validFrames hnfFn]
    have hvf' := validCtx_replug hCtxValid hFocusValid
    have hNoneBefore : lookupRegion cfg.regions nr = none :=
      lookupRegion_none_of_ge hwf.regTableBound (Nat.le_refl nr)
    obtain ⟨hStMain0, hStTask0⟩ := hwf.stFrameInactive nr (fun _ => by simp [hNoneBefore])
    have hCountOther : ∀ isScope target, ¬ (isScope = false ∧ target = nr) →
        countFrame isScope target (ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) =
          countFrame isScope target (ctx.plug (.runSt fnExpr)) := by
      intro isScope target hNe
      simp only [countFrame_plug, countFrame, noActiveFrames_countFrame_zero isScope target hnfFn]
      cases isScope
      · have hNeT : (nr == target) = false := beq_eq_false_iff_ne.mpr (fun he => hNe ⟨rfl, he.symm⟩)
        simp [hNeT]
      · simp
    have hCountHit :
        countFrame false nr (ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) =
          countFrame false nr (ctx.plug (.runSt fnExpr)) + 1 := by
      simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero false nr hnfFn]
    refine ⟨S', rank, rankBound, hext, ?_⟩
    exact
      { mainTy := by
          cases owner with
          | none => dsimp only [applyThreadExpr]; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
          | some _ => dsimp only [applyThreadExpr]; exact hwf.mainTy.weakenStore hext
        mainFrames := by
          cases owner with
          | none => exact hvf'
          | some _ => exact hwf.mainFrames
        regBound := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | htl
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hwf.regBound r htl)
        regTableBound := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hwf.regTableBound p htl)
        regOwnerBound := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          split at hLk₀
          · injection hLk₀ with hSt; injection hSt with hOw
            subst hOw
            obtain ⟨t, hLkT, _, _, _⟩ := hOwner
            rw [← (lookupTask_mem hLkT).2, applyThreadExpr_nextTid]
            exact (hwf.taskPoolBound t (lookupTask_mem hLkT).1).1
          · exact hwf.regOwnerBound h₀ tid₀ hLk₀
        refBound := fun p hp => ⟨.tail _ (hwf.refBound p hp).1, (hwf.refBound p hp).2⟩
        heapRegBound := fun c hc => Nat.lt_succ_of_lt (hwf.heapRegBound c hc)
        heapAddrBound := hwf.heapAddrBound
        heapTyped := fun h₀ a₀ τ₀ hA => by
          obtain ⟨v₀, hL, hv₀, hnf₀, hT₀⟩ := hwf.heapTyped h₀ a₀ τ₀ hA
          exact ⟨v₀, hL, hv₀, hnf₀, hT₀.weakenStore hext⟩
        taskStoreBound := fun p hp => ⟨.tail _ (hwf.taskStoreBound p hp).1, (hwf.taskStoreBound p hp).2⟩
        tasksNodup := by
          cases owner with
          | none => exact hwf.tasksNodup
          | some _ => dsimp only [applyThreadExpr]; rw [updateTaskExpr_map_tid]; exact hwf.tasksNodup
        taskPoolBound := by
          intro u hu
          cases owner with
          | none => exact hwf.taskPoolBound u hu
          | some tid =>
            dsimp only [applyThreadExpr] at hu ⊢
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
              have hL' : lookupTask cfg.tasks tid = some t₀ := by rwa [← ht₀Tid]
              exact ⟨hB, by simpa [ht₀Tid] using lookupTask_updateTaskExpr_same hL'⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
              exact ⟨hB, by rw [lookupTask_updateTaskExpr_other huNe]; exact hL⟩
        taskTyped := by
          intro u hu
          cases owner with
          | none =>
            obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped u hu
            exact ⟨τ_t, hA, hT.weakenStore hext, hF⟩
          | some tid =>
            dsimp only [applyThreadExpr] at hu
            obtain ⟨t, hLk, _, hε, hAssoc⟩ := hOwner
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT; rw [hε] at ht'; exact ⟨τ_thr, by simpa [ht₀Tid] using hAssoc, ht', hvf'⟩
            · obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped u huMem
              exact ⟨τ_t, hA, hT.weakenStore hext, hF⟩
        taskComplete := by
          intro h₀ tid₀ τ_t hAssoc
          obtain ⟨t₀, hLk₀, hReg₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc
          cases owner with
          | none => exact ⟨t₀, hLk₀, hReg₀⟩
          | some tid =>
            dsimp only [applyThreadExpr]
            by_cases hEq : tid₀ = tid
            · subst hEq
              exact ⟨{ t₀ with expr := _ }, lookupTask_updateTaskExpr_same hLk₀, hReg₀⟩
            · exact ⟨t₀, by rw [lookupTask_updateTaskExpr_other hEq]; exact hLk₀, hReg₀⟩
        activeTaskScope := by
          intro u hu hNotValU
          have hOrig : ∃ u₀ ∈ cfg.tasks, u₀.region = u.region ∧ ¬ IsValue u₀.expr := by
            cases owner with
            | none => exact ⟨u, hu, rfl, hNotValU⟩
            | some tid =>
              dsimp only [applyThreadExpr] at hu
              obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
                subst hEqT; rw [hEqE] at hNotValE
                exact ⟨t₀, ht₀Mem, rfl, hNotValE⟩
              · exact ⟨u, huMem, rfl, hNotValU⟩
          obtain ⟨u₀, hu₀Mem, hu₀Reg, hu₀NV⟩ := hOrig
          obtain ⟨τ_u, hAu, _, _⟩ := hwf.taskTyped u₀ hu₀Mem
          have hRegLt : u₀.region < nr :=
            hwf.regBound u₀.region (hwf.taskStoreBound _ (lookupAssoc_mem hAu)).1
          have hNeNr : nr ≠ u₀.region := by omega
          rw [applyThreadExpr_regions]
          simp [lookupRegion, ← hu₀Reg, hNeNr, hwf.activeTaskScope u₀ hu₀Mem hu₀NV]
        stFrameMain := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq
            simp only [↓reduceIte, Option.some.injEq, RegionStatus.activeSt.injEq] at hLk₀
            subst hLk₀
            dsimp only [applyThreadExpr]
            rw [hCountHit, hOwner.1, hStMain0, hStTask0]
            exact ⟨rfl, rfl⟩
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = false ∧ h₀ = nr) := fun hb => hEq hb.2.symm
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther false h₀ hNe, hOwner.1]
              exact hwf.stFrameMain h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀
                (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hLk₀
              exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        stFrameTask := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq
            simp only [↓reduceIte, Option.some.injEq, RegionStatus.activeSt.injEq] at hLk₀
            subst hLk₀
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨htMem, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr false nr
              (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
            rw [hTidEq, ← hEqE, hCountHit, hStTask0] at hUp
            have hT0 : countFrame false nr t.expr = 0 :=
              (tasksFrameSum_eq_zero_iff false nr cfg.tasks).mp hStTask0 t htMem
            rw [← hEqE] at hT0
            refine ⟨hStMain0, by dsimp only [applyThreadExpr]; omega, fun u hu hPos => ?_⟩
            dsimp only [applyThreadExpr] at hu
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · exact ht₀Tid
            · have hZero := (tasksFrameSum_eq_zero_iff false nr cfg.tasks).mp hStTask0 u huMem
              omega
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = false ∧ h₀ = nr) := fun hb => hEq hb.2.symm
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hLk₀
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther false h₀ hNe, hOwner.1]
              exact ⟨hcM, hcT, hUniq⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀
                (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              refine ⟨hcM, by dsimp only [applyThreadExpr]; omega, fun u hu hPos => ?_⟩
              dsimp only [applyThreadExpr] at hu
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                dsimp only at hPos
                rw [hCountOther false h₀ hNe, hEqE] at hPos
                exact hUniq t₀ ht₀Mem hPos
              · exact hUniq u huMem hPos
        stFrameInactive := by
          intro h₀ hInact
          rw [applyThreadExpr_regions] at hInact
          have hNeNr : nr ≠ h₀ := by
            intro hbad; subst hbad
            exact hInact owner (by simp [lookupRegion])
          have hOldInact : ∀ ow, lookupRegion cfg.regions h₀ ≠ some (.activeSt ow) :=
            fun ow hbad => hInact ow (by simp [lookupRegion, hNeNr, hbad])
          have hNe : ¬ (false = false ∧ h₀ = nr) := fun hb => hNeNr hb.2.symm
          obtain ⟨hM, hT⟩ := hwf.stFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            dsimp only [applyThreadExpr]
            rw [hCountOther false h₀ hNe, hOwner.1]; exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr false h₀
              (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
            rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
            exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        scopeFrameActive := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (true = false ∧ h₀ = nr) := by simp
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther true h₀ hNe, hOwner.1]
              exact hwf.scopeFrameActive h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀
                (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
              have := hwf.scopeFrameActive h₀ hLk₀
              dsimp only [applyThreadExpr]; omega
        scopeFrameInactive := by
          intro h₀ hInact
          rw [applyThreadExpr_regions] at hInact
          have hOldInact : lookupRegion cfg.regions h₀ ≠ some .activeScope := by
            by_cases hEq : nr = h₀
            · subst hEq; rw [hNoneBefore]; simp
            · intro hbad; exact hInact (by simp [lookupRegion, hEq, hbad])
          have hNe : ¬ (true = false ∧ h₀ = nr) := by simp
          obtain ⟨hM, hT⟩ := hwf.scopeFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            dsimp only [applyThreadExpr]
            rw [hCountOther true h₀ hNe, hOwner.1]; exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr true h₀
              (e' := ctx.plug (.stFrame nr (.app fnExpr (.stToken nr)))) hLkT2
            rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
            exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        rankUpper := hwf.rankUpper
        rankOut := hwf.rankOut
        taskRefOrder := by
          intro u hu x hRef
          cases owner with
          | none => exact hwf.taskRefOrder u hu x hRef
          | some tid =>
            dsimp only [applyThreadExpr] at hu
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · simp only [ht₀Tid]
              refine hExistingRefOrd tid rfl x ?_
              rw [hasTaskRef_plug] at hRef ⊢
              simp only [hasTaskRef, Bool.or_false] at hRef ⊢
              exact hRef
            · exact hwf.taskRefOrder u huMem x hRef
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          rw [applyThreadExpr_regions] at hReg₀
          simp only [lookupRegion] at hReg₀
          by_cases hEq : nr = h₀
          · subst hEq
            rw [applyThreadExpr_heap] at hHeap₀
            rw [lookupHeap_none_of_reg_ge hwf.heapRegBound (Nat.le_refl nr)] at hHeap₀
            cases hHeap₀
          · simp only [hEq, ↓reduceIte] at hReg₀
            exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
        nurseryOrder := by
          intro parent hpMem h₀ hPos child hcMem hcReg
          have hNe : ¬ (true = false ∧ h₀ = nr) := by simp
          cases owner with
          | none => exact hwf.nurseryOrder parent hpMem h₀ hPos child hcMem hcReg
          | some tid =>
            dsimp only [applyThreadExpr] at hpMem hcMem
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h₀ p₀.expr ≥ 1 := by
              rcases mem_updateTaskExpr hwf.tasksNodup hpMem with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpOrigMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                dsimp only at hPos
                rw [hCountOther true h₀ hNe, hEqE] at hPos
                exact ⟨t₀, ht₀Mem, rfl, hPos⟩
              · exact ⟨parent, hpOrigMem, rfl, hPos⟩
            have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h₀ := by
              rcases mem_updateTaskExpr hwf.tasksNodup hcMem with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcOrigMem, _⟩
              · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
              · exact ⟨child, hcOrigMem, rfl, hcReg⟩
            obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
            obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
            rw [← hp₀Tid, ← hc₀Tid]
            exact hwf.nurseryOrder p₀ hp₀Mem h₀ hp₀Pos c₀ hc₀Mem hc₀Reg }
  | @asyncScopeEnter ctx fnExpr =>
    obtain ⟨ε_in, τ_in, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨ε₀, τ₀, hs₀, _, _, hsub₀, heq₀, hBodyKripke⟩ := asyncScope_inversion hd.focusTy
    let nr := cfg.nextRegion
    change ∃ S' rank' rankBound',
      StoreExt S S' ∧
      WfConfigProps sig S'
        (applyThreadExpr
          { cfg with
              regions    := (nr, .activeScope) :: cfg.regions
              nextRegion := nr + 1 }
          owner
          (ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))))
        τ rank' rankBound'
    have hFresh : nr ∉ S.regs := fun hm => Nat.lt_irrefl nr (hwf.regBound nr hm)
    let S' : StoreCtx := { S with regs := nr :: S.regs }
    have hext : StoreExt S S' := ⟨fun _ hm => .tail _ hm, fun _ _ h => h, fun _ _ h => h⟩
    have hFnTy := hBodyKripke S nr (StoreExt.refl S) hFresh
    have hStepSc : RowSub ε₀ (.extend (effScope nr) (.region nr) ε₀) := by
      have h0 := RowSub.step_wfEffRow (effScope nr) hs₀.rowClosed hs₀.wfEffRow
      rwa [effPayload_effScope nr] at h0
    have hFrameFocusTy : HasType sig S' [] ε_in (.scopeFrame nr (.app fnExpr (.scopeToken nr))) τ_in :=
      .conv heq₀ (.subEff hsub₀
        (.scopeFrame (.head _) hs₀
          (.app (.refl _)
            (.subEff hStepSc hFnTy)
            (.scopeToken (.head _)))))
    have ht' := hd.replug hext hFrameFocusTy
    obtain ⟨hCtxValid, hnfFn⟩ := validFrames_plug_nonVal (focus := .asyncScope fnExpr) rfl hvf
    have hFocusValid : ValidFrames (.scopeFrame nr (.app fnExpr (.scopeToken nr))) = true := by
      simp [ValidFrames, NoActiveFrames, noActiveFrames_validFrames hnfFn]
    have hvf' := validCtx_replug hCtxValid hFocusValid
    have hNoneBefore : lookupRegion cfg.regions nr = none :=
      lookupRegion_none_of_ge hwf.regTableBound (Nat.le_refl nr)
    obtain ⟨hScMain0, hScTask0⟩ := hwf.scopeFrameInactive nr (by simp [hNoneBefore])
    have hCountOther : ∀ isScope target, ¬ (isScope = true ∧ target = nr) →
        countFrame isScope target (ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) =
          countFrame isScope target (ctx.plug (.asyncScope fnExpr)) := by
      intro isScope target hNe
      simp only [countFrame_plug, countFrame, noActiveFrames_countFrame_zero isScope target hnfFn]
      cases isScope
      · simp
      · have hNeT : (nr == target) = false := beq_eq_false_iff_ne.mpr (fun he => hNe ⟨rfl, he.symm⟩)
        simp [hNeT]
    have hCountHit :
        countFrame true nr (ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) =
          countFrame true nr (ctx.plug (.asyncScope fnExpr)) + 1 := by
      simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero true nr hnfFn]
    refine ⟨S', rank, rankBound, hext, ?_⟩
    exact
      { mainTy := by
          cases owner with
          | none => dsimp only [applyThreadExpr]; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
          | some _ => dsimp only [applyThreadExpr]; exact hwf.mainTy.weakenStore hext
        mainFrames := by
          cases owner with
          | none => exact hvf'
          | some _ => exact hwf.mainFrames
        regBound := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | htl
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hwf.regBound r htl)
        regTableBound := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hwf.regTableBound p htl)
        regOwnerBound := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          split at hLk₀
          · cases hLk₀
          · exact hwf.regOwnerBound h₀ tid₀ hLk₀
        refBound := fun p hp => ⟨.tail _ (hwf.refBound p hp).1, (hwf.refBound p hp).2⟩
        heapRegBound := fun c hc => Nat.lt_succ_of_lt (hwf.heapRegBound c hc)
        heapAddrBound := hwf.heapAddrBound
        heapTyped := fun h₀ a₀ τ₀ hA => by
          obtain ⟨v₀, hL, hv₀, hnf₀, hT₀⟩ := hwf.heapTyped h₀ a₀ τ₀ hA
          exact ⟨v₀, hL, hv₀, hnf₀, hT₀.weakenStore hext⟩
        taskStoreBound := fun p hp => ⟨.tail _ (hwf.taskStoreBound p hp).1, (hwf.taskStoreBound p hp).2⟩
        tasksNodup := by
          cases owner with
          | none => exact hwf.tasksNodup
          | some _ => dsimp only [applyThreadExpr]; rw [updateTaskExpr_map_tid]; exact hwf.tasksNodup
        taskPoolBound := by
          intro u hu
          cases owner with
          | none => exact hwf.taskPoolBound u hu
          | some tid =>
            dsimp only [applyThreadExpr] at hu ⊢
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
              have hL' : lookupTask cfg.tasks tid = some t₀ := by rwa [← ht₀Tid]
              exact ⟨hB, by simpa [ht₀Tid] using lookupTask_updateTaskExpr_same hL'⟩
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
              exact ⟨hB, by rw [lookupTask_updateTaskExpr_other huNe]; exact hL⟩
        taskTyped := by
          intro u hu
          cases owner with
          | none =>
            obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped u hu
            exact ⟨τ_t, hA, hT.weakenStore hext, hF⟩
          | some tid =>
            dsimp only [applyThreadExpr] at hu
            obtain ⟨t, hLk, _, hε, hAssoc⟩ := hOwner
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
              rw [ht₀Tid] at hL0
              have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
              subst hEqT; rw [hε] at ht'; exact ⟨τ_thr, by simpa [ht₀Tid] using hAssoc, ht', hvf'⟩
            · obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped u huMem
              exact ⟨τ_t, hA, hT.weakenStore hext, hF⟩
        taskComplete := by
          intro h₀ tid₀ τ_t hAssoc
          obtain ⟨t₀, hLk₀, hReg₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc
          cases owner with
          | none => exact ⟨t₀, hLk₀, hReg₀⟩
          | some tid =>
            dsimp only [applyThreadExpr]
            by_cases hEq : tid₀ = tid
            · subst hEq
              exact ⟨{ t₀ with expr := _ }, lookupTask_updateTaskExpr_same hLk₀, hReg₀⟩
            · exact ⟨t₀, by rw [lookupTask_updateTaskExpr_other hEq]; exact hLk₀, hReg₀⟩
        activeTaskScope := by
          intro u hu hNotValU
          have hOrig : ∃ u₀ ∈ cfg.tasks, u₀.region = u.region ∧ ¬ IsValue u₀.expr := by
            cases owner with
            | none => exact ⟨u, hu, rfl, hNotValU⟩
            | some tid =>
              dsimp only [applyThreadExpr] at hu
              obtain ⟨t, hLk, hEqE, _, _⟩ := hOwner
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLk)
                subst hEqT; rw [hEqE] at hNotValE
                exact ⟨t₀, ht₀Mem, rfl, hNotValE⟩
              · exact ⟨u, huMem, rfl, hNotValU⟩
          obtain ⟨u₀, hu₀Mem, hu₀Reg, hu₀NV⟩ := hOrig
          obtain ⟨τ_u, hAu, _, _⟩ := hwf.taskTyped u₀ hu₀Mem
          have hRegLt : u₀.region < nr :=
            hwf.regBound u₀.region (hwf.taskStoreBound _ (lookupAssoc_mem hAu)).1
          have hNeNr : nr ≠ u₀.region := by omega
          rw [applyThreadExpr_regions]
          simp [lookupRegion, ← hu₀Reg, hNeNr, hwf.activeTaskScope u₀ hu₀Mem hu₀NV]
        stFrameMain := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = true ∧ h₀ = nr) := by simp
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther false h₀ hNe, hOwner.1]
              exact hwf.stFrameMain h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀
                (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hLk₀
              exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        stFrameTask := by
          intro h₀ tid₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq; simp at hLk₀
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (false = true ∧ h₀ = nr) := by simp
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hLk₀
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther false h₀ hNe, hOwner.1]
              exact ⟨hcM, hcT, hUniq⟩
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr false h₀
                (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
              refine ⟨hcM, by dsimp only [applyThreadExpr]; omega, fun u hu hPos => ?_⟩
              dsimp only [applyThreadExpr] at hu
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                dsimp only at hPos
                rw [hCountOther false h₀ hNe, hEqE] at hPos
                exact hUniq t₀ ht₀Mem hPos
              · exact hUniq u huMem hPos
        stFrameInactive := by
          intro h₀ hInact
          rw [applyThreadExpr_regions] at hInact
          have hOldInact : ∀ ow, lookupRegion cfg.regions h₀ ≠ some (.activeSt ow) := by
            intro ow
            by_cases hEq : nr = h₀
            · subst hEq; rw [hNoneBefore]; simp
            · intro hbad; exact hInact ow (by simp [lookupRegion, hEq, hbad])
          have hNe : ¬ (false = true ∧ h₀ = nr) := by simp
          obtain ⟨hM, hT⟩ := hwf.stFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            dsimp only [applyThreadExpr]
            rw [hCountOther false h₀ hNe, hOwner.1]; exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr false h₀
              (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
            rw [hTidEq, ← hEqE, hCountOther false h₀ hNe] at hUp
            exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        scopeFrameActive := by
          intro h₀ hLk₀
          rw [applyThreadExpr_regions] at hLk₀
          simp only [lookupRegion] at hLk₀
          by_cases hEq : nr = h₀
          · subst hEq
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountHit, hOwner.1, hScMain0, hScTask0]
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true nr
                (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountHit] at hUp
              dsimp only [applyThreadExpr]; omega
          · simp only [hEq, ↓reduceIte] at hLk₀
            have hNe : ¬ (true = true ∧ h₀ = nr) := fun hb => hEq hb.2.symm
            cases owner with
            | none =>
              dsimp only [applyThreadExpr]
              rw [hCountOther true h₀ hNe, hOwner.1]
              exact hwf.scopeFrameActive h₀ hLk₀
            | some tid =>
              obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
              obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
              have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
              have hUp := tasksFrameSum_updateTaskExpr true h₀
                (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
              rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
              have := hwf.scopeFrameActive h₀ hLk₀
              dsimp only [applyThreadExpr]; omega
        scopeFrameInactive := by
          intro h₀ hInact
          rw [applyThreadExpr_regions] at hInact
          have hNeNr : nr ≠ h₀ := by
            intro hbad; subst hbad
            exact hInact (by simp [lookupRegion])
          have hOldInact : lookupRegion cfg.regions h₀ ≠ some .activeScope :=
            fun hbad => hInact (by simp [lookupRegion, hNeNr, hbad])
          have hNe : ¬ (true = true ∧ h₀ = nr) := fun hb => hNeNr hb.2.symm
          obtain ⟨hM, hT⟩ := hwf.scopeFrameInactive h₀ hOldInact
          cases owner with
          | none =>
            dsimp only [applyThreadExpr]
            rw [hCountOther true h₀ hNe, hOwner.1]; exact ⟨hM, hT⟩
          | some tid =>
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            obtain ⟨_, hTidEq⟩ := lookupTask_mem hLkT
            have hLkT2 : lookupTask cfg.tasks t.tid = some t := by rwa [hTidEq]
            have hUp := tasksFrameSum_updateTaskExpr true h₀
              (e' := ctx.plug (.scopeFrame nr (.app fnExpr (.scopeToken nr)))) hLkT2
            rw [hTidEq, ← hEqE, hCountOther true h₀ hNe] at hUp
            exact ⟨hM, by dsimp only [applyThreadExpr]; omega⟩
        rankUpper := hwf.rankUpper
        rankOut := hwf.rankOut
        taskRefOrder := by
          intro u hu x hRef
          cases owner with
          | none => exact hwf.taskRefOrder u hu x hRef
          | some tid =>
            dsimp only [applyThreadExpr] at hu
            rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, _, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
            · simp only [ht₀Tid]
              refine hExistingRefOrd tid rfl x ?_
              rw [hasTaskRef_plug] at hRef ⊢
              simp only [hasTaskRef, Bool.or_false] at hRef ⊢
              exact hRef
            · exact hwf.taskRefOrder u huMem x hRef
        heapRefOrder := by
          intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
          rw [applyThreadExpr_regions] at hReg₀
          simp only [lookupRegion] at hReg₀
          by_cases hEq : nr = h₀
          · subst hEq; simp at hReg₀
          · simp only [hEq, ↓reduceIte] at hReg₀
            exact hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
        nurseryOrder := by
          intro parent hpMem h₀ hPos child hcMem hcReg
          have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h₀ := by
            cases owner with
            | none => exact ⟨child, hcMem, rfl, hcReg⟩
            | some tid =>
              dsimp only [applyThreadExpr] at hcMem
              rcases mem_updateTaskExpr hwf.tasksNodup hcMem with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcOrigMem, _⟩
              · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
              · exact ⟨child, hcOrigMem, rfl, hcReg⟩
          obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
          obtain ⟨τ_c, hAc, _, _⟩ := hwf.taskTyped c₀ hc₀Mem
          have hcRegLt : c₀.region < nr :=
            hwf.regBound c₀.region (hwf.taskStoreBound _ (lookupAssoc_mem hAc)).1
          have hNeNr : h₀ ≠ nr := by rw [← hc₀Reg]; omega
          have hNe : ¬ (true = true ∧ h₀ = nr) := fun hb => hNeNr hb.2
          cases owner with
          | none => exact hwf.nurseryOrder parent hpMem h₀ hPos child hcMem hcReg
          | some tid =>
            dsimp only [applyThreadExpr] at hpMem
            obtain ⟨t, hLkT, hEqE, _, _⟩ := hOwner
            have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h₀ p₀.expr ≥ 1 := by
              rcases mem_updateTaskExpr hwf.tasksNodup hpMem with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpOrigMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = t := Option.some.inj (hL0.symm.trans hLkT)
                subst hEqT
                dsimp only at hPos
                rw [hCountOther true h₀ hNe, hEqE] at hPos
                exact ⟨t₀, ht₀Mem, rfl, hPos⟩
              · exact ⟨parent, hpOrigMem, rfl, hPos⟩
            obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
            rw [← hp₀Tid, ← hc₀Tid]
            exact hwf.nurseryOrder p₀ hp₀Mem h₀ hp₀Pos c₀ hc₀Mem hc₀Reg }
  | @spawnStep ctx h vThunk hvThunk hReg =>
    obtain ⟨ε_in, τ_in, hd⟩ := EvalCtx.decomp_typing ht
    obtain ⟨ε_th, τ_val, hInRegs, hlkScopeIn, hsFor, hsubTh, hvThunkTy, hTaskEq⟩ :=
      spawn_token_inversion hd.focusTy
    let nt := cfg.nextTid
    let newExpr := ctx.wrapTailHandlers (.app vThunk .unit)
    let newT : TaskEntry := { tid := nt, region := h, expr := newExpr }
    let S' : StoreCtx := { S with tasks := ((h, nt), τ_val) :: S.tasks }
    have hext : StoreExt S S' := by
      refine ⟨fun _ hm => hm, fun _ _ hlk => hlk, fun k t hlk => ?_⟩
      have hLt : k.2 < nt := (hwf.taskStoreBound (k, t) (lookupAssoc_mem hlk)).2
      have hNe : (h, nt) ≠ k := by intro hbad; rw [← hbad] at hLt; exact Nat.lt_irrefl _ hLt
      simp [S', lookupAssoc, hNe, hlk]
    have hMapEmpty : ∀ l, IsUserEff l = true → (sig l).mode = .oneShotTail →
        LookupRow l ε_thr CoreTy.unit → LookupRow l (.extend (effScope h) (CoreTy.region h) .empty) CoreTy.unit := by
      intro l huL _ hlkOut
      cases owner with
      | none => rw [hOwner.2.1] at hlkOut; cases hlkOut
      | some tid =>
        obtain ⟨t, _, _, hε, _⟩ := hOwner
        rw [hε] at hlkOut
        rcases LookupRow.extend_inv hlkOut with ⟨hStr, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (userEff_ne_effScope huL t.region hStr)
        · cases hEmp
    have hAppTy : HasType sig S' [] ε_th (.app vThunk .unit) τ_val :=
      .app (.refl ε_th) ((value_any_eff hvThunk hvThunkTy).weakenStore hext) .unit
    have hNewTaskTy : HasType sig S' [] (.extend (effScope h) (.region h) .empty) newExpr τ_val :=
      hd.wrapTail h (.extend (effScope h) (.region h) .empty) ε_th S' (.app vThunk .unit) τ_val
        rfl hext .here hMapEmpty hsFor hsubTh hAppTy
    have hFocusRefTy : HasType sig S' [] ε_in (.taskRef h nt) τ_in :=
      .conv hTaskEq (.taskRef hInRegs (by simp [S', lookupAssoc]))
    have ht' := hd.replug hext hFocusRefTy
    obtain ⟨hCtxValid, hSpValid⟩ := validFrames_plug_nonVal (focus := .spawn (.scopeToken h) vThunk) rfl hvf
    simp only [ValidFrames, isValueB, Bool.true_or, Bool.true_and] at hSpValid
    have hnfThunk := isValue_validFrames_noActiveFrames hvThunk hSpValid
    have hnfNewExpr : NoActiveFrames newExpr = true :=
      validCtx_wrapTailHandlers_noActiveFrames hCtxValid (by simp [NoActiveFrames, hnfThunk])
    have hvfNewExpr : ValidFrames newExpr = true := noActiveFrames_validFrames hnfNewExpr
    have hvf' : ValidFrames (ctx.plug (.taskRef h nt)) = true := validCtx_replug hCtxValid rfl
    have hCountSame : ∀ isScope target,
        countFrame isScope target (ctx.plug (.taskRef h nt)) =
          countFrame isScope target (ctx.plug (.spawn (.scopeToken h) vThunk)) := by
      intro isScope target
      simp [countFrame_plug, countFrame, noActiveFrames_countFrame_zero isScope target hnfThunk]
    have hNewRefSub : ∀ x, hasTaskRef x newExpr = true →
        hasTaskRef x (ctx.plug (.spawn (.scopeToken h) vThunk)) = true := by
      intro x hx
      rw [hasTaskRef_plug, Bool.or_eq_true]
      rcases hasTaskRef_wrapTailHandlers hx with hC | hApp
      · exact .inl hC
      · simp only [hasTaskRef, Bool.or_false] at hApp
        exact .inr (by simp [hasTaskRef, hApp])
    -- Split cleanly on `owner = none` vs `owner = some pTid` to construct `rank'` and `rankBound'`
    cases owner with
    | none =>
      let rank' : Nat → Nat :=
        fun id => if id < nt then rank id else if id = nt then rankBound else rankBound + 1
      let rankBound' : Nat := rankBound + 1
      change ∃ S' rank' rankBound',
        StoreExt S S' ∧
        WfConfigProps sig S'
          { cfg with
              main    := ctx.plug (.taskRef h nt)
              tasks   := cfg.tasks ++ [newT]
              nextTid := nt + 1 }
          τ rank' rankBound'
      have hMainOwnsScope : countFrame true h cfg.main ≥ 1 := by
        rcases hd.activeScopeProp h hlkScopeIn with hOut | hFr
        · rw [hOwner.2.1] at hOut; cases hOut
        · rw [← hOwner.1, countFrame_plug]
          have := hasScopeFrame_count_pos hFr; omega
      have hTasksZeroScope : tasksFrameSum true h cfg.tasks = 0 := by
        have := hwf.scopeFrameActive h hReg; omega
      refine ⟨S', rank', rankBound', hext, ?_⟩
      exact
        { mainTy := by dsimp only; rw [← hOwner.2.1, ← hOwner.2.2]; exact ht'
          mainFrames := hvf'
          regBound := hwf.regBound
          regTableBound := hwf.regTableBound
          regOwnerBound := fun h₀ tid₀ hL => Nat.lt_succ_of_lt (hwf.regOwnerBound h₀ tid₀ hL)
          refBound := hwf.refBound
          heapRegBound := hwf.heapRegBound
          heapAddrBound := hwf.heapAddrBound
          heapTyped := fun h₀ a₀ τ₀ hA => by
            obtain ⟨v₀, hL, hv₀, hnf₀, hT₀⟩ := hwf.heapTyped h₀ a₀ τ₀ hA
            exact ⟨v₀, hL, hv₀, hnf₀, hT₀.weakenStore hext⟩
          taskStoreBound := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨hInRegs, Nat.lt_succ_self _⟩
            · exact ⟨(hwf.taskStoreBound p htl).1, Nat.lt_succ_of_lt (hwf.taskStoreBound p htl).2⟩
          tasksNodup := nodup_map_tid_append hwf.tasksNodup (fun u hu => (hwf.taskPoolBound u hu).1)
          taskPoolBound := by
            intro u hu
            dsimp only at hu ⊢
            rcases List.mem_append.mp hu with huOld | huSing
            · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huOld
              exact ⟨Nat.lt_succ_of_lt hB,
                by rw [lookupTask_append_old (fun w hw => (hwf.taskPoolBound w hw).1) hB (newT := newT) rfl]; exact hL⟩
            · rcases List.mem_singleton.mp huSing with rfl
              exact ⟨Nat.lt_succ_self _, lookupTask_append_new (fun w hw => (hwf.taskPoolBound w hw).1)⟩
          taskTyped := by
            intro u hu
            dsimp only at hu
            rcases List.mem_append.mp hu with huOld | huSing
            · obtain ⟨τ_t, hA, hT, hF⟩ := hwf.taskTyped u huOld
              have hLt : u.tid < nt := (hwf.taskPoolBound u huOld).1
              have hNe : (h, nt) ≠ (u.region, u.tid) := by
                intro hb; injection hb with _ et; omega
              exact ⟨τ_t, by simp [S', lookupAssoc, hNe, hA], hT.weakenStore hext, hF⟩
            · rcases List.mem_singleton.mp huSing with rfl
              exact ⟨τ_val, by simp [S', lookupAssoc, newT], hNewTaskTy, hvfNewExpr⟩
          taskComplete := by
            intro h₀ tid₀ τ_t hAssoc₀
            dsimp only
            simp only [S', lookupAssoc] at hAssoc₀
            by_cases hEq : (h, nt) = (h₀, tid₀)
            · injection hEq with eh et; subst eh; subst et
              exact ⟨newT, lookupTask_append_new (fun w hw => (hwf.taskPoolBound w hw).1), rfl⟩
            · simp only [hEq, ↓reduceIte] at hAssoc₀
              obtain ⟨t₀, hL₀, hR₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc₀
              have hLt : tid₀ < nt := by
                have ⟨_, hTMem⟩ := lookupTask_mem hL₀
                rw [← hTMem]; exact (hwf.taskPoolBound t₀ (lookupTask_mem hL₀).1).1
              exact ⟨t₀,
                by rw [lookupTask_append_old (fun w hw => (hwf.taskPoolBound w hw).1) hLt (newT := newT) rfl]; exact hL₀,
                hR₀⟩
          activeTaskScope := by
            intro u hu hNV
            dsimp only at hu
            rcases List.mem_append.mp hu with huOld | huSing
            · exact hwf.activeTaskScope u huOld hNV
            · rcases List.mem_singleton.mp huSing with rfl
              exact hReg
          stFrameMain := by
            intro h₀ hL
            dsimp only
            rw [hCountSame, hOwner.1, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            exact hwf.stFrameMain h₀ hL
          stFrameTask := by
            intro h₀ tid₀ hL
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hL
            dsimp only
            rw [hCountSame, hOwner.1, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            refine ⟨hcM, hcT, fun u hu hPos => ?_⟩
            rcases List.mem_append.mp hu with huOld | huSing
            · exact hUniq u huOld hPos
            · rcases List.mem_singleton.mp huSing with rfl
              rw [noActiveFrames_countFrame_zero false h₀ hnfNewExpr] at hPos; omega
          stFrameInactive := by
            intro h₀ hIn
            dsimp only
            rw [hCountSame, hOwner.1, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            exact hwf.stFrameInactive h₀ hIn
          scopeFrameActive := by
            intro h₀ hL
            dsimp only
            rw [hCountSame, hOwner.1, tasksFrameSum_append,
              noActiveFrames_countFrame_zero true h₀ hnfNewExpr, Nat.add_zero]
            exact hwf.scopeFrameActive h₀ hL
          scopeFrameInactive := by
            intro h₀ hIn
            dsimp only
            rw [hCountSame, hOwner.1, tasksFrameSum_append,
              noActiveFrames_countFrame_zero true h₀ hnfNewExpr, Nat.add_zero]
            exact hwf.scopeFrameInactive h₀ hIn
          rankUpper := by
            intro id hLt
            dsimp only at hLt
            simp only [rank', rankBound']
            by_cases h1 : id < nt
            · simp only [h1, ↓reduceIte]; have := hwf.rankUpper id h1; omega
            · have h2 : id = nt := by omega
              subst h2
              simp [Nat.lt_irrefl]
          rankOut := by
            intro id hGe
            dsimp only at hGe
            have h1 : ¬ (id < nt) := by omega
            have h2 : id ≠ nt := by omega
            simp [rank', rankBound', h1, h2]
          taskRefOrder := by
            intro u hu x hRef
            dsimp only at hu
            rcases List.mem_append.mp hu with huOld | huSing
            · obtain ⟨τ_u, _, hTu, _⟩ := hwf.taskTyped u huOld
              have hxLt : x < nt := hTu.hasTaskRef_bound (fun p hp => (hwf.taskStoreBound p hp).2) hRef
              have huLt : u.tid < nt := (hwf.taskPoolBound u huOld).1
              simp only [rank', hxLt, huLt, ↓reduceIte]
              exact hwf.taskRefOrder u huOld x hRef
            · rcases List.mem_singleton.mp huSing with rfl
              have hInMain : hasTaskRef x cfg.main = true := by
                rw [← hOwner.1]; exact hNewRefSub x hRef
              have hxLt : x < nt := hwf.mainTy.hasTaskRef_bound (fun p hp => (hwf.taskStoreBound p hp).2) hInMain
              have hNotLt : ¬ (nt < nt) := Nat.lt_irrefl nt
              simp only [newT, rank', hxLt, hNotLt, ↓reduceIte]
              exact hwf.rankUpper x hxLt
          heapRefOrder := by
            intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
            have hMyLt : myTid < nt := hwf.regOwnerBound h₀ myTid hReg₀
            have hOrd := hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
            have hMyUp := hwf.rankUpper myTid hMyLt
            have hxLt : x < nt := by
              by_cases hx : x < nt
              · exact hx
              · have := hwf.rankOut x (by omega); omega
            simp only [rank', hxLt, hMyLt, ↓reduceIte]
            exact hOrd
          nurseryOrder := by
            intro parent hpMem h₀ hPos child hcMem hcReg
            dsimp only at hpMem hcMem
            have hpOld : parent ∈ cfg.tasks := by
              rcases List.mem_append.mp hpMem with hpO | hpSing
              · exact hpO
              · rcases List.mem_singleton.mp hpSing with rfl
                rw [noActiveFrames_countFrame_zero true h₀ hnfNewExpr] at hPos; omega
            rcases List.mem_append.mp hcMem with hcOld | hcSing
            · have hpLt : parent.tid < nt := (hwf.taskPoolBound parent hpOld).1
              have hcLt : child.tid < nt := (hwf.taskPoolBound child hcOld).1
              simp only [rank', hpLt, hcLt, ↓reduceIte]
              exact hwf.nurseryOrder parent hpOld h₀ hPos child hcOld hcReg
            · rcases List.mem_singleton.mp hcSing with rfl
              simp only [newT] at hcReg; subst hcReg
              have hZero := (tasksFrameSum_eq_zero_iff true h cfg.tasks).mp hTasksZeroScope parent hpOld
              omega }
    | some pTid =>
      change ∃ S' rank' rankBound',
        StoreExt S S' ∧
        WfConfigProps sig S'
          { cfg with
              tasks   := updateTaskExpr (cfg.tasks ++ [newT]) pTid (ctx.plug (.taskRef h nt))
              nextTid := nt + 1 }
          τ rank' rankBound'
      obtain ⟨pTask, hPLk, hPEqE, hPε, hPAssoc⟩ := hOwner
      obtain ⟨hPMem, hPTidEq⟩ := lookupTask_mem hPLk
      have hPLkT : lookupTask cfg.tasks pTask.tid = some pTask := by rwa [hPTidEq]
      have hPLt : pTid < nt := by rw [← hPTidEq]; exact (hwf.taskPoolBound pTask hPMem).1
      let rP : Nat := rank pTid
      let rankBound' : Nat := 2 * rankBound + 1
      let rank' : Nat → Nat :=
        fun id =>
          if id < nt then
            if rank id < rP then 2 * rank id else 2 * rank id + 1
          else if id = nt then 2 * rP
          else 2 * rankBound + 1
      have hRankMono : ∀ a b, a < nt → b < nt → rank a < rank b → rank' a < rank' b := by
        intro a b ha hb hab
        simp only [rank', ha, hb, ↓reduceIte]
        split <;> split <;> omega
      have hRankBelowNew : ∀ a, a < nt → rank a < rP → rank' a < rank' nt := by
        intro a ha haLt
        have hNotLt : ¬ (nt < nt) := Nat.lt_irrefl nt
        simp only [rank', ha, haLt, hNotLt, ↓reduceIte]
        omega
      have hNewBelowP : rank' nt < rank' pTid := by
        have hNotLtNt : ¬ (nt < nt) := Nat.lt_irrefl nt
        have hNotLtP : ¬ (rank pTid < rP) := Nat.lt_irrefl rP
        simp only [rank', hPLt, hNotLtNt, hNotLtP, ↓reduceIte]
        omega
      have hTasksRew : updateTaskExpr (cfg.tasks ++ [newT]) pTid (ctx.plug (.taskRef h nt)) =
          updateTaskExpr cfg.tasks pTid (ctx.plug (.taskRef h nt)) ++ [newT] :=
        updateTaskExpr_append_of_lookup hPLk
      refine ⟨S', rank', rankBound', hext, ?_⟩
      exact
        { mainTy := hwf.mainTy.weakenStore hext
          mainFrames := hwf.mainFrames
          regBound := hwf.regBound
          regTableBound := hwf.regTableBound
          regOwnerBound := fun h₀ tid₀ hL => Nat.lt_succ_of_lt (hwf.regOwnerBound h₀ tid₀ hL)
          refBound := hwf.refBound
          heapRegBound := hwf.heapRegBound
          heapAddrBound := hwf.heapAddrBound
          heapTyped := fun h₀ a₀ τ₀ hA => by
            obtain ⟨v₀, hL, hv₀, hnf₀, hT₀⟩ := hwf.heapTyped h₀ a₀ τ₀ hA
            exact ⟨v₀, hL, hv₀, hnf₀, hT₀.weakenStore hext⟩
          taskStoreBound := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨hInRegs, Nat.lt_succ_self _⟩
            · exact ⟨(hwf.taskStoreBound p htl).1, Nat.lt_succ_of_lt (hwf.taskStoreBound p htl).2⟩
          tasksNodup := by
            dsimp only
            rw [hTasksRew]
            refine nodup_map_tid_append ?_ ?_
            · rw [updateTaskExpr_map_tid]; exact hwf.tasksNodup
            · intro u hu
              rcases mem_updateTaskExpr hwf.tasksNodup hu with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨huMem, _⟩
              · exact (hwf.taskPoolBound t₀ ht₀Mem).1
              · exact (hwf.taskPoolBound u huMem).1
          taskPoolBound := by
            intro u hu
            dsimp only at hu ⊢
            rw [hTasksRew] at hu ⊢
            have hUpdBound : ∀ w ∈ updateTaskExpr cfg.tasks pTid (ctx.plug (.taskRef h nt)), w.tid < nt := by
              intro w hw
              rcases mem_updateTaskExpr hwf.tasksNodup hw with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hwMem, _⟩
              · exact (hwf.taskPoolBound t₀ ht₀Mem).1
              · exact (hwf.taskPoolBound w hwMem).1
            rcases List.mem_append.mp hu with huUpd | huSing
            · rcases mem_updateTaskExpr hwf.tasksNodup huUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, huNe⟩
              · obtain ⟨hB, hL⟩ := hwf.taskPoolBound t₀ ht₀Mem
                have hL' : lookupTask cfg.tasks pTid = some t₀ := by rwa [← ht₀Tid]
                have hSame := lookupTask_updateTaskExpr_same (e' := ctx.plug (.taskRef h nt)) hL'
                refine ⟨Nat.lt_succ_of_lt hB, ?_⟩
                dsimp only
                rw [lookupTask_append_old hUpdBound hB (newT := newT) rfl]
                rw [ht₀Tid] at hSame ⊢
                exact hSame
              · obtain ⟨hB, hL⟩ := hwf.taskPoolBound u huMem
                refine ⟨Nat.lt_succ_of_lt hB, ?_⟩
                rw [lookupTask_append_old hUpdBound hB (newT := newT) rfl, lookupTask_updateTaskExpr_other huNe]
                exact hL
            · rcases List.mem_singleton.mp huSing with rfl
              exact ⟨Nat.lt_succ_self _, lookupTask_append_new hUpdBound⟩
          taskTyped := by
            intro u hu
            dsimp only at hu
            rw [hTasksRew] at hu
            rcases List.mem_append.mp hu with huUpd | huSing
            · rcases mem_updateTaskExpr hwf.tasksNodup huUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = pTask := Option.some.inj (hL0.symm.trans hPLk)
                subst hEqT
                have hNe : (h, nt) ≠ (t₀.region, pTid) := by
                  intro hb; injection hb with _ et; omega
                rw [hPε] at ht'
                exact ⟨τ_thr, by simpa [ht₀Tid, S', lookupAssoc, hNe] using hPAssoc, ht', hvf'⟩
              · obtain ⟨τ_u, hAu, hTu, hFu⟩ := hwf.taskTyped u huMem
                have huLt : u.tid < nt := (hwf.taskPoolBound u huMem).1
                have hNe : (h, nt) ≠ (u.region, u.tid) := by
                  intro hb; injection hb with _ et; omega
                exact ⟨τ_u, by simp [S', lookupAssoc, hNe, hAu], hTu.weakenStore hext, hFu⟩
            · rcases List.mem_singleton.mp huSing with rfl
              exact ⟨τ_val, by simp [S', lookupAssoc, newT], hNewTaskTy, hvfNewExpr⟩
          taskComplete := by
            intro h₀ tid₀ τ_t hAssoc₀
            dsimp only
            rw [hTasksRew]
            have hUpdBound : ∀ w ∈ updateTaskExpr cfg.tasks pTid (ctx.plug (.taskRef h nt)), w.tid < nt := by
              intro w hw
              rcases mem_updateTaskExpr hwf.tasksNodup hw with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hwMem, _⟩
              · exact (hwf.taskPoolBound t₀ ht₀Mem).1
              · exact (hwf.taskPoolBound w hwMem).1
            simp only [S', lookupAssoc] at hAssoc₀
            by_cases hEq : (h, nt) = (h₀, tid₀)
            · injection hEq with eh et; subst eh; subst et
              exact ⟨newT, lookupTask_append_new hUpdBound, rfl⟩
            · simp only [hEq, ↓reduceIte] at hAssoc₀
              obtain ⟨t₀, hL₀, hR₀⟩ := hwf.taskComplete h₀ tid₀ τ_t hAssoc₀
              obtain ⟨ht₀Mem, ht₀Tid⟩ := lookupTask_mem hL₀
              have hLt : tid₀ < nt := by rw [← ht₀Tid]; exact (hwf.taskPoolBound t₀ ht₀Mem).1
              by_cases hEqP : tid₀ = pTid
              · subst hEqP
                refine ⟨{ t₀ with expr := ctx.plug (.taskRef h nt) }, ?_, hR₀⟩
                rw [lookupTask_append_old hUpdBound hLt (newT := newT) rfl]
                exact lookupTask_updateTaskExpr_same hL₀
              · refine ⟨t₀, ?_, hR₀⟩
                rw [lookupTask_append_old hUpdBound hLt (newT := newT) rfl, lookupTask_updateTaskExpr_other hEqP]
                exact hL₀
          activeTaskScope := by
            intro u hu hNV
            dsimp only at hu
            rw [hTasksRew] at hu
            rcases List.mem_append.mp hu with huUpd | huSing
            · rcases mem_updateTaskExpr hwf.tasksNodup huUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = pTask := Option.some.inj (hL0.symm.trans hPLk)
                subst hEqT; rw [hPEqE] at hNotValE
                exact hwf.activeTaskScope t₀ ht₀Mem hNotValE
              · exact hwf.activeTaskScope u huMem hNV
            · rcases List.mem_singleton.mp huSing with rfl
              exact hReg
          stFrameMain := by
            intro h₀ hL
            dsimp only
            rw [hTasksRew, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug (.taskRef h nt)) hPLkT
            rw [hPTidEq, ← hPEqE, hCountSame false h₀] at hUp
            obtain ⟨hM, hT⟩ := hwf.stFrameMain h₀ hL
            exact ⟨hM, by omega⟩
          stFrameTask := by
            intro h₀ tid₀ hL
            dsimp only
            rw [hTasksRew, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug (.taskRef h nt)) hPLkT
            rw [hPTidEq, ← hPEqE, hCountSame false h₀] at hUp
            obtain ⟨hcM, hcT, hUniq⟩ := hwf.stFrameTask h₀ tid₀ hL
            refine ⟨hcM, by omega, fun u hu hPos => ?_⟩
            rcases List.mem_append.mp hu with huUpd | huSing
            · rcases mem_updateTaskExpr hwf.tasksNodup huUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                rw [ht₀Tid] at hL0
                have hEqT : t₀ = pTask := Option.some.inj (hL0.symm.trans hPLk)
                subst hEqT
                dsimp only at hPos
                rw [hCountSame false h₀, hPEqE] at hPos
                exact hUniq t₀ ht₀Mem hPos
              · exact hUniq u huMem hPos
            · rcases List.mem_singleton.mp huSing with rfl
              rw [noActiveFrames_countFrame_zero false h₀ hnfNewExpr] at hPos; omega
          stFrameInactive := by
            intro h₀ hIn
            dsimp only
            rw [hTasksRew, tasksFrameSum_append,
              noActiveFrames_countFrame_zero false h₀ hnfNewExpr, Nat.add_zero]
            have hUp := tasksFrameSum_updateTaskExpr false h₀ (e' := ctx.plug (.taskRef h nt)) hPLkT
            rw [hPTidEq, ← hPEqE, hCountSame false h₀] at hUp
            obtain ⟨hM, hT⟩ := hwf.stFrameInactive h₀ hIn
            exact ⟨hM, by omega⟩
          scopeFrameActive := by
            intro h₀ hL
            dsimp only
            rw [hTasksRew, tasksFrameSum_append,
              noActiveFrames_countFrame_zero true h₀ hnfNewExpr, Nat.add_zero]
            have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug (.taskRef h nt)) hPLkT
            rw [hPTidEq, ← hPEqE, hCountSame true h₀] at hUp
            have := hwf.scopeFrameActive h₀ hL
            omega
          scopeFrameInactive := by
            intro h₀ hIn
            dsimp only
            rw [hTasksRew, tasksFrameSum_append,
              noActiveFrames_countFrame_zero true h₀ hnfNewExpr, Nat.add_zero]
            have hUp := tasksFrameSum_updateTaskExpr true h₀ (e' := ctx.plug (.taskRef h nt)) hPLkT
            rw [hPTidEq, ← hPEqE, hCountSame true h₀] at hUp
            obtain ⟨hM, hT⟩ := hwf.scopeFrameInactive h₀ hIn
            exact ⟨hM, by omega⟩
          rankUpper := by
            intro id hLt
            dsimp only at hLt
            have hrPB : rP < rankBound := hwf.rankUpper pTid hPLt
            simp only [rank', rankBound']
            by_cases h1 : id < nt
            · have hidB := hwf.rankUpper id h1
              simp only [h1, ↓reduceIte]
              split <;> omega
            · have h2 : id = nt := by omega
              subst h2
              simp only [Nat.lt_irrefl, ↓reduceIte]; omega
          rankOut := by
            intro id hGe
            dsimp only at hGe
            have h1 : ¬ (id < nt) := by omega
            have h2 : id ≠ nt := by omega
            simp [rank', rankBound', h1, h2]
          taskRefOrder := by
            intro u hu x hRef
            dsimp only at hu
            rw [hTasksRew] at hu
            rcases List.mem_append.mp hu with huUpd | huSing
            · rcases mem_updateTaskExpr hwf.tasksNodup huUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨huMem, _⟩
              · simp only [ht₀Tid]
                rw [hasTaskRef_plug, Bool.or_eq_true] at hRef
                rcases hRef with hInCtx | hInNewRef
                · have hInP : hasTaskRef x pTask.expr = true := by
                    rw [← hPEqE, hasTaskRef_plug]; simp [hInCtx]
                  obtain ⟨_, _, hTp, _⟩ := hwf.taskTyped pTask hPMem
                  have hxLt : x < nt := hTp.hasTaskRef_bound (fun q hq => (hwf.taskStoreBound q hq).2) hInP
                  have hxOrd : rank x < rank pTid := by
                    rw [← hPTidEq]; exact hwf.taskRefOrder pTask hPMem x hInP
                  exact hRankMono x pTid hxLt hPLt hxOrd
                · simp only [hasTaskRef, beq_iff_eq] at hInNewRef
                  subst hInNewRef
                  exact hNewBelowP
              · obtain ⟨_, _, hTu, _⟩ := hwf.taskTyped u huMem
                have hxLt : x < nt := hTu.hasTaskRef_bound (fun q hq => (hwf.taskStoreBound q hq).2) hRef
                have huLt : u.tid < nt := (hwf.taskPoolBound u huMem).1
                exact hRankMono x u.tid hxLt huLt (hwf.taskRefOrder u huMem x hRef)
            · rcases List.mem_singleton.mp huSing with rfl
              have hInP : hasTaskRef x pTask.expr = true := by
                rw [← hPEqE]; exact hNewRefSub x hRef
              obtain ⟨_, _, hTp, _⟩ := hwf.taskTyped pTask hPMem
              have hxLt : x < nt := hTp.hasTaskRef_bound (fun q hq => (hwf.taskStoreBound q hq).2) hInP
              have hxOrd : rank x < rP := by
                dsimp [rP]; rw [← hPTidEq]; exact hwf.taskRefOrder pTask hPMem x hInP
              exact hRankBelowNew x hxLt hxOrd
          heapRefOrder := by
            intro h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
            have hMyLt : myTid < nt := hwf.regOwnerBound h₀ myTid hReg₀
            have hOrd := hwf.heapRefOrder h₀ a₀ v₀ myTid x hReg₀ hHeap₀ hRef₀
            have hMyUp := hwf.rankUpper myTid hMyLt
            have hxLt : x < nt := by
              by_cases hx : x < nt
              · exact hx
              · have := hwf.rankOut x (by omega); omega
            exact hRankMono x myTid hxLt hMyLt hOrd
          nurseryOrder := by
            intro parent hpMem h₀ hPos child hcMem hcReg
            dsimp only at hpMem hcMem
            rw [hTasksRew] at hpMem hcMem
            have hpOrig : ∃ p₀ ∈ cfg.tasks, p₀.tid = parent.tid ∧ countFrame true h₀ p₀.expr ≥ 1 := by
              rcases List.mem_append.mp hpMem with hpUpd | hpSing
              · rcases mem_updateTaskExpr hwf.tasksNodup hpUpd with ⟨t₀, ht₀Mem, ht₀Tid, rfl⟩ | ⟨hpO, _⟩
                · have hL0 := (hwf.taskPoolBound t₀ ht₀Mem).2
                  rw [ht₀Tid] at hL0
                  have hEqT : t₀ = pTask := Option.some.inj (hL0.symm.trans hPLk)
                  subst hEqT
                  dsimp only at hPos
                  rw [hCountSame true h₀, hPEqE] at hPos
                  exact ⟨t₀, ht₀Mem, rfl, hPos⟩
                · exact ⟨parent, hpO, rfl, hPos⟩
              · rcases List.mem_singleton.mp hpSing with rfl
                rw [noActiveFrames_countFrame_zero true h₀ hnfNewExpr] at hPos; omega
            obtain ⟨p₀, hp₀Mem, hp₀Tid, hp₀Pos⟩ := hpOrig
            have hp₀Lt : p₀.tid < nt := (hwf.taskPoolBound p₀ hp₀Mem).1
            rcases List.mem_append.mp hcMem with hcUpd | hcSing
            · have hcOrig : ∃ c₀ ∈ cfg.tasks, c₀.tid = child.tid ∧ c₀.region = h₀ := by
                rcases mem_updateTaskExpr hwf.tasksNodup hcUpd with ⟨t₀, ht₀Mem, _, rfl⟩ | ⟨hcO, _⟩
                · exact ⟨t₀, ht₀Mem, rfl, hcReg⟩
                · exact ⟨child, hcO, rfl, hcReg⟩
              obtain ⟨c₀, hc₀Mem, hc₀Tid, hc₀Reg⟩ := hcOrig
              have hc₀Lt : c₀.tid < nt := (hwf.taskPoolBound c₀ hc₀Mem).1
              rw [← hp₀Tid, ← hc₀Tid]
              exact hRankMono c₀.tid p₀.tid hc₀Lt hp₀Lt (hwf.nurseryOrder p₀ hp₀Mem h₀ hp₀Pos c₀ hc₀Mem hc₀Reg)
            · rcases List.mem_singleton.mp hcSing with rfl
              simp only [newT] at hcReg ⊢
              subst hcReg
              rw [← hp₀Tid]
              rcases hd.activeScopeProp h hlkScopeIn with hOut | hFr
              · rw [hPε] at hOut
                rcases LookupRow.extend_inv hOut with ⟨hStr, _⟩ | ⟨_, hEmp⟩
                · have hpRegEq : pTask.region = h := (effScope_injective hStr).symm
                  have hPLtP0 : rank pTid < rank p₀.tid := by
                    rw [← hPTidEq]
                    exact hwf.nurseryOrder p₀ hp₀Mem h hp₀Pos pTask hPMem hpRegEq
                  exact Nat.lt_trans hNewBelowP (hRankMono pTid p₀.tid hPLt hp₀Lt hPLtP0)
                · cases hEmp
              · have hpPos : countFrame true h pTask.expr ≥ 1 := by
                  rw [← hPEqE, countFrame_plug]
                  have := hasScopeFrame_count_pos hFr; omega
                have hSumLe1 : tasksFrameSum true h cfg.tasks ≤ 1 := by
                  have := hwf.scopeFrameActive h hReg; omega
                have hEqP0 : p₀ = pTask :=
                  tasksFrameSum_unique_pos true h hp₀Mem hPMem hSumLe1 hp₀Pos hpPos
                subst hEqP0
                rw [hPTidEq]
                exact hNewBelowP }

/-- **Concurrent Configuration Type Preservation (`config_preservation`)**:
    Every nondeterministic concurrent transition `ConfigStep cfg cfg'` (stepping either `cfg.main`
    or any active spawned task in `cfg.tasks`) preserves `WfConfig` under a monotonic store extension! -/
theorem config_preservation {sig : EffSig} {S : StoreCtx} {cfg cfg' : Config} {τ : CoreTy}
    (hwf0 : WfConfig sig S cfg τ) (hstep : ConfigStep cfg cfg') :
    ∃ S', StoreExt S S' ∧ WfConfig sig S' cfg' τ := by
  obtain ⟨rank, rankBound, hwf⟩ := hwf0
  cases hstep with
  | stepMain hts =>
    obtain ⟨S', rank', rankBound', hext, hwf'⟩ :=
      threadStep_preservation hwf (owner := none) ⟨rfl, rfl, rfl⟩ hts
    exact ⟨S', hext, rank', rankBound', hwf'⟩
  | @stepTask st' t expr' htkLk hts =>
    obtain ⟨htMem, _⟩ := lookupTask_mem htkLk
    obtain ⟨τ_t, hAssoc, _, _⟩ := hwf.taskTyped t htMem
    obtain ⟨S', rank', rankBound', hext, hwf'⟩ :=
      threadStep_preservation hwf (owner := some t.tid) ⟨t, htkLk, rfl, rfl, hAssoc⟩ hts
    exact ⟨S', hext, rank', rankBound', hwf'⟩

/-- Multi-step concurrent configuration preservation. -/
theorem config_steps_preservation {sig : EffSig} {S : StoreCtx} {c₁ c₂ : Config} {τ : CoreTy}
    (hwf : WfConfig sig S c₁ τ) (hsteps : ConfigSteps c₁ c₂) :
    ∃ S', StoreExt S S' ∧ WfConfig sig S' c₂ τ := by
  induction hsteps generalizing S with
  | refl => exact ⟨S, StoreExt.refl S, hwf⟩
  | head hs _ ih =>
    obtain ⟨S₁, hext₁, hwf₁⟩ := config_preservation hwf hs
    obtain ⟨S₂, hext₂, hwf₂⟩ := ih hwf₁
    exact ⟨S₂, StoreExt.trans hext₁ hext₂, hwf₂⟩

/-- **Full Concurrent Delimited-Effect & Region Soundness (`effect_soundness`)**:
    Any closed well-typed `/ {}` Rowa source program (`NoActiveFrames prog = true`) executing
    under nondeterministic concurrent fiber interleaving (`ConfigSteps (initConfig prog) cfg`)
    **never gets stuck**:
    - zero unhandled algebraic effects,
    - zero concurrent `awaitTask` / `asyncScope` deadlocks, and
    - **zero Use-After-Scope faults on retired `St<h>` or `AsyncScope<h>` regions** (even when
      higher-order closures are returned out of `runSt` and `asyncScope` and invoked later!). -/
theorem effect_soundness {sig : EffSig} {prog : CoreExpr} {cfg : Config} {τ : CoreTy}
    (hSource : NoActiveFrames prog = true)
    (ht : HasType sig emptyStore [] .empty prog τ)
    (hsteps : ConfigSteps (initConfig prog) cfg) :
    (IsValue cfg.main ∧ ∀ t ∈ cfg.tasks, IsValue t.expr ∧
      ∃ S, HasType sig S [] .empty cfg.main τ) ∨
    ∃ cfg', ConfigStep cfg cfg' := by
  obtain ⟨S, _, hwf⟩ := config_steps_preservation (initConfig_wf hSource ht) hsteps
  rcases config_progress hwf with ⟨hvMain, hvTasks⟩ | hStep
  · obtain ⟨_, _, hp⟩ := hwf
    exact .inl ⟨hvMain, fun t htMem => ⟨hvTasks t htMem, S, hp.mainTy⟩⟩
  · exact .inr hStep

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
  | unit | lit | boolLit | lam _ | tyLam _ | rowLam _ | recEmpty =>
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
