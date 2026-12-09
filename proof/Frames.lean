import Preservation

namespace Rowa.Soundness

/-! ## 8. Concurrent Configuration Soundness, True Region Isolation & Zero Use-After-Scope -/

/-! ### 8a. Linear Active-Frame Algebra, `ValidFrames`, and Task-Reference Monotonicity -/

def isValueB : CoreExpr → Bool
  | .unit | .lit _ | .int64Lit _ | .floatLit _ | .boolLit _ | .strLit _ | .lam _ | .tyLam _ | .rowLam _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => true
  | .pair a b | .recExtend _ a b => isValueB a && isValueB b
  | .inj _ a => isValueB a
  | _ => false

theorem isValue_iff_isValueB {e : CoreExpr} : IsValue e ↔ isValueB e = true := by
  constructor
  · intro hv
    induction hv with
    | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | lam _ | tyLam _ | rowLam _ | recEmpty
    | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
    | pair _ _ ih₁ ih₂ | recExtend _ _ ih₁ ih₂ => simp [isValueB, ih₁, ih₂]
    | inj _ ih => simp [isValueB, ih]
  · intro hb
    induction e with
    | unit => exact .unit
    | lit n => exact .lit n
    | int64Lit s => exact .int64Lit s
    | floatLit s => exact .floatLit s
    | boolLit b => exact .boolLit b
    | strLit s => exact .strLit s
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
  | .unit | .lit _ | .int64Lit _ | .floatLit _ | .boolLit _ | .strLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => true
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b => NoActiveFrames b
  | .fst p | .snd p | .tyApp p | .rowApp p | .recSelect p _ | .recRestrict p _
  | .inj _ p | .absurdVar p | .perform _ p | .mask _ p | .refGet p | .awaitTask p
  | .stFrame _ p | .scopeFrame _ p =>
      ValidFrames p
  | .add a b | .pair a b | .app a b | .letIn a b | .recExtend _ a b
  | .refNew a b | .refSet a b | .spawn a b =>
      (isValueB a || NoActiveFrames b) && ValidFrames a && ValidFrames b
  | .tailBind a b =>
      ValidFrames a && ValidFrames b
  | .matchVar s _ br rest =>
      ValidFrames s && NoActiveFrames br && NoActiveFrames rest
  | .ifElse b retCl opCl | .handle _ b retCl opCl =>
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
  | .ifCtx c retCl opCl | .handleCtx _ c retCl opCl     => ValidCtx c && NoActiveFrames retCl && NoActiveFrames opCl
  | .handleTailCtx _ c opCl       => ValidCtx c && NoActiveFrames opCl
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c | .maskCtx _ c
  | .refGetCtx c | .stFrameCtx _ c | .awaitCtx c | .scopeFrameCtx _ c =>
      ValidCtx c

theorem noActiveFrames_validFrames {e : CoreExpr} (h : NoActiveFrames e = true) :
    ValidFrames e = true := by
  induction e with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | lam _ | tyLam _ | rowLam _ | runSt _ | asyncScope _ => exact h
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | mask _ _ ih | refGet _ ih | awaitTask _ ih =>
    exact ih h
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | recExtend _ _ _ iha ihb | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, h.2, iha h.1, ihb h.2]
  | tailBind _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, iha h.1, ihb h.2]
  | ifElse _ _ _ ihs _ _ | matchVar _ _ _ _ ihs _ _ | handle _ _ _ _ ihs _ _ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, ihs h.1.1, h.1.2, h.2]
  | handleTail _ _ _ ihb _ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [ValidFrames, ihb h.1, h.2]
  | stFrame _ _ _ | scopeFrame _ _ _ => cases h

theorem isValue_validFrames_noActiveFrames {v : CoreExpr}
    (hv : IsValue v) (hvf : ValidFrames v = true) : NoActiveFrames v = true := by
  induction hv with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty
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
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _
  | stFrame _ _ | scopeFrame _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, NoActiveFrames, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    simp [rename, NoActiveFrames, ih]
  | ifElse _ _ _ ih₁ ih₂ ih₃ | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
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
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | lam _ | tyLam _ | rowLam _ | runSt _ | asyncScope _ =>
    simp [rename, ValidFrames, noActiveFrames_rename]
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | mask _ _ ih | refGet _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, ValidFrames, ih]
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | recExtend _ _ _ iha ihb | refNew _ _ iha ihb | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, ValidFrames, isValueB_rename, noActiveFrames_rename, iha, ihb]
  | tailBind _ _ iha ihb =>
    simp [rename, ValidFrames, iha, ihb]
  | ifElse _ _ _ ihs _ _ | matchVar _ _ _ _ ihs _ _ | handle _ _ _ _ ihs _ _ =>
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
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty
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
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    simp [subst, NoActiveFrames, ih hσ]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ), ih₃ (liftSubst_noActiveFrames hσ)]
  | ifElse _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ hσ, ih₃ hσ]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [subst, NoActiveFrames, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ)]

theorem isValueB_subst_true {e : CoreExpr} (σs : Nat → CoreExpr)
    (hv : isValueB e = true) : isValueB (subst σs e) = true := by
  induction e generalizing σs with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | lam _ | tyLam _ | rowLam _ | recEmpty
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
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | var i => exact noActiveFrames_validFrames (hσ i)
  | lam _ =>
    simp only [ValidFrames, subst] at hvf ⊢
    rwa [noActiveFrames_subst (liftSubst_noActiveFrames hσ)]
  | tyLam _ | rowLam _ | runSt _ | asyncScope _ =>
    simp only [ValidFrames, subst] at hvf ⊢
    rwa [noActiveFrames_subst hσ]
  | fst _ ih | snd _ ih | tyApp _ ih | rowApp _ ih | recSelect _ _ ih | recRestrict _ _ ih
  | inj _ _ ih | absurdVar _ ih | perform _ _ ih | mask _ _ ih | refGet _ ih | awaitTask _ ih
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
  | ifElse _ _ _ ihb _ _ | handle _ _ _ _ ihb _ _ =>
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
  | ifCtx c _ _ ih | matchVarCtx c _ _ _ ih | handleCtx _ c _ _ ih =>
    simp only [EvalCtx.plug, ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1.1
    exact ⟨by simp [ValidCtx, hc, hvf.1.2, hvf.2], hf⟩
  | handleTailCtx _ c _ ih =>
    simp only [EvalCtx.plug, ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨hc, hf⟩ := ih hvf.1
    exact ⟨by simp [ValidCtx, hc, hvf.2], hf⟩
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx c _ _ ih | matchVarCtx c _ _ _ ih | handleCtx _ c _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, ih hc.1.1, hc.1.2, hc.2]
  | handleTailCtx _ c _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, ValidFrames, ih hc.1, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, noActiveFrames_rename, ih hc.1.1, hc.1.2, hc.2]
  | handleTailCtx _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.shift, ValidCtx, noActiveFrames_rename, ih hc.1, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, ih hc.1.1 hNoCr, hc.1.2, hc.2]
  | handleTailCtx _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    simp [EvalCtx.plug, NoActiveFrames, ih hc.1 hNoCr, hc.2]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
  | refGetCtx _ ih | awaitCtx _ ih =>
    exact ih hc hNoCr

theorem shift_crossesRegionFrame (ρ : Nat → Nat) (ctx : EvalCtx) :
    (ctx.shift ρ).crossesRegionFrame = ctx.crossesRegionFrame := by
  induction ctx with
  | hole | tailBindL _ _ | stFrameCtx _ _ | scopeFrameCtx _ _ => rfl
  | addL _ _ ih | addR _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
  | ifCtx _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih | refNewL _ _ ih | refNewR _ _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp only [ValidCtx, Bool.and_eq_true] at hc
    exact ih hc.1.1
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih hc

/-- Exact count of `.stFrame target` (`isScope = false`) or `.scopeFrame target` (`isScope = true`). -/
def countFrame (isScope : Bool) (target : Nat) : CoreExpr → Nat
  | .unit | .lit _ | .int64Lit _ | .floatLit _ | .boolLit _ | .strLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ | .taskRef _ _ => 0
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b
  | .fst b | .snd b | .tyApp b | .rowApp b | .recSelect b _ | .recRestrict b _
  | .inj _ b | .absurdVar b | .perform _ b | .mask _ b | .refGet b | .awaitTask b =>
      countFrame isScope target b
  | .add a b | .pair a b | .app a b | .letIn a b | .tailBind a b
  | .recExtend _ a b | .refNew a b | .refSet a b | .spawn a b =>
      countFrame isScope target a + countFrame isScope target b
  | .ifElse s br rest | .matchVar s _ br rest | .handle _ s br rest =>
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
  | .ifCtx c br rest | .matchVarCtx c _ br rest | .handleCtx _ c br rest =>
      countCtxFrame isScope target c + countFrame isScope target br + countFrame isScope target rest
  | .handleTailCtx _ c opCl =>
      countCtxFrame isScope target c + countFrame isScope target opCl
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c | .maskCtx _ c
  | .refGetCtx c | .awaitCtx c =>
      countCtxFrame isScope target c
  | .stFrameCtx h c =>
      (if !isScope && (h == target) then 1 else 0) + countCtxFrame isScope target c
  | .scopeFrameCtx h c =>
      (if isScope && (h == target) then 1 else 0) + countCtxFrame isScope target c

theorem noActiveFrames_countFrame_zero (isScope : Bool) (target : Nat) {e : CoreExpr}
    (h : NoActiveFrames e = true) : countFrame isScope target e = 0 := by
  induction e with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, iha h.1, ihb h.2]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih =>
    exact ih h
  | ifElse _ _ _ ih₁ ih₂ ih₃ | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, ih₁ h.1.1, ih₂ h.1.2, ih₃ h.2]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp only [NoActiveFrames, Bool.and_eq_true] at h
    simp [countFrame, ih₁ h.1, ih₂ h.2]
  | stFrame _ _ _ | scopeFrame _ _ _ => cases h

theorem countFrame_rename (isScope : Bool) (target : Nat) (ρ : Nat → Nat) (e : CoreExpr) :
    countFrame isScope target (rename ρ e) = countFrame isScope target e := by
  induction e generalizing ρ with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb =>
    simp [rename, countFrame, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, countFrame, ih]
  | ifElse _ _ _ ih₁ ih₂ ih₃ | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [rename, countFrame, ih₁, ih₂, ih₃]
  | handleTail _ _ _ ih₁ ih₂ =>
    simp [rename, countFrame, ih₁, ih₂]

theorem countFrame_subst (isScope : Bool) (target : Nat) {σs : Nat → CoreExpr}
    (hσ : ∀ i, NoActiveFrames (σs i) = true) (e : CoreExpr) :
    countFrame isScope target (subst σs e) = countFrame isScope target e := by
  induction e generalizing σs with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty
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
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [subst, countFrame, ih hσ]
  | matchVar _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [subst, countFrame, ih₁ hσ, ih₂ (liftSubst_noActiveFrames hσ), ih₃ (liftSubst_noActiveFrames hσ)]
  | ifElse _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | handleTailCtx _ _ _ ih =>
    simp [EvalCtx.plug, countFrame, countCtxFrame, ih]
    omega
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifTrue =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    exact ⟨noActiveFrames_validFrames hvf.1.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hvf.2]⟩
  | ifFalse =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    exact ⟨noActiveFrames_validFrames hvf.2, fun s t => by simp [countFrame, noActiveFrames_countFrame_zero s t hvf.1.2]⟩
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
  | maskRet _ =>
    exact ⟨by simpa [ValidFrames] using hvf, fun s t => by simp [countFrame]⟩
  | @maskStep eff _ _ _ ih =>
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .maskCtx eff .hole) ht
    exact ih hd.focusTy hvf
  | @ifStep _ _ tb eb _ ih =>
    simp only [ValidFrames, Bool.and_eq_true] at hvf
    obtain ⟨_, _, hd⟩ := EvalCtx.decomp_typing (ctx := .ifCtx .hole tb eb) ht
    obtain ⟨hvf₁, hc₁⟩ := ih hd.focusTy hvf.1.1
    exact ⟨by simp [ValidFrames, hvf₁, hvf.1.2, hvf.2], fun s t => by simp [countFrame, hc₁ s t]⟩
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
  | .unit | .lit _ | .int64Lit _ | .floatLit _ | .boolLit _ | .strLit _ | .var _ | .recEmpty
  | .stToken _ | .refLoc _ _ | .scopeToken _ => false
  | .lam b | .tyLam b | .rowLam b | .runSt b | .asyncScope b
  | .fst b | .snd b | .tyApp b | .rowApp b | .recSelect b _ | .recRestrict b _
  | .inj _ b | .absurdVar b | .perform _ b | .mask _ b | .refGet b | .awaitTask b
  | .stFrame _ b | .scopeFrame _ b =>
      hasTaskRef targetTid b
  | .add a b | .pair a b | .app a b | .letIn a b | .tailBind a b
  | .recExtend _ a b | .refNew a b | .refSet a b | .spawn a b
  | .handleTail _ a b =>
      hasTaskRef targetTid a || hasTaskRef targetTid b
  | .ifElse s br rest | .matchVar s _ br rest | .handle _ s br rest =>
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
  | .ifCtx c br rest | .matchVarCtx c _ br rest | .handleCtx _ c br rest =>
      ctxHasTaskRef targetTid c || hasTaskRef targetTid br || hasTaskRef targetTid rest
  | .fstCtx c | .sndCtx c | .tyAppCtx c | .rowAppCtx c | .recSelectCtx c _
  | .recRestrictCtx c _ | .injCtx _ c | .absurdVarCtx c | .performArg _ c | .maskCtx _ c
  | .refGetCtx c | .stFrameCtx _ c | .awaitCtx c | .scopeFrameCtx _ c =>
      ctxHasTaskRef targetTid c

theorem hasTaskRef_rename (tid : Nat) (ρ : Nat → Nat) (e : CoreExpr) :
    hasTaskRef tid (rename ρ e) = hasTaskRef tid e := by
  induction e generalizing ρ with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | var _ | recEmpty
  | stToken _ | refLoc _ _ | scopeToken _ | taskRef _ _ => rfl
  | add _ _ iha ihb | pair _ _ iha ihb | app _ _ iha ihb | letIn _ _ iha ihb
  | tailBind _ _ iha ihb | recExtend _ _ _ iha ihb | refNew _ _ iha ihb
  | refSet _ _ iha ihb | spawn _ _ iha ihb | handleTail _ _ _ iha ihb =>
    simp [rename, hasTaskRef, iha, ihb]
  | fst _ ih | snd _ ih | lam _ ih | tyLam _ ih | tyApp _ ih | rowLam _ ih | rowApp _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ _ ih | absurdVar _ ih
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
  | stFrame _ _ ih | scopeFrame _ _ ih =>
    simp [rename, hasTaskRef, ih]
  | ifElse _ _ _ ih₁ ih₂ ih₃ | matchVar _ _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [rename, hasTaskRef, ih₁, ih₂, ih₃]

theorem hasTaskRef_subst {tid : Nat} {σs : Nat → CoreExpr} {e : CoreExpr}
    (h : hasTaskRef tid (subst σs e) = true) :
    hasTaskRef tid e = true ∨ ∃ i, hasTaskRef tid (σs i) = true := by
  induction e generalizing σs with
  | unit | lit _ | int64Lit _ | floatLit _ | boolLit _ | strLit _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ =>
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
  | perform _ _ ih | mask _ _ ih | runSt _ ih | refGet _ ih | asyncScope _ ih | awaitTask _ ih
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
  | ifElse _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ ih₁ ih₂ ih₃ =>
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    simp [EvalCtx.plug, hasTaskRef, ctxHasTaskRef, ih, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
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
  | ifCtx _ _ _ ih | matchVarCtx _ _ _ _ ih | handleCtx _ _ _ _ ih =>
    rcases ih h with hC | hD
    · simp [ctxHasTaskRef, hC]
    · exact .inr hD
  | fstCtx _ ih | sndCtx _ ih | tyAppCtx _ ih | rowAppCtx _ ih | recSelectCtx _ _ ih
  | recRestrictCtx _ _ ih | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih | maskCtx _ _ ih
  | refGetCtx _ ih | stFrameCtx _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    exact ih h

/-- Pure/handler reduction never synthesizes unseen task handles. -/
theorem step_hasTaskRef_sub {tid : Nat} {e e' : CoreExpr}
    (hs : Step e e') (h : hasTaskRef tid e' = true) : hasTaskRef tid e = true := by
  induction hs with
  | addLit => cases h
  | ifTrue => simp [hasTaskRef, h]
  | ifFalse => simp [hasTaskRef, h]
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
  | maskRet _ => simpa [hasTaskRef] using h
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
  | ifStep _ ih | matchVarStep _ ih | handleStep _ ih =>
    simp only [hasTaskRef, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact .inl (.inl (ih h1))
    · exact .inl (.inr h2)
    · exact .inr h3
  | fstStep _ ih | sndStep _ ih | tyAppStep _ ih | rowAppStep _ ih
  | recSelectStep _ ih | recRestrictStep _ ih | injStep _ ih | absurdVarStep _ ih
  | performArg _ ih | maskStep _ ih | refGetStep _ ih | stFrameStep _ ih | awaitStep _ ih | scopeFrameStep _ ih =>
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
  | unit | lit | int64Lit | floatLit | boolLit | strLit | var _ | recEmpty | stToken _ | refLoc _ _ | scopeToken _ =>
    cases hRef
  | @taskRef _ _ _ _ h tid _ _ hlk =>
    simp only [hasTaskRef, beq_iff_eq] at hRef
    subst hRef
    exact hBound ((h, tid), _) (lookupAssoc_mem hlk)
  | lam _ ih | fst _ ih | snd _ ih | tyApp _ _ _ ih | rowApp _ _ _ ih
  | recSelect _ _ ih | recRestrict _ _ ih | inj _ ih | absurdVar _ ih
  | perform _ _ _ ih | mask _ _ _ ih | refGet _ _ ih | stFrame _ _ _ ih | awaitTask _ _ ih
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
  | ifElse _ _ _ ih₁ ih₂ ih₃ | matchVar _ _ _ ih₁ ih₂ ih₃ | handle _ _ _ _ _ ih₁ ih₂ ih₃ =>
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
  | performActive eff v ctx _ hu _ hlt =>
    cases owner with
    | none => rw [hOwner.2.1] at hlt; exact False.elim (Nat.not_lt_zero _ hlt)
    | some tid =>
      obtain ⟨t, _, _, _, _, hε, _⟩ := hOwner
      rw [hε] at hlt
      simp only [rowCount, userEff_ne_effScope hu t.region, ↓reduceIte, Nat.add_zero] at hlt
      exact False.elim (Nat.not_lt_zero _ hlt)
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


end Rowa.Soundness
