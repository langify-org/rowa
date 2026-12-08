import Syntax

namespace Rowa.Soundness

/-! ## 5. Delimited Evaluation Contexts, Deep Handler Semantics & Concurrent `ConfigStep` -/

/-- Call-by-value delimited evaluation contexts. -/
inductive EvalCtx where
  | hole
  | addL            (ctx : EvalCtx) (rhs : CoreExpr)
  | addR            (lhs : CoreExpr) (hv : IsValue lhs) (ctx : EvalCtx)
  | ifCtx           (ctx : EvalCtx) (thenBr elseBr : CoreExpr)
  | pairL           (ctx : EvalCtx) (snd : CoreExpr)
  | pairR           (fst : CoreExpr) (hv : IsValue fst) (ctx : EvalCtx)
  | fstCtx          (ctx : EvalCtx)
  | sndCtx          (ctx : EvalCtx)
  | appL            (ctx : EvalCtx) (arg : CoreExpr)
  | appR            (fn : CoreExpr) (hv : IsValue fn) (ctx : EvalCtx)
  | letL            (ctx : EvalCtx) (body : CoreExpr)
  | tailBindL       (ctx : EvalCtx) (body : CoreExpr)
  | tyAppCtx        (ctx : EvalCtx)
  | rowAppCtx       (ctx : EvalCtx)
  | recExtendVal    (lbl : String) (ctx : EvalCtx) (rec : CoreExpr)
  | recExtendTail   (lbl : String) (val : CoreExpr) (hv : IsValue val) (ctx : EvalCtx)
  | recSelectCtx    (ctx : EvalCtx) (lbl : String)
  | recRestrictCtx  (ctx : EvalCtx) (lbl : String)
  | injCtx          (lbl : String) (ctx : EvalCtx)
  | matchVarCtx     (ctx : EvalCtx) (lbl : String) (branch restBranch : CoreExpr)
  | absurdVarCtx    (ctx : EvalCtx)
  | performArg      (eff : String) (ctx : EvalCtx)
  | handleCtx       (eff : String) (ctx : EvalCtx) (retClause opClause : CoreExpr)
  | handleTailCtx   (eff : String) (ctx : EvalCtx) (opClause : CoreExpr)
  | refNewL         (ctx : EvalCtx) (init : CoreExpr)
  | refNewR         (st : CoreExpr) (hv : IsValue st) (ctx : EvalCtx)
  | refGetCtx       (ctx : EvalCtx)
  | refSetL         (ctx : EvalCtx) (val : CoreExpr)
  | refSetR         (r : CoreExpr) (hv : IsValue r) (ctx : EvalCtx)
  | stFrameCtx      (h : Nat) (ctx : EvalCtx)
  | spawnL          (ctx : EvalCtx) (thunk : CoreExpr)
  | spawnR          (sc : CoreExpr) (hv : IsValue sc) (ctx : EvalCtx)
  | awaitCtx        (ctx : EvalCtx)
  | scopeFrameCtx   (h : Nat) (ctx : EvalCtx)

def EvalCtx.plug : EvalCtx → CoreExpr → CoreExpr
  | .hole, focus                           => focus
  | .addL c e₂, focus                      => .add (c.plug focus) e₂
  | .addR v₁ _ c, focus                    => .add v₁ (c.plug focus)
  | .ifCtx c tb eb, focus                  => .ifElse (c.plug focus) tb eb
  | .pairL c e₂, focus                     => .pair (c.plug focus) e₂
  | .pairR v₁ _ c, focus                   => .pair v₁ (c.plug focus)
  | .fstCtx c, focus                       => .fst (c.plug focus)
  | .sndCtx c, focus                       => .snd (c.plug focus)
  | .appL c a, focus                       => .app (c.plug focus) a
  | .appR f _ c, focus                     => .app f (c.plug focus)
  | .letL c b, focus                       => .letIn (c.plug focus) b
  | .tailBindL c b, focus                  => .tailBind (c.plug focus) b
  | .tyAppCtx c, focus                     => .tyApp (c.plug focus)
  | .rowAppCtx c, focus                    => .rowApp (c.plug focus)
  | .recExtendVal l c r, focus             => .recExtend l (c.plug focus) r
  | .recExtendTail l v _ c, focus          => .recExtend l v (c.plug focus)
  | .recSelectCtx c l, focus               => .recSelect (c.plug focus) l
  | .recRestrictCtx c l, focus             => .recRestrict (c.plug focus) l
  | .injCtx l c, focus                     => .inj l (c.plug focus)
  | .matchVarCtx c l br rest, focus        => .matchVar (c.plug focus) l br rest
  | .absurdVarCtx c, focus                 => .absurdVar (c.plug focus)
  | .performArg eff c, focus               => .perform eff (c.plug focus)
  | .handleCtx eff c retCl opCl, focus     => .handle eff (c.plug focus) retCl opCl
  | .handleTailCtx eff c opCl, focus       => .handleTail eff (c.plug focus) opCl
  | .refNewL c init, focus                 => .refNew (c.plug focus) init
  | .refNewR st _ c, focus                 => .refNew st (c.plug focus)
  | .refGetCtx c, focus                    => .refGet (c.plug focus)
  | .refSetL c val, focus                  => .refSet (c.plug focus) val
  | .refSetR r _ c, focus                  => .refSet r (c.plug focus)
  | .stFrameCtx h c, focus                 => .stFrame h (c.plug focus)
  | .spawnL c th, focus                    => .spawn (c.plug focus) th
  | .spawnR sc _ c, focus                  => .spawn sc (c.plug focus)
  | .awaitCtx c, focus                     => .awaitTask (c.plug focus)
  | .scopeFrameCtx h c, focus              => .scopeFrame h (c.plug focus)

/-- Compose an outer context around an inner context: `(c₁.comp c₂).plug e = c₁.plug (c₂.plug e)`. -/
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | .hole, c₂                         => c₂
  | .addL c₁ e₂, c₂                   => .addL (c₁.comp c₂) e₂
  | .addR v₁ hv c₁, c₂                => .addR v₁ hv (c₁.comp c₂)
  | .ifCtx c₁ tb eb, c₂               => .ifCtx (c₁.comp c₂) tb eb
  | .pairL c₁ e₂, c₂                  => .pairL (c₁.comp c₂) e₂
  | .pairR v₁ hv c₁, c₂               => .pairR v₁ hv (c₁.comp c₂)
  | .fstCtx c₁, c₂                    => .fstCtx (c₁.comp c₂)
  | .sndCtx c₁, c₂                    => .sndCtx (c₁.comp c₂)
  | .appL c₁ a, c₂                    => .appL (c₁.comp c₂) a
  | .appR f hv c₁, c₂                 => .appR f hv (c₁.comp c₂)
  | .letL c₁ b, c₂                    => .letL (c₁.comp c₂) b
  | .tailBindL c₁ b, c₂               => .tailBindL (c₁.comp c₂) b
  | .tyAppCtx c₁, c₂                  => .tyAppCtx (c₁.comp c₂)
  | .rowAppCtx c₁, c₂                 => .rowAppCtx (c₁.comp c₂)
  | .recExtendVal l c₁ r, c₂          => .recExtendVal l (c₁.comp c₂) r
  | .recExtendTail l v hv c₁, c₂      => .recExtendTail l v hv (c₁.comp c₂)
  | .recSelectCtx c₁ l, c₂            => .recSelectCtx (c₁.comp c₂) l
  | .recRestrictCtx c₁ l, c₂          => .recRestrictCtx (c₁.comp c₂) l
  | .injCtx l c₁, c₂                  => .injCtx l (c₁.comp c₂)
  | .matchVarCtx c₁ l br rest, c₂     => .matchVarCtx (c₁.comp c₂) l br rest
  | .absurdVarCtx c₁, c₂              => .absurdVarCtx (c₁.comp c₂)
  | .performArg eff c₁, c₂            => .performArg eff (c₁.comp c₂)
  | .handleCtx eff c₁ retCl opCl, c₂  => .handleCtx eff (c₁.comp c₂) retCl opCl
  | .handleTailCtx eff c₁ opCl, c₂    => .handleTailCtx eff (c₁.comp c₂) opCl
  | .refNewL c₁ init, c₂              => .refNewL (c₁.comp c₂) init
  | .refNewR st hv c₁, c₂             => .refNewR st hv (c₁.comp c₂)
  | .refGetCtx c₁, c₂                 => .refGetCtx (c₁.comp c₂)
  | .refSetL c₁ val, c₂               => .refSetL (c₁.comp c₂) val
  | .refSetR r hv c₁, c₂              => .refSetR r hv (c₁.comp c₂)
  | .stFrameCtx h c₁, c₂              => .stFrameCtx h (c₁.comp c₂)
  | .spawnL c₁ th, c₂                 => .spawnL (c₁.comp c₂) th
  | .spawnR sc hv c₁, c₂              => .spawnR sc hv (c₁.comp c₂)
  | .awaitCtx c₁, c₂                  => .awaitCtx (c₁.comp c₂)
  | .scopeFrameCtx h c₁, c₂           => .scopeFrameCtx h (c₁.comp c₂)

theorem EvalCtx.comp_plug (c₁ c₂ : EvalCtx) (focus : CoreExpr) :
    (c₁.comp c₂).plug focus = c₁.plug (c₂.plug focus) := by
  induction c₁ with
  | hole => rfl
  | addL _ _ ih | addR _ _ _ ih | ifCtx _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tailBindL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih | refNewL _ _ ih | refNewR _ _ _ ih
  | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih | stFrameCtx _ _ ih
  | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.comp, EvalCtx.plug, ih]

/-- Shift free De Bruijn variables across all subterms of an `EvalCtx` (used when binding the
    delimited continuation parameter `λ x. handle eff ((ctx.shift (· + 1)).plug (.var 0)) ...`). -/
def EvalCtx.shift (ρ : Nat → Nat) : EvalCtx → EvalCtx
  | .hole                           => .hole
  | .addL c e₂                      => .addL (c.shift ρ) (rename ρ e₂)
  | .addR v₁ hv c                   => .addR (rename ρ v₁) (isValue_rename ρ hv) (c.shift ρ)
  | .ifCtx c tb eb                  => .ifCtx (c.shift ρ) (rename ρ tb) (rename ρ eb)
  | .pairL c e₂                     => .pairL (c.shift ρ) (rename ρ e₂)
  | .pairR v₁ hv c                  => .pairR (rename ρ v₁) (isValue_rename ρ hv) (c.shift ρ)
  | .fstCtx c                       => .fstCtx (c.shift ρ)
  | .sndCtx c                       => .sndCtx (c.shift ρ)
  | .appL c a                       => .appL (c.shift ρ) (rename ρ a)
  | .appR f hv c                    => .appR (rename ρ f) (isValue_rename ρ hv) (c.shift ρ)
  | .letL c b                       => .letL (c.shift ρ) (rename (liftRen ρ) b)
  | .tailBindL c b                  => .tailBindL (c.shift ρ) (rename (liftRen ρ) b)
  | .tyAppCtx c                     => .tyAppCtx (c.shift ρ)
  | .rowAppCtx c                    => .rowAppCtx (c.shift ρ)
  | .recExtendVal l c r             => .recExtendVal l (c.shift ρ) (rename ρ r)
  | .recExtendTail l v hv c         => .recExtendTail l (rename ρ v) (isValue_rename ρ hv) (c.shift ρ)
  | .recSelectCtx c l               => .recSelectCtx (c.shift ρ) l
  | .recRestrictCtx c l             => .recRestrictCtx (c.shift ρ) l
  | .injCtx l c                     => .injCtx l (c.shift ρ)
  | .matchVarCtx c l br rest        => .matchVarCtx (c.shift ρ) l (rename (liftRen ρ) br) (rename (liftRen ρ) rest)
  | .absurdVarCtx c                 => .absurdVarCtx (c.shift ρ)
  | .performArg eff c               => .performArg eff (c.shift ρ)
  | .handleCtx eff c retCl opCl     => .handleCtx eff (c.shift ρ) (rename ρ retCl) (rename ρ opCl)
  | .handleTailCtx eff c opCl       => .handleTailCtx eff (c.shift ρ) (rename (liftRen ρ) opCl)
  | .refNewL c init                 => .refNewL (c.shift ρ) (rename ρ init)
  | .refNewR st hv c                => .refNewR (rename ρ st) (isValue_rename ρ hv) (c.shift ρ)
  | .refGetCtx c                    => .refGetCtx (c.shift ρ)
  | .refSetL c val                  => .refSetL (c.shift ρ) (rename ρ val)
  | .refSetR r hv c                 => .refSetR (rename ρ r) (isValue_rename ρ hv) (c.shift ρ)
  | .stFrameCtx h c                 => .stFrameCtx h (c.shift ρ)
  | .spawnL c th                    => .spawnL (c.shift ρ) (rename ρ th)
  | .spawnR sc hv c                 => .spawnR (rename ρ sc) (isValue_rename ρ hv) (c.shift ρ)
  | .awaitCtx c                     => .awaitCtx (c.shift ρ)
  | .scopeFrameCtx h c              => .scopeFrameCtx h (c.shift ρ)

theorem EvalCtx.rename_plug (ρ : Nat → Nat) (ctx : EvalCtx) (focus : CoreExpr) :
    rename ρ (ctx.plug focus) = (ctx.shift ρ).plug (rename ρ focus) := by
  induction ctx with
  | hole => rfl
  | addL _ _ ih | addR _ _ _ ih | ifCtx _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | letL _ _ ih | tailBindL _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | matchVarCtx _ _ _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | handleCtx _ _ _ _ ih | handleTailCtx _ _ _ ih | refNewL _ _ ih | refNewR _ _ _ ih
  | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih | stFrameCtx _ _ ih
  | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp [EvalCtx.plug, EvalCtx.shift, rename, ih]

theorem EvalCtx.subst0_shift_plug (w : CoreExpr) (ctx : EvalCtx) (focus : CoreExpr) :
    subst0 w ((ctx.shift (· + 1)).plug focus) = ctx.plug (subst0 w focus) := by
  have hsh : ∀ e, subst (singleSubst w) (rename (· + 1) e) = e := subst0_shift w
  induction ctx with
  | hole => rfl
  | addL _ _ ih | addR _ _ _ ih | ifCtx _ _ _ ih | pairL _ _ ih | pairR _ _ _ ih | fstCtx _ ih | sndCtx _ ih
  | appL _ _ ih | appR _ _ _ ih | tyAppCtx _ ih | rowAppCtx _ ih
  | recExtendVal _ _ _ ih | recExtendTail _ _ _ _ ih | recSelectCtx _ _ ih | recRestrictCtx _ _ ih
  | injCtx _ _ ih | absurdVarCtx _ ih | performArg _ _ ih
  | handleCtx _ _ _ _ ih | refNewL _ _ ih | refNewR _ _ _ ih
  | refGetCtx _ ih | refSetL _ _ ih | refSetR _ _ _ ih | stFrameCtx _ _ ih
  | spawnL _ _ ih | spawnR _ _ _ ih | awaitCtx _ ih | scopeFrameCtx _ _ ih =>
    simp only [subst0] at ih ⊢
    simp [EvalCtx.shift, EvalCtx.plug, subst, ih, hsh]
  | letL _ _ ih | tailBindL _ _ ih =>
    simp only [subst0] at ih ⊢
    simp [EvalCtx.shift, EvalCtx.plug, subst, ih, subst_liftSubst_shift]
  | matchVarCtx _ _ _ _ ih =>
    simp only [subst0] at ih ⊢
    simp [EvalCtx.shift, EvalCtx.plug, subst, ih, subst_liftSubst_shift]
  | handleTailCtx _ _ _ ih =>
    simp only [subst0] at ih ⊢
    simp [EvalCtx.shift, EvalCtx.plug, subst, ih, subst_liftSubst_shift]

/-- Whether `ctx` already intercepts `eff` via an inner `handle` or `handleTail` frame. -/
def EvalCtx.handles : EvalCtx → String → Bool
  | .hole, _                        => false
  | .addL c _, e                    => c.handles e
  | .addR _ _ c, e                  => c.handles e
  | .ifCtx c _ _, e                 => c.handles e
  | .pairL c _, e                   => c.handles e
  | .pairR _ _ c, e                 => c.handles e
  | .fstCtx c, e                    => c.handles e
  | .sndCtx c, e                    => c.handles e
  | .appL c _, e                    => c.handles e
  | .appR _ _ c, e                  => c.handles e
  | .letL c _, e                    => c.handles e
  | .tailBindL c _, e               => c.handles e
  | .tyAppCtx c, e                  => c.handles e
  | .rowAppCtx c, e                 => c.handles e
  | .recExtendVal _ c _, e          => c.handles e
  | .recExtendTail _ _ _ c, e       => c.handles e
  | .recSelectCtx c _, e            => c.handles e
  | .recRestrictCtx c _, e          => c.handles e
  | .injCtx _ c, e                  => c.handles e
  | .matchVarCtx c _ _ _, e         => c.handles e
  | .absurdVarCtx c, e              => c.handles e
  | .performArg _ c, e              => c.handles e
  | .handleCtx hEff c _ _, e        => (hEff == e) || c.handles e
  | .handleTailCtx hEff c _, e      => (hEff == e) || c.handles e
  | .refNewL c _, e                 => c.handles e
  | .refNewR _ _ c, e               => c.handles e
  | .refGetCtx c, e                 => c.handles e
  | .refSetL c _, e                 => c.handles e
  | .refSetR _ _ c, e               => c.handles e
  | .stFrameCtx _ c, e              => c.handles e
  | .spawnL c _, e                  => c.handles e
  | .spawnR _ _ c, e                => c.handles e
  | .awaitCtx c, e                  => c.handles e
  | .scopeFrameCtx _ c, e           => c.handles e

/-- Whether `ctx` crosses an active linear region delimiter (`stFrameCtx` or `scopeFrameCtx`). -/
def EvalCtx.crossesRegionFrame : EvalCtx → Bool
  | .hole                      => false
  | .addL c _                  => c.crossesRegionFrame
  | .addR _ _ c                => c.crossesRegionFrame
  | .ifCtx c _ _               => c.crossesRegionFrame
  | .pairL c _                 => c.crossesRegionFrame
  | .pairR _ _ c               => c.crossesRegionFrame
  | .fstCtx c                  => c.crossesRegionFrame
  | .sndCtx c                  => c.crossesRegionFrame
  | .appL c _                  => c.crossesRegionFrame
  | .appR _ _ c                => c.crossesRegionFrame
  | .letL c _                  => c.crossesRegionFrame
  | .tailBindL _ _             => true
  | .tyAppCtx c                => c.crossesRegionFrame
  | .rowAppCtx c               => c.crossesRegionFrame
  | .recExtendVal _ c _        => c.crossesRegionFrame
  | .recExtendTail _ _ _ c     => c.crossesRegionFrame
  | .recSelectCtx c _          => c.crossesRegionFrame
  | .recRestrictCtx c _        => c.crossesRegionFrame
  | .injCtx _ c                => c.crossesRegionFrame
  | .matchVarCtx c _ _ _       => c.crossesRegionFrame
  | .absurdVarCtx c            => c.crossesRegionFrame
  | .performArg _ c            => c.crossesRegionFrame
  | .handleCtx _ c _ _         => c.crossesRegionFrame
  | .handleTailCtx _ c _       => c.crossesRegionFrame
  | .refNewL c _               => c.crossesRegionFrame
  | .refNewR _ _ c             => c.crossesRegionFrame
  | .refGetCtx c               => c.crossesRegionFrame
  | .refSetL c _               => c.crossesRegionFrame
  | .refSetR _ _ c             => c.crossesRegionFrame
  | .stFrameCtx _ _            => true
  | .spawnL c _                => c.crossesRegionFrame
  | .spawnR _ _ c              => c.crossesRegionFrame
  | .awaitCtx c                => c.crossesRegionFrame
  | .scopeFrameCtx _ _         => true

/-- Wrap a newly spawned fiber expression in the enclosing 1-shot tail-resumptive (`handleTail`)
    handlers from its `spawn` call site, preserving outside-in lexical handler order. -/
def EvalCtx.wrapTailHandlers : EvalCtx → CoreExpr → CoreExpr
  | .hole, d                        => d
  | .addL c _, d                    => c.wrapTailHandlers d
  | .addR _ _ c, d                  => c.wrapTailHandlers d
  | .ifCtx c _ _, d                 => c.wrapTailHandlers d
  | .pairL c _, d                   => c.wrapTailHandlers d
  | .pairR _ _ c, d                 => c.wrapTailHandlers d
  | .fstCtx c, d                    => c.wrapTailHandlers d
  | .sndCtx c, d                    => c.wrapTailHandlers d
  | .appL c _, d                    => c.wrapTailHandlers d
  | .appR _ _ c, d                  => c.wrapTailHandlers d
  | .letL c _, d                    => c.wrapTailHandlers d
  | .tailBindL c _, d               => c.wrapTailHandlers d
  | .tyAppCtx c, d                  => c.wrapTailHandlers d
  | .rowAppCtx c, d                 => c.wrapTailHandlers d
  | .recExtendVal _ c _, d          => c.wrapTailHandlers d
  | .recExtendTail _ _ _ c, d       => c.wrapTailHandlers d
  | .recSelectCtx c _, d            => c.wrapTailHandlers d
  | .recRestrictCtx c _, d          => c.wrapTailHandlers d
  | .injCtx _ c, d                  => c.wrapTailHandlers d
  | .matchVarCtx c _ _ _, d         => c.wrapTailHandlers d
  | .absurdVarCtx c, d              => c.wrapTailHandlers d
  | .performArg _ c, d              => c.wrapTailHandlers d
  | .handleCtx _ c _ _, d           => c.wrapTailHandlers d
  | .handleTailCtx eff c opCl, d    => .handleTail eff (c.wrapTailHandlers d) opCl
  | .refNewL c _, d                 => c.wrapTailHandlers d
  | .refNewR _ _ c, d               => c.wrapTailHandlers d
  | .refGetCtx c, d                 => c.wrapTailHandlers d
  | .refSetL c _, d                 => c.wrapTailHandlers d
  | .refSetR _ _ c, d               => c.wrapTailHandlers d
  | .stFrameCtx _ c, d              => c.wrapTailHandlers d
  | .spawnL c _, d                  => c.wrapTailHandlers d
  | .spawnR _ _ c, d                => c.wrapTailHandlers d
  | .awaitCtx c, d                  => c.wrapTailHandlers d
  | .scopeFrameCtx _ c, d           => c.wrapTailHandlers d

/-- Pure & delimited-effect small-step operational semantics.
    Crucially, `handlePerform` and `handleTailPerform` evaluate the handler clause **outside** the
    captured delimited context `ctx`, passing the re-wrapped delimited continuation
    `λ x. handle eff ((ctx.shift (· + 1)).plug (.var 0)) ...` as a first-class continuation value! -/
inductive Step : CoreExpr → CoreExpr → Prop where
  | addLit {n₁ n₂ : Int} :
      Step (.add (.lit n₁) (.lit n₂)) (.lit (n₁ + n₂))
  | ifTrue {tb eb : CoreExpr} :
      Step (.ifElse (.boolLit true) tb eb) tb
  | ifFalse {tb eb : CoreExpr} :
      Step (.ifElse (.boolLit false) tb eb) eb
  | fstPair {v₁ v₂ : CoreExpr} :
      IsValue v₁ →
      IsValue v₂ →
      Step (.fst (.pair v₁ v₂)) v₁
  | sndPair {v₁ v₂ : CoreExpr} :
      IsValue v₁ →
      IsValue v₂ →
      Step (.snd (.pair v₁ v₂)) v₂
  | beta {body v : CoreExpr} :
      IsValue v →
      Step (.app (.lam body) v) (subst0 v body)
  | letVal {v body : CoreExpr} :
      IsValue v →
      Step (.letIn v body) (subst0 v body)
  | tailBindVal {v body : CoreExpr} :
      IsValue v →
      Step (.tailBind v body) (subst0 v body)
  | tyBeta {body : CoreExpr} :
      Step (.tyApp (.tyLam body)) body
  | rowBeta {body : CoreExpr} :
      Step (.rowApp (.rowLam body)) body
  | recSelectHit {l : String} {v recVal : CoreExpr} :
      IsValue v →
      IsValue recVal →
      Step (.recSelect (.recExtend l v recVal) l) v
  | recSelectMiss {l l' : String} {v recVal : CoreExpr} :
      l ≠ l' →
      IsValue v →
      IsValue recVal →
      Step (.recSelect (.recExtend l' v recVal) l) (.recSelect recVal l)
  | recRestrictHit {l : String} {v recVal : CoreExpr} :
      IsValue v →
      IsValue recVal →
      Step (.recRestrict (.recExtend l v recVal) l) recVal
  | recRestrictMiss {l l' : String} {v recVal : CoreExpr} :
      l ≠ l' →
      IsValue v →
      IsValue recVal →
      Step (.recRestrict (.recExtend l' v recVal) l)
           (.recExtend l' v (.recRestrict recVal l))
  | matchVarHit {l : String} {v branch restBranch : CoreExpr} :
      IsValue v →
      Step (.matchVar (.inj l v) l branch restBranch) (subst0 v branch)
  | matchVarMiss {l l' : String} {v branch restBranch : CoreExpr} :
      l' ≠ l →
      IsValue v →
      Step (.matchVar (.inj l' v) l branch restBranch) (subst0 (.inj l' v) restBranch)
  | handleRet {eff : String} {v retCl opCl : CoreExpr} :
      IsValue v →
      Step (.handle eff v retCl opCl) (.app retCl v)
  | handlePerform {eff : String} {ctx : EvalCtx} {v retCl opCl : CoreExpr} :
      IsValue v →
      ctx.handles eff = false →
      Step (.handle eff (ctx.plug (.perform eff v)) retCl opCl)
           (.app (.app opCl v)
                 (.lam (.handle eff ((ctx.shift (· + 1)).plug (.var 0))
                                (rename (· + 1) retCl)
                                (rename (· + 1) opCl))))
  | handleTailRet {eff : String} {v opCl : CoreExpr} :
      IsValue v →
      Step (.handleTail eff v opCl) v
  | handleTailPerform {eff : String} {ctx : EvalCtx} {v opCl : CoreExpr} :
      IsValue v →
      ctx.handles eff = false →
      Step (.handleTail eff (ctx.plug (.perform eff v)) opCl)
           (.tailBind (subst0 v opCl)
                      (.handleTail eff ((ctx.shift (· + 1)).plug (.var 0))
                                   (rename (liftRen (· + 1)) opCl)))
  -- Call-by-value congruence rules
  | addL {e₁ e₁' e₂} : Step e₁ e₁' → Step (.add e₁ e₂) (.add e₁' e₂)
  | addR {v₁ e₂ e₂'} : IsValue v₁ → Step e₂ e₂' → Step (.add v₁ e₂) (.add v₁ e₂')
  | ifStep {c c' tb eb} : Step c c' → Step (.ifElse c tb eb) (.ifElse c' tb eb)
  | pairL {e₁ e₁' e₂} : Step e₁ e₁' → Step (.pair e₁ e₂) (.pair e₁' e₂)
  | pairR {v₁ e₂ e₂'} : IsValue v₁ → Step e₂ e₂' → Step (.pair v₁ e₂) (.pair v₁ e₂')
  | fstStep {p p'} : Step p p' → Step (.fst p) (.fst p')
  | sndStep {p p'} : Step p p' → Step (.snd p) (.snd p')
  | appL {f f' a} : Step f f' → Step (.app f a) (.app f' a)
  | appR {f a a'} : IsValue f → Step a a' → Step (.app f a) (.app f a')
  | letL {v v' b} : Step v v' → Step (.letIn v b) (.letIn v' b)
  | tailBindL {v v' b} : Step v v' → Step (.tailBind v b) (.tailBind v' b)
  | tyAppStep {p p'} : Step p p' → Step (.tyApp p) (.tyApp p')
  | rowAppStep {p p'} : Step p p' → Step (.rowApp p) (.rowApp p')
  | recExtendVal {l v v' r} : Step v v' → Step (.recExtend l v r) (.recExtend l v' r)
  | recExtendTail {l v r r'} : IsValue v → Step r r' → Step (.recExtend l v r) (.recExtend l v r')
  | recSelectStep {r r' l} : Step r r' → Step (.recSelect r l) (.recSelect r' l)
  | recRestrictStep {r r' l} : Step r r' → Step (.recRestrict r l) (.recRestrict r' l)
  | injStep {l v v'} : Step v v' → Step (.inj l v) (.inj l v')
  | matchVarStep {s s' l br rest} :
      Step s s' → Step (.matchVar s l br rest) (.matchVar s' l br rest)
  | absurdVarStep {s s'} : Step s s' → Step (.absurdVar s) (.absurdVar s')
  | performArg {eff a a'} : Step a a' → Step (.perform eff a) (.perform eff a')
  | handleStep {eff b b' retCl opCl} :
      Step b b' → Step (.handle eff b retCl opCl) (.handle eff b' retCl opCl)
  | handleTailStep {eff b b' opCl} :
      Step b b' → Step (.handleTail eff b opCl) (.handleTail eff b' opCl)
  | refNewL {st st' init} : Step st st' → Step (.refNew st init) (.refNew st' init)
  | refNewR {st init init'} : IsValue st → Step init init' → Step (.refNew st init) (.refNew st init')
  | refGetStep {r r'} : Step r r' → Step (.refGet r) (.refGet r')
  | refSetL {r r' val} : Step r r' → Step (.refSet r val) (.refSet r' val)
  | refSetR {r val val'} : IsValue r → Step val val' → Step (.refSet r val) (.refSet r val')
  | stFrameStep {h b b'} : Step b b' → Step (.stFrame h b) (.stFrame h b')
  | spawnL {sc sc' th} : Step sc sc' → Step (.spawn sc th) (.spawn sc' th)
  | spawnR {sc th th'} : IsValue sc → Step th th' → Step (.spawn sc th) (.spawn sc th')
  | awaitStep {tk tk'} : Step tk tk' → Step (.awaitTask tk) (.awaitTask tk')
  | scopeFrameStep {h b b'} : Step b b' → Step (.scopeFrame h b) (.scopeFrame h b')

/-- Reflexive-transitive multi-step expression reduction. -/
inductive Steps : CoreExpr → CoreExpr → Prop where
  | refl (e : CoreExpr) : Steps e e
  | head {e₁ e₂ e₃ : CoreExpr} : Step e₁ e₂ → Steps e₂ e₃ → Steps e₁ e₃

theorem Steps.trans {e₁ e₂ e₃ : CoreExpr} (h₁ : Steps e₁ e₂) (h₂ : Steps e₂ e₃) :
    Steps e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | head hs _ ih => exact .head hs (ih h₂)

theorem EvalCtx.plug_step (ctx : EvalCtx) {e e' : CoreExpr} (hs : Step e e') :
    Step (ctx.plug e) (ctx.plug e') := by
  induction ctx with
  | hole => exact hs
  | addL _ _ ih => exact .addL ih
  | addR _ hv _ ih => exact .addR hv ih
  | ifCtx _ _ _ ih => exact .ifStep ih
  | pairL _ _ ih => exact .pairL ih
  | pairR _ hv _ ih => exact .pairR hv ih
  | fstCtx _ ih => exact .fstStep ih
  | sndCtx _ ih => exact .sndStep ih
  | appL _ _ ih => exact .appL ih
  | appR _ hv _ ih => exact .appR hv ih
  | letL _ _ ih => exact .letL ih
  | tailBindL _ _ ih => exact .tailBindL ih
  | tyAppCtx _ ih => exact .tyAppStep ih
  | rowAppCtx _ ih => exact .rowAppStep ih
  | recExtendVal _ _ _ ih => exact .recExtendVal ih
  | recExtendTail _ _ hv _ ih => exact .recExtendTail hv ih
  | recSelectCtx _ _ ih => exact .recSelectStep ih
  | recRestrictCtx _ _ ih => exact .recRestrictStep ih
  | injCtx _ _ ih => exact .injStep ih
  | matchVarCtx _ _ _ _ ih => exact .matchVarStep ih
  | absurdVarCtx _ ih => exact .absurdVarStep ih
  | performArg _ _ ih => exact .performArg ih
  | handleCtx _ _ _ _ ih => exact .handleStep ih
  | handleTailCtx _ _ _ ih => exact .handleTailStep ih
  | refNewL _ _ ih => exact .refNewL ih
  | refNewR _ hv _ ih => exact .refNewR hv ih
  | refGetCtx _ ih => exact .refGetStep ih
  | refSetL _ _ ih => exact .refSetL ih
  | refSetR _ hv _ ih => exact .refSetR hv ih
  | stFrameCtx _ _ ih => exact .stFrameStep ih
  | spawnL _ _ ih => exact .spawnL ih
  | spawnR _ hv _ ih => exact .spawnR hv ih
  | awaitCtx _ ih => exact .awaitStep ih
  | scopeFrameCtx _ _ ih => exact .scopeFrameStep ih

/-! ### Runtime Region Store, Mutable Heap & Concurrent Fiber Pool (`Config` & `ConfigStep`) -/

/-- Lifecycle state of an allocated `St<h>` or `AsyncScope<h>` region.
    Once a region transitions to `.retired`, all operations on `h` have **no** `ConfigStep`
    transition (modeling an immediate Use-After-Scope stuck fault if ever reached). -/
inductive RegionStatus where
  | activeSt    (owner : Option Nat) -- `none` = main fiber, `some tid` = task `tid`
  | activeScope
  | retired
  deriving DecidableEq, Repr

structure HeapCell where
  region : Nat
  addr   : Nat
  val    : CoreExpr
  deriving Repr

structure TaskEntry where
  tid    : Nat
  region : Nat
  expr   : CoreExpr
  deriving Repr

structure Config where
  main       : CoreExpr
  tasks      : List TaskEntry
  heap       : List HeapCell
  regions    : List (Nat × RegionStatus)
  nextRegion : Nat
  nextAddr   : Nat
  nextTid    : Nat
  deriving Repr

def initConfig (prog : CoreExpr) : Config :=
  { main       := prog
    tasks      := []
    heap       := []
    regions    := []
    nextRegion := 0
    nextAddr   := 0
    nextTid    := 0 }

def lookupRegion : List (Nat × RegionStatus) → Nat → Option RegionStatus
  | [], _ => none
  | (r, st) :: tl, h => if r = h then some st else lookupRegion tl h

def setRegion : List (Nat × RegionStatus) → Nat → RegionStatus → List (Nat × RegionStatus)
  | [], h, st => [(h, st)]
  | (r, oldSt) :: tl, h, st =>
      if r = h then (r, st) :: tl else (r, oldSt) :: setRegion tl h st

def lookupHeap : List HeapCell → Nat → Nat → Option CoreExpr
  | [], _, _ => none
  | cell :: tl, h, a =>
      if cell.region = h ∧ cell.addr = a then some cell.val else lookupHeap tl h a

def updateHeap : List HeapCell → Nat → Nat → CoreExpr → List HeapCell
  | [], _, _, _ => []
  | cell :: tl, h, a, v =>
      if cell.region = h ∧ cell.addr = a then
        { cell with val := v } :: tl
      else
        cell :: updateHeap tl h a v

def lookupTask : List TaskEntry → Nat → Option TaskEntry
  | [], _ => none
  | t :: tl, tid => if t.tid = tid then some t else lookupTask tl tid

def updateTaskExpr : List TaskEntry → Nat → CoreExpr → List TaskEntry
  | [], _, _ => []
  | t :: tl, tid, e' =>
      if t.tid = tid then { t with expr := e' } :: tl else t :: updateTaskExpr tl tid e'

/-- Single-thread transition for thread `owner` (`none` = `main`, `some tid` = spawned fiber `tid`),
    stepping expression `e` to `e'` and updating shared `Config` store/nursery state.
    Notice every region operation (`refNew`, `refGet`, `refSet`, `stFrameExit`, `spawn`,
    `awaitTask`, `scopeFrameExit`) strictly requires the target region `h` to be **active**
    (`.activeSt owner` or `.activeScope`), so touching a `.retired` region is genuinely stuck! -/
inductive ThreadStep (owner : Option Nat) : Config → CoreExpr → Config → CoreExpr → Prop where
  | pureStep {cfg : Config} {e e' : CoreExpr} :
      Step e e' →
      ThreadStep owner cfg e cfg e'
  | runStEnter {cfg : Config} {ctx : EvalCtx} {fnExpr : CoreExpr} :
      ThreadStep owner cfg
        (ctx.plug (.runSt fnExpr))
        { cfg with
            regions    := (cfg.nextRegion, .activeSt owner) :: cfg.regions
            nextRegion := cfg.nextRegion + 1 }
        (ctx.plug (.stFrame cfg.nextRegion (.app fnExpr (.stToken cfg.nextRegion))))
  | stFrameExit {cfg : Config} {ctx : EvalCtx} {h : Nat} {v : CoreExpr} :
      IsValue v →
      lookupRegion cfg.regions h = some (.activeSt owner) →
      ThreadStep owner cfg
        (ctx.plug (.stFrame h v))
        { cfg with regions := setRegion cfg.regions h .retired }
        (ctx.plug v)
  | refNewStep {cfg : Config} {ctx : EvalCtx} {h : Nat} {v : CoreExpr} :
      IsValue v →
      lookupRegion cfg.regions h = some (.activeSt owner) →
      ThreadStep owner cfg
        (ctx.plug (.refNew (.stToken h) v))
        { cfg with
            heap     := { region := h, addr := cfg.nextAddr, val := v } :: cfg.heap
            nextAddr := cfg.nextAddr + 1 }
        (ctx.plug (.refLoc h cfg.nextAddr))
  | refGetStep {cfg : Config} {ctx : EvalCtx} {h addr : Nat} {v : CoreExpr} :
      lookupRegion cfg.regions h = some (.activeSt owner) →
      lookupHeap cfg.heap h addr = some v →
      ThreadStep owner cfg
        (ctx.plug (.refGet (.refLoc h addr)))
        cfg
        (ctx.plug v)
  | refSetStep {cfg : Config} {ctx : EvalCtx} {h addr : Nat} {v oldV : CoreExpr} :
      IsValue v →
      lookupRegion cfg.regions h = some (.activeSt owner) →
      lookupHeap cfg.heap h addr = some oldV →
      ThreadStep owner cfg
        (ctx.plug (.refSet (.refLoc h addr) v))
        { cfg with heap := updateHeap cfg.heap h addr v }
        (ctx.plug .unit)
  | asyncScopeEnter {cfg : Config} {ctx : EvalCtx} {fnExpr : CoreExpr} :
      ThreadStep owner cfg
        (ctx.plug (.asyncScope fnExpr))
        { cfg with
            regions    := (cfg.nextRegion, .activeScope) :: cfg.regions
            nextRegion := cfg.nextRegion + 1 }
        (ctx.plug (.scopeFrame cfg.nextRegion (.app fnExpr (.scopeToken cfg.nextRegion))))
  | scopeFrameExit {cfg : Config} {ctx : EvalCtx} {h : Nat} {v : CoreExpr} :
      IsValue v →
      lookupRegion cfg.regions h = some .activeScope →
      (∀ t ∈ cfg.tasks, t.region = h → IsValue t.expr) →
      ThreadStep owner cfg
        (ctx.plug (.scopeFrame h v))
        { cfg with regions := setRegion cfg.regions h .retired }
        (ctx.plug v)
  | spawnStep {cfg : Config} {ctx : EvalCtx} {h : Nat} {vThunk : CoreExpr} :
      IsValue vThunk →
      lookupRegion cfg.regions h = some .activeScope →
      ThreadStep owner cfg
        (ctx.plug (.spawn (.scopeToken h) vThunk))
        { cfg with
            tasks   := cfg.tasks ++ [{ tid := cfg.nextTid, region := h,
                                       expr := ctx.wrapTailHandlers (.app vThunk .unit) }]
            nextTid := cfg.nextTid + 1 }
        (ctx.plug (.taskRef h cfg.nextTid))
  | awaitTaskStep {cfg : Config} {ctx : EvalCtx} {h tid : Nat} {t : TaskEntry} :
      lookupRegion cfg.regions h = some .activeScope →
      lookupTask cfg.tasks tid = some t →
      IsValue t.expr →
      ThreadStep owner cfg
        (ctx.plug (.awaitTask (.taskRef h tid)))
        cfg
        (ctx.plug t.expr)

/-- True nondeterministic concurrent configuration transition:
    at every step, the scheduler nondeterministically steps **either** the main expression
    (`stepMain`) **or** any active spawned fiber `t` in `cfg.tasks` (`stepTask`). -/
inductive ConfigStep : Config → Config → Prop where
  | stepMain {cfg st' : Config} {main' : CoreExpr} :
      ThreadStep none cfg cfg.main st' main' →
      ConfigStep cfg { st' with main := main' }
  | stepTask {cfg st' : Config} {t : TaskEntry} {expr' : CoreExpr} :
      lookupTask cfg.tasks t.tid = some t →
      ThreadStep (some t.tid) cfg t.expr st' expr' →
      ConfigStep cfg { st' with tasks := updateTaskExpr st'.tasks t.tid expr' }

/-- Reflexive-transitive concurrent configuration execution. -/
inductive ConfigSteps : Config → Config → Prop where
  | refl (cfg : Config) : ConfigSteps cfg cfg
  | head {c₁ c₂ c₃ : Config} : ConfigStep c₁ c₂ → ConfigSteps c₂ c₃ → ConfigSteps c₁ c₃

theorem ConfigSteps.trans {c₁ c₂ c₃ : Config}
    (h₁ : ConfigSteps c₁ c₂) (h₂ : ConfigSteps c₂ c₃) : ConfigSteps c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | head hs _ ih => exact .head hs (ih h₂)


end Rowa.Soundness
