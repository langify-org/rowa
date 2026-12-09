import Frames

namespace Rowa.Soundness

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
        rowCount l ε_thr ≤ rowCount l (.extend (effScope h) (CoreTy.region h) .empty) := by
      intro l huL _
      cases owner with
      | none => rw [hOwner.2.1]; exact Nat.zero_le _
      | some tid =>
        obtain ⟨t, _, _, hε, _⟩ := hOwner
        rw [hε]
        simp only [rowCount, userEff_ne_effScope huL t.region, ↓reduceIte, Nat.add_zero]
        exact Nat.zero_le _
    have hWfTgt : WfEffRow (.extend (effScope h) (CoreTy.region h) .empty) :=
      ⟨(effPayload_effScope h).symm, trivial⟩
    have hAppTy : HasType sig S' [] ε_th (.app vThunk .unit) τ_val :=
      .app (.refl ε_th) ((value_any_eff hvThunk hvThunkTy).weakenStore hext) .unit
    have hNewTaskTy : HasType sig S' [] (.extend (effScope h) (.region h) .empty) newExpr τ_val :=
      hd.wrapTail h (.extend (effScope h) (.region h) .empty) ε_th S' (.app vThunk .unit) τ_val
        rfl hext .here hWfTgt hMapEmpty hsFor hsubTh hAppTy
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


end Rowa.Soundness
