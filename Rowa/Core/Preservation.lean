import Rowa.Core.Transport

/-! Subject reduction for full β, including reductions inside dependent types.
Conversion always targets the original, well-formed type. -/

namespace Rowa.Core

variable {n : Nat} {Γ : Context n} {t t' a : Term n}

theorem HasType.subject_reduction (h : HasType Γ t a) (step : Beta t t') :
    HasType Γ t' a := by
  induction step <;> obtain ⟨_, ha⟩ := h.regular
  case beta =>
    obtain ⟨_, _, hf, hx, e⟩ := h.generation
    obtain ⟨_, _, hd, ht, eq⟩ := hf.generation
    obtain ⟨dom, cod⟩ := eq.pi_inj
    exact .conv (ht.instantiate (.conv hx dom.symm hd)) ((cod.instantiate .refl).trans e) ha
  case fn _ ih _ =>
    obtain ⟨_, _, hf, hx, e⟩ := h.generation
    exact .conv (.app (ih hf) hx) e ha
  case arg step ih _ =>
    obtain ⟨_, _, hf, hx, e⟩ := h.generation
    exact .conv (.app hf (ih hx)) ((Conv.instantiate .refl (.step step)).symm.trans e) ha
  case piDom step ih _ =>
    obtain ⟨_, _, hd, hb, e⟩ := h.generation
    exact .conv (.pi (ih hd) (hb.changeDomain hd (ih hd) (.step step))) e ha
  case piCod _ ih _ =>
    obtain ⟨_, _, hd, hb, e⟩ := h.generation
    exact .conv (.pi hd (ih hb)) e ha
  case lamDom step ih _ =>
    obtain ⟨_, _, hd, ht, e⟩ := h.generation
    exact .conv (.lam (ih hd) (ht.changeDomain hd (ih hd) (.step step)))
      ((Conv.pi (.step step) .refl).symm.trans e) ha
  case lamBody _ ih _ =>
    obtain ⟨_, _, hd, ht, e⟩ := h.generation
    exact .conv (.lam hd (ih ht)) e ha

theorem HasType.preservation (h : HasType Γ t a) (step : Step t t') :
    HasType Γ t' a :=
  h.subject_reduction step.full

theorem HasType.preservation_star (h : HasType Γ t a) (steps : Star Beta t t') :
    HasType Γ t' a := by
  induction steps with
  | refl => exact h
  | tail _ e ih => exact ih.subject_reduction e

end Rowa.Core
