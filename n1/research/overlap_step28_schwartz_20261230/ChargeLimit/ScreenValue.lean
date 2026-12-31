import ChargeLimit.ScreenReading
import ChargeLimit.ScreenStrength

/-! A single nonnegative number from four patches. Positivity implies a common Ward triple, even without assuming convergence of the fitted coefficients. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested)
open Intrinsic (estimator finite finite_limit accessible accessible_eq accessible_momentum)
variable {A : ∀ k, Patch k}

def value (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) :=
  strength nested (fit B A L) (reading B A L)

theorem value_local {C : ∀ k, Patch k} (h : ∀ k, allows k → A k = C k) :
    value B A L = value B C L := by
  have hf : fit B A L = fit B C L := by
    rw [fit,fit,h 2 (.inl rfl),h 3 (.inr (.inl rfl))]
  have hr : reading B A L = reading B C L := by
    unfold reading
    rw [hf,panel_local h]
  rw [value,value,hf,hr]

theorem recovers (hb : BoundedLimit L) (h : 0 < value B A L) :
    ∃ p : Triple, 0 < p.2.2 ∧ WardLimit B L p.1 p.2.1 (p.2.2:ℂ) := by
  obtain ⟨t,ht,hf⟩ := strength_pos.mp h
  obtain ⟨p,hp,g,_,hg,hl,he⟩ := hf.extract ht
  have hw := margin_pos.mp (ht.trans_le hp)
  exact ⟨p,hw,(cost_iff hb hw).mp (tendsto_nhds_unique (limit_of_fit hb hg hl) he)⟩

theorem evaluate (B : TestFamily) (A : ∀ k, Patch k) (h : ChargedLaw L z y w Interacting) :
    value B A L = margin (Intrinsic.positive z y w) :=
  strength_eq (limits B A h).1 (limits B A h).2 (norm_pos_iff.mpr (Born.law_nonzero h))

theorem passes (B : TestFamily) (A : ∀ k, Patch k) (h : ChargedLaw L z y w Interacting) :
    0 < value B A L := by
  rw [evaluate B A h,margin_pos]
  exact norm_pos_iff.mpr (Born.law_nonzero h)

end ChargeLimit.Screen
