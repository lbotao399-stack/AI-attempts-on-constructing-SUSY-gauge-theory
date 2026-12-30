import Recon.Proof.TorusTwist
import LatticeMove.HaarFlip

/-!
# The gauge weight and the Haar measure (nodes 4 and 5)

The plaquettes of the cover over one plaquette of the period are conjugate, and the weight is a class function. The map `cmove d` permutes the links
and conjugates each of them by a constant, so it keeps the product Haar measure.
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi LatticeMove MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

variable {n : ℕ} [NeZero n]

theorem shift_zero {m : ℕ} [NeZero m] (y : Site m) : shiftSite 0 y = y := by
  have h0 : cls m 0 = 0 := Fin.ext (by simp [cls])
  exact site_ext fun ν => by rw [coord_shift, Pi.zero_apply, h0, add_zero]

/-- The weight of a plaquette of the cover depends only on the plaquette of the period below it. -/
theorem weight_fold (β : ℝ) (U : Config n) (y : Site (2 * n)) (μ ν : Fin 4) :
    plaquetteWeight β (plaquette (Magnetic.lift U) y μ ν) =
      plaquetteWeight β (plaquette (Magnetic.lift U) (Magnetic.embed (Magnetic.fold y)) μ ν) := by
  have h0 (ρ : Fin 4) := lift_shift 0 U y ρ
  simp only [shift_zero] at h0
  have h1 (ρ σ : Fin 4) := lift_shift (Pi.single ρ 1) U y σ
  simp only [← advance_eq] at h1
  rw [plaquette_eq, plaquette_eq, ← weight_conj β (Magnetic.twist y) (plaq _ (Magnetic.embed _) μ ν)]
  congr 2
  simp only [plaq]
  rw [h0 μ, h0 ν, h1 μ ν, h1 ν μ]
  group

theorem plaquette_cmove (d : Fin 4 → ℤ) (U : Config n) (y : Site (2 * n)) (μ ν : Fin 4) :
    plaquette (Magnetic.lift (cmove d U)) y μ ν = plaquette (Magnetic.lift U) (shiftSite d y) μ ν := by
  have h (x : Site (2 * n)) (ρ : Fin 4) : shiftSite d (advance x ρ) = advance (shiftSite d x) ρ := (LatticeMove.translate d).step x ρ
  simp only [plaquette, liftMove n d U, h]

/-- **Node 4.** -/
theorem densityMove : DensityMove := fun n _ d β U => by
  unfold Magnetic.gaugeDensity
  simp only [plaquette_cmove]
  rw [← Equiv.prod_comp (shiftSite d) fun x : Site n => ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then plaquetteWeight β (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) else 1]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  rw [weight_fold, fold_shift, Periodic.fold_embed]

omit [NeZero n] in
/-- Constant conjugations of the links keep the product Haar measure. -/
theorem integral_conj (g : Link n → SU2) (F : Config n → ℂ) :
    ∫ U, F (fun l => g l * U l * (g l)⁻¹) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  let e : Link n → SU2 ≃ᵐ SU2 := fun l => (MeasurableEquiv.mulLeft (g l)).trans (MeasurableEquiv.mulRight (g l)⁻¹)
  have h : MeasurePreserving (MeasurableEquiv.piCongrRight e) (linkMeasure n) (linkMeasure n) :=
    measurePreserving_pi _ _ fun l => (measurePreserving_mul_right gaugeHaar (g l)⁻¹).comp (measurePreserving_mul_left gaugeHaar (g l))
  rw [← h.integral_comp' (g := F)]
  rfl

/-- **Node 5.** -/
theorem haarMove : HaarMove := fun n _ d F => by
  let g : Link n → SU2 := fun l => Magnetic.twist (shiftSite d (Magnetic.embed l.1))
  rw [← integral_conj g F, ← Move.integral_links (LatticeMove.translate d).links fun U => F fun l => g l * U l * (g l)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg F (funext fun l => ?_))
  simp only [cmove, Magnetic.lift, fold_shift, Periodic.fold_embed]
  rfl

example : DensityMove := densityMove
example : HaarMove := haarMove

end Recon.Torus
#print axioms Recon.Torus.densityMove
#print axioms Recon.Torus.haarMove
