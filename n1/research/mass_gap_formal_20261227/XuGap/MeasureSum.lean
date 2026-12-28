import XuGap.MeasureShell
import XuGap.CenterSum

/-!
# Uniform summation over transfer and direction, Xu D.2

The spinors and test functions are chosen on a single annulus.
They are independent of the measured operator, its local region,
the energy and the dyadic index.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ → H →L[ℂ] H} {K : ℝ}
  (w : WardCore S g) (p : EnergyCut (S.P 0) P) (R : ℝ) (hk : 0 ≤ K)
include w hk

theorem measurement_rings :
    ∃ C : ℝ, ∀ {E r τ : ℝ} (he : 0 < E) (hr : 0 < r), r*E ≤ 1 → 0 < τ →
      ∀ (A : Momentum → H →L[ℂ] H), RegularBand A → TransferBand (r*E) A →
        MeasurementOrbit g p he hr R K A →
        ‖shellRead centerRing.test τ A‖ ≤ C * (r*E) * √(τ/(r*E)) := by
  obtain ⟨n,f,q,hf,heq⟩ := angular_cover 1 1 centerRing centerRing_zero
  let z (i : Fin n) := (q i).z 0
  have hi (i : Fin n) (k : Momentum) (h : k ∈ tsupport (f i).f) :
      ⟪k,(2:ℝ) • nullChart (z i)⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right]
    exact mul_ne_zero two_ne_zero (Set.mem_iInter.mp (hf i h).2 0)
  choose d hd hs using fun i => patch_divide (f i) _ (hi i)
  let c (i) := 2 * spinCost (z i) * oddPatchCost (d i) (measurementCost (z i) K R) 8
  refine ⟨∑ i, c i,?_⟩
  intro E r τ he hr hu ht A h b a
  rw [shellRead_pieces h τ centerRing f heq,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact a.patch w h b hk hu (z i) ht (by norm_num : (0:ℝ) < 8) (hd i)
    (fun k h' => radius_of_subtest (g := f i) (χ := centerRing)
      (fun _ t => (hf i t).1) (fun _ => centerRing_bound) _ (hs i k h'))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {B : EnergyPieces V H}

theorem measurement_smoothed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ} (he : 0 < E) (hr : 0 < r), r*E ≤ 1 →
      ∀ (A : Momentum → H →L[ℂ] H) (T : VacuumTranslations H) (F : PointForm B),
        CenteredBand T F A → TransferBand (r*E) A →
        MeasurementOrbit g p he hr R K A → ‖A 0‖ ≤ C * (r*E) := by
  obtain ⟨C,hC⟩ := measurement_rings w p R hk
  let c := C / (1 - (1/4:ℝ)^((1:ℝ)/2))
  refine ⟨|c|,abs_nonneg _,?_⟩
  intro E r he hr hu A T F a b o
  have he' := mul_pos hr he
  have h := a.sum b he' (q := (1:ℝ)/2) (by norm_num)
    (C := C * (r*E)) (fun τ ht _ => by
      rw [← Real.sqrt_eq_rpow]
      exact hC he hr hu ht A a.regular b o)
  refine h.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self c) he'.le))
  unfold c
  rw [div_mul_eq_mul_div]

#print axioms XuGap.measurement_rings
#print axioms XuGap.measurement_smoothed

end XuGap
