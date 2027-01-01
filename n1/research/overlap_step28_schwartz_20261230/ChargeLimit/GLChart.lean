import ChargeLimit.GLResidue

/-! The compact chart includes the massive cap and reaches the boundary of the full Brillouin cube. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord mixed region)
variable {p : Base} {C : ℝ}

def chart := {p : Base | p.1 ∈ Icc 0 (2*Real.pi) ∧ p.2.1 ∈ Icc 0 1 ∧
  ‖p.2.2‖ ≤ 1 ∧ (p.2.1 = 1 ∨ ‖p.2.2‖ = 1) ∧
  ∀ a, |p.1 * p.2.2 a| ≤ Real.pi}

lemma chart_closed : IsClosed chart := by
  have hc : IsClosed {p : Base | ∀ a, |p.1 * p.2.2 a| ≤ Real.pi} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) continuous_const
  simp only [chart,Set.setOf_and,Set.setOf_or]
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (((isClosed_eq (by fun_prop) continuous_const).union
          (isClosed_eq (by fun_prop) continuous_const)).inter hc)))

lemma chart_compact : IsCompact chart := by
  apply (isCompact_Icc (a:=(0:ℝ)) (b:=2*Real.pi) |>.prod
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_closedBall (0:Space) 1))).of_isClosed_subset
     chart_closed
  exact fun p hp => ⟨hp.1,hp.2.1,by simpa using hp.2.2.1⟩

lemma chart_safe (hp : p ∈ chart) : Safe p.1 p.2.1 p.2.2 := by
  rcases hp.2.2.2.1 with hh|hu
  · exact Or.inl (by rw [hh]; norm_num)
  right
  exact ⟨norm_ne_zero_iff.mp (by rw [hu]; norm_num),fun a =>
    (hp.2.2.2.2 a).trans_lt (by linarith [Real.pi_pos])⟩

lemma chart_radial (hp : (r,h,u) ∈ chart) (ht : t ∈ Icc 0 r) : (t,h,u) ∈ chart := by
  refine ⟨⟨ht.1,ht.2.trans hp.1.2⟩,hp.2.1,hp.2.2.1,hp.2.2.2.1,fun a => ?_⟩
  apply le_trans _ (hp.2.2.2.2 a)
  change |t*u a| ≤ |r*u a|
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (show 0 ≤ r from hp.1.1)]
  exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)

lemma chart_axis (hu : ‖u‖ = 1) (hh : h ∈ Icc 0 1) : (0,h,u) ∈ chart :=
  ⟨⟨le_rfl,by positivity⟩,hh,hu.le,Or.inr hu,fun _ => by simpa using Real.pi_pos.le⟩

end ChargeLimit.VectorLoop
