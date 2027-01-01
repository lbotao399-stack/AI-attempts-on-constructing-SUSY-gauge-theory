import ChargeLimit.Bulk.Hopping

/-! Uniform perturbation of the Wilson kernel in the maximum norm of the link angles. No total angular length restriction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

lemma wilson_bound (cut : Lattice N) (h : ‖A‖ * ‖z‖ < P.radius) :
    ‖ComplexLink.wilson cut A z - Relative.core cut‖ ≤ 1152 * (P.K * (‖A‖ * ‖z‖)) := by
  rw [ComplexLink.wilson,add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary (Tail.chir_unit N),one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hh (k : Fin 4) := spin_norm k (hopping cut k h).1 (hopping cut k h).2
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem kernel :
    ∃ r : ℝ, 0 < r ∧ ∀ {N : ℕ+} (cut : Lattice N) {A : Tree.Links N} {z : ℂ},
      ‖A‖ * ‖z‖ < r →
      ‖ComplexLink.wilson cut A z - Relative.core cut‖ ≤ 1/1024 := by
  obtain ⟨P⟩ := ComplexLink.exists_patch
  have hp := P.pos
  refine ⟨min P.radius ((1/1024)/(1152 * P.K)),lt_min P.positive (by positivity),?_⟩
  intro N cut A z h
  obtain ⟨hh,hs⟩ := lt_min_iff.mp h
  have hu := (lt_div_iff₀' (by positivity : 0 < 1152 * P.K)).mp hs
  rw [mul_assoc] at hu
  exact (wilson_bound cut hh).trans hu.le

end ChargeLimit.Bulk
