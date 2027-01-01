import ChargeLimit.JointMass

/-! A single chart on the coarse lattice, with exact readback and a period-independent chord cost. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

lemma parametrize : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), ‖A‖ ≤ a →
    data (Tree.lift A 1) = A ∧ linkSq chord (Tree.lift A 1) ≤ C * Forest.mass A := by
  obtain ⟨a,ha,he⟩ := small_param
  obtain ⟨K,hk,h⟩ := bounded a
  refine ⟨a,K^2,ha,by positivity,?_⟩
  intro N A hA
  have hv (e : Edge N) := (vector_bound A e).trans hA
  constructor
  · funext i d x
    exact congrFun (he _ (hv (x,d))) i
  have hs : Forest.mass A = ∑ d : Fin 4, ∑ x : Lattice N, ∑ i, (vector A (x,d) i)^2 := by
    simp only [vector,Forest.mass,Whitney.edgeMass,Whitney.mass]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  rw [hs,linkSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have ht := h _ 0 (hv (x,d)) (by simpa using ha.le)
  rw [link_zero,sub_zero] at ht
  have hu := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (vector_sq _) (sq_nonneg _))

theorem total_small {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < δ →
      ‖A‖ < r ∧ data (Tree.lift A 1) = A ∧ linkSq chord (Tree.lift A 1) < ε := by
  obtain ⟨a,C,ha,hC,h⟩ := parametrize
  refine ⟨min ((min r a)^2) (ε/C),lt_min (pow_pos (lt_min hr ha) _) (div_pos hε hC),?_⟩
  intro N A hA
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hA
  have hu := lt_of_pow_lt_pow_left₀ 2 (lt_min hr ha).le ((total_norm A).trans_lt h1)
  obtain ⟨ht,hs⟩ := h A (lt_min_iff.mp hu).2.le
  exact ⟨(lt_min_iff.mp hu).1,ht,hs.trans_lt ((lt_div_iff₀' hC).mp h2)⟩

end Coordinates

end ChargeLimit.Chart
