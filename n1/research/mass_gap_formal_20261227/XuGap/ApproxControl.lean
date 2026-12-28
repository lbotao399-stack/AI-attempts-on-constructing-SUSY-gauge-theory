import XuGap.ApproxAlgebra

/-!
# Uniformizing the growth of approximants

For a bound on the limit with constant C, one extra energy power
allows the approximants eventually to have constant C+1. The starting
index can depend on the physical scale and on the original constant.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}
variable (d : FieldApprox X e r p D) {k : ℕ} {K : ℝ}

omit [CompleteSpace H] in
theorem SliceGrowth.enlarge (h : SliceGrowth D m C) (hm : m ≤ k) (hc : C ≤ K) :
    SliceGrowth D k K := by
  refine ⟨h.nonneg.trans hc,fun j => (h.poly j).trans ?_⟩
  exact mul_le_mul hc (pow_le_pow_right₀ (by simp) hm) (by positivity) (h.nonneg.trans hc)

theorem FieldApprox.control (h : SliceGrowth D m C)
    (hm : m ≤ k) (hk : d.k+1 ≤ k) (hc : C+1 ≤ K) :
    ∀ᶠ n in atTop, SliceGrowth ((d.A n).corner e) k K := by
  obtain ⟨J,hJ⟩ := exists_nat_gt d.K
  have he (i : Fin J) : ∀ᶠ n in atTop,
      ‖(d.A n).corner e (1+↑i.val)‖ ≤ K*(1+↑i.val)^k := by
    have hj : 1 ≤ 1+(i.val:ℝ) := by simp
    have ht := (h.enlarge hm le_rfl).poly i.val
    have hl : ‖D (1+(i.val:ℝ))‖ < K*(1+↑i.val)^k :=
      ht.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))
    exact ((d.limit i.val).norm.eventually (gt_mem_nhds hl)).mono fun _ a => a.le
  have hK : 1 ≤ K := by linarith [h.nonneg]
  filter_upwards [eventually_all.mpr he] with n hn
  refine ⟨zero_le_one.trans hK,fun j => ?_⟩
  rcases lt_or_ge j J with hj|hj
  · exact hn ⟨j,hj⟩
  have ht : d.K ≤ 1+(j:ℝ) := by
    have hf : (J:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  refine ((d.growth n).poly j).trans ?_
  calc
    _ ≤ (1+(j:ℝ)) * (1+j)^d.k := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (1+(j:ℝ))^(d.k+1) := (pow_succ' _ _).symm
    _ ≤ (1+(j:ℝ))^k := pow_le_pow_right₀ (by simp) hk
    _ ≤ K*(1+(j:ℝ))^k := le_mul_of_one_le_left (by positivity) hK

#print axioms XuGap.SliceGrowth.enlarge
#print axioms XuGap.FieldApprox.control

end XuGap
