import SlopeSelection.Lattice

/-! Return to the original vacuum on the selected subtrajectory.
The last exponential rearrangement follows Energy.choice_of_leaves. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy


open LatticeDag.BoundsSplit

theorem endpoints {fam : CouplingFamily} (S : Energy.Disk fam) (δ : ℝ)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    {H r e : ℕ → ℝ → ℝ} (hh : ∀ i, Energy.LimitsAt S δ i c (H i δ) (r i δ) (e i δ))
    (he : Tendsto (fun n => e (p n) δ) atTop (𝓝 0)) {B : ℝ} (hB : ∀ n, H (p n) δ ≤ B) :
    Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
    VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) := by
  refine ⟨⟨.of_forall fun i => ⟨_, (hh (p i)).pos, (hh (p i)).ratio⟩,
    fun i => e (p i) δ, .of_forall fun i => (hh (p i)).energy, he⟩, B+1, .of_forall fun i => ?_⟩
  have side := Energy.side_pos (fam := fam) δ (p i)
  have lt : Real.exp (-((fam.tr δ).side (p i) ^ 4 * (B + 1))) < Real.exp (-((fam.tr δ).side (p i) ^ 4 * H (p i) δ)) := by
    apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (fam.tr δ).side (p i) ^ 4 := by positivity
    nlinarith [hB i]
  have hv := (hh (p i)).vacuum
  rw [Disk.L, fam.side_common fam.lo δ] at hv
  filter_upwards [hv.eventually (lt_mem_nhds lt)] with N hN
  change Real.exp (S.w δ (p i) (c N) - (B + 1) * (fam.tr δ).side (p i) ^ 4) ≤ ‖vac (massless (fam.tr δ)) (p i) (c N)‖
  have e1 : Real.exp (S.w δ (p i) (c N) - (B + 1) * (fam.tr δ).side (p i) ^ 4) =
      Real.exp (S.w δ (p i) (c N)) * Real.exp (-((fam.tr δ).side (p i) ^ 4 * (B + 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  calc _ ≤ Real.exp (S.w δ (p i) (c N)) *
        (Real.exp (-S.w δ (p i) (c N)) * ‖vac (massless (fam.tr δ)) (p i) (c N)‖) :=
        mul_le_mul_of_nonneg_left hN.le (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end SlopeSelection

#print axioms SlopeSelection.endpoints
