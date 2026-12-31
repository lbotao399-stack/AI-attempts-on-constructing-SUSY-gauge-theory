import FirstPeriod.First
import SlopeSelection.Vacuum

/-! Specialize SlopeSelection.endpoints to a list of periods chosen before the limits are supplied. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

open LatticeDag.BoundsSplit

theorem restore {fam : CouplingFamily} (S : Energy.Disk fam) (δ : ℝ)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    {H r e : ℕ → ℝ → ℝ} (hh : ∀ i, Energy.LimitsAt S δ (p i) c (H i δ) (r i δ) (e i δ))
    (he : Tendsto (fun n => e n δ) atTop (𝓝 0)) {B : ℝ} (hB : ∀ n, H n δ ≤ B) :
    Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
    VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) := by
  refine ⟨⟨.of_forall fun i => ⟨_, (hh i).pos, (hh i).ratio⟩,
    fun i => e i δ, .of_forall fun i => (hh i).energy, he⟩, B+1, .of_forall fun i => ?_⟩
  have side := Energy.side_pos (fam := fam) δ (p i)
  have lt : Real.exp (-((fam.tr δ).side (p i) ^ 4 * (B + 1))) < Real.exp (-((fam.tr δ).side (p i) ^ 4 * H i δ)) := by
    apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (fam.tr δ).side (p i) ^ 4 := by positivity
    nlinarith [hB i]
  have hv := (hh i).vacuum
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

end FirstPeriod

#print axioms FirstPeriod.restore
