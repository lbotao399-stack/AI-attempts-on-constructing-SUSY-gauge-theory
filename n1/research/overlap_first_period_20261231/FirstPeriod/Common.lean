import FirstPeriod.First
import Recon.Proof.Montel
import Recon.Proof.FamilyTools

/-! Transfer a moving P witness to both normalized partitions at a single coupling per lattice. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem simultaneous (size : PartitionSize S) (tw : TwistBound S)
    {i : ℕ} {b : ℝ} (pos : 0 < b) (low : ∀ᶠ N in atTop, ∃ y ∈ fam.I, b ≤ ‖S.FP i N y‖) :
    ∀ᶠ N in atTop, ∃ y ∈ fam.I, b / 2 ≤ ‖S.FP i N y‖ ∧ b / 2 ≤ ‖S.F i N y‖ := by
  by_contra miss
  have often := (not_eventually.mp miss).and_eventually low
  obtain ⟨c, hc, h⟩ := extraction_of_frequently_atTop often
  choose x hx high using fun n => (h n).2
  obtain ⟨M,bound⟩ := size
  obtain ⟨d, hd, G, hG⟩ := Recon.Family.montel S.R (fun _ n => S.FP i (c n))
    (fun _ => Real.exp (M*S.L i^4)) S.pos (fun _ n =>
      ⟨(bound i (c n)).2.1, fun z hz => ((bound i (c n)).2.2 z hz).2⟩)
  obtain ⟨y, hy, ty⟩ := Recon.FamLim.limit (fun n => x (d n)) (fun n => hx (d n))
  have mem : (y : ℂ) ∈ Metric.ball (0 : ℂ) S.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (S.lo.trans hy.1)]
    linarith [hy.2, S.pos, S.hi]
  have gy : b ≤ ‖G 0 y‖ :=
    ge_of_tendsto' (Recon.FamLim.moving (hG 0).2 (hG 0).1 mem ty).norm fun n => high (d n)
  have ht := ((hG 0).2.tendsto_at mem).norm
  have ht' := ht.eventually (lt_mem_nhds (show 3*b/4 < ‖G 0 y‖ by linarith))
  obtain ⟨n, hn, htwy⟩ := (ht'.and ((hc.comp hd).tendsto_atTop.eventually
    (tw i y hy (b/4) (by linarith)))).exists
  apply (h (d n)).1
  change 3*b/4 < ‖S.FP i (c (d n)) y‖ at hn
  change Real.exp (-S.w y i (c (d n))) * ZP fam y i (c (d n)) ≤ _ at htwy
  rw [← norm_FP (S := S) hy, ← norm_F (S := S) hy] at htwy
  simp only [Function.comp_apply] at htwy
  exact ⟨y, hy, by linarith, by linarith⟩

end FirstPeriod

#print axioms FirstPeriod.simultaneous
