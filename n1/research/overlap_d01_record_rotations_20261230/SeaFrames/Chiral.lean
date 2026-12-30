import SeaFrames.Balance

/-! Chirality makes the partner and spin readings coincide in magnitude at every height. The original diagonal budget equals full variation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

include hs in
theorem same_sign {σ : ℝ} (hc : Chiral s f σ) (U : Field s) (c : ℝ) :
    chargeAt s f (pairedFamily s f) U c =
      (σ:ℂ) * chargeAt s f (spinFamily s f) U c := by
  rw [charge_formula hs, charge_formula hs]
  by_cases he : sea s U = 0
  · simp [he]
  have h := sea_active s hs he
  rw [pairedFamily, spinFamily, mul_left_comm (σ:ℂ),
    block_line (energy_center h), block_line (energy_center h), mate_conjugate, right_spin,
    (hc U h).2, map_smul, inner_smul_right, ← mul_assoc (σ:ℂ)]
  rw [show (σ:ℂ) * (σ:ℂ) = 1 by exact_mod_cast
    (by simpa [pow_two] using (hc U h).1 : σ*σ = 1), one_mul]

include hs in
theorem partner_tv {σ : ℝ} (hc : Chiral s f σ) :
    readTV s f (pairedFamily s f) = budget s f := by
  have hn := sign_unit hs hc
  rw [norm_neg] at hn
  rw [← spin_tv hs hc]
  unfold readTV
  apply congrArg (· / s.Z.re)
  apply integral_congr_ae
  filter_upwards with U
  rw [← charge_density hs, ← charge_density hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [same_sign hs hc, norm_mul, hn, one_mul]

include hs in
theorem partner_best {σ : ℝ} (hf : Controlled s f A) (hc : Chiral s f σ)
    {m : MeasurableSpace (Field s × ℝ)} (hm : m ≤ full s) :
    best s f (pairedFamily s f) m = budget s f :=
  le_antisymm ((best_le hs hf (paired_control hf) hm).trans_eq (partner_tv hs hc))
    (price_floor hs hf hm)

#print axioms XuGap.SeaFrames.same_sign
#print axioms XuGap.SeaFrames.partner_tv
#print axioms XuGap.SeaFrames.partner_best

end XuGap.SeaFrames
