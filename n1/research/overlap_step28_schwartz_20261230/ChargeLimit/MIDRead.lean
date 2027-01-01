import ChargeLimit.MIDPaired
import ChargeLimit.MIDFlip
import ChargeLimit.MIDUnits

/-! Single-color finite-amplitude comparison of two genuine Haar densities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}

def readout (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  signedAt β c A t - wilsonAt β c A t

lemma read_zero (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :
    readout β c A 0 = pulse β c A := zero β c A

lemma read_ne (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (ht : t ≠ 0) :
    readout β c A t = raw β c A t := by
  simp only [readout,signedAt,wilsonAt,if_neg ht,Fluctuation.signedRateShift,
    Fluctuation.rateShift,raw]
  ring

theorem error (hc : IsCutoff c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {β : ℝ}, 0 < β → ∀ {N : ℕ+} (i : Fin 4)
      (f : Screening.Sites N) (t : ℝ), |t| * ComplexLink.length (probe i f) < δ →
      let X := probe i f
      0 < TreeHaar.density β c (Tree.lift X t) ∧
      0 < Thermal.Signed.density β c (Tree.lift X t) ∧
      |readout β c X t - pulse β c X| ≤ K * t^2 * (Forest.mass X)^2 := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨r,hr,hh⟩ := Saddle.Matching.chord T.radius_pos
  obtain ⟨S⟩ := Massless.uniform
  have hs := S.pos
  refine ⟨min r S.radius,(2/S.radius)^4,lt_min hr hs,by positivity,?_⟩
  intro β hb N i f t ht
  obtain ⟨hx,hy⟩ := lt_min_iff.mp ht
  rw [mul_comm] at hy
  have hp := (S.domain.physical (opposite N) (hy.trans_le S.le)).1
  have hg := Fluctuation.positive T (hh _ _ hx) β
  refine ⟨hg,mul_pos hg hp,?_⟩
  by_cases h0 : t = 0
  · simp only [h0,read_zero,sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_mul,le_refl]
  simp only [readout,signedAt,wilsonAt,if_neg h0,Fluctuation.signed_rate T (hh _ _ hx) hp hb,
    sub_right_comm,sub_self,zero_sub,exact hc hb,neg_sub_neg]
  rw [abs_sub_comm]
  exact secant S (opposite N) h0 hy

end ChargeLimit.HardStep
