import SeaTrim.Window
import SeaTrim.Measured

/-! An exceptional set can be accounted for with no projection on it. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)

theorem cut_zero {n : ℕ} [NeZero n] (U : Config n) (k : ℕ) : Cuts U 0 k := by
  refine ⟨star_zero _,zero_mul _,fun _ => Commute.zero_left _,?_⟩
  simp

include ht hu cap in
theorem uncut :
    ∃ H R, Split I F H R 4 U ∧ action r I R U t ≤ D/t := by
  have h := split_by I F (cut_zero U 4)
  refine ⟨_,_,h,?_⟩
  have e : rightPart F (1-0) = F := by funext i; simp [rightPart]
  rw [e]
  have h1 (c : ℝ) (_hc : c ∈ spectrumRows U) :
      weightAt I F U t c ≤ (1/t) * area I F U c :=
    mul_le_mul_of_nonneg_right (SeaLocal.weight_bound ht hu c) (area_nn _ _ _ _)
  refine le_trans (Finset.sum_le_sum (s:=spectrumRows U) h1) ?_
  rw [← Finset.mul_sum,area_total,one_div,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right cap ht.le

theorem discounted (v : 0 ≤ D) (p : 0 < t) (u : t ≤ b) :
    bill D t b (t/b*D) ≤ 2*(D/b) := by
  have q := p.trans_le u
  have z : premium t b ≤ 1/t := by
    apply max_le (by positivity)
    exact sub_le_self _ (by positivity)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right z (show 0 ≤ t/b*D by positivity))).trans
  apply le_of_eq
  field_simp
  ring

include ht hu cap in
theorem covered (v : t ≤ b) {Q : Op r.geometry.n} (q : Cuts U Q 4)
    (e : leak I (rightPart F (1-Q)) U b ≤ t/b*D) :
    ∃ H R, Split I F H R 4 U ∧ action r I R U t ≤ 2*(D/b) := by
  have g := split_by I F q
  exact ⟨_,_,g,(residual_bound r U I F ht hu (ht.trans_le v) cap _ _ g e).trans
    (discounted ((massSq_nn r I F).trans cap) ht v)⟩

#print axioms XuGap.SeaTrim.cut_zero
#print axioms XuGap.SeaTrim.uncut
#print axioms XuGap.SeaTrim.discounted
#print axioms XuGap.SeaTrim.covered

end XuGap.SeaTrim
