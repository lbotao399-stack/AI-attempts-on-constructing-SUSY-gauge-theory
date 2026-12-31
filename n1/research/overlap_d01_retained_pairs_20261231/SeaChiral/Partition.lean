import SeaChiral.Slack
import SeaChiral.Span

/-! The number of nodes and the smallest positive mass are absent from the variation estimate. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

theorem length_nonneg (v : ℝ → ℂ) (N : ℕ) (q : ℕ → ℝ) : 0 ≤ length v N q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

include ax ay h px py

theorem open_path (f k : Row n) (hc : c ∈ spectrumRows U)
    (pf : ∀ u ∈ Set.Icc x y, 0 ≤ (vacuum U u).re)
    (N : ℕ) (q : ℕ → ℝ) (ord : Monotone q) (a : x ≤ q 0) (b : q N ≤ y) :
    length (fun m => sliced U m f (partnerRow k) c) N q ^ 2 ≤
    4 * ((((vacuum U y).re - (vacuum U x).re) * component U (dual k) c ^ 2) *
      ((vacuum U y).re * speed U y (dual f) c ^ 2)) := by
  let H := component U (dual f) c * component U (dual k) c
  have I (z : ℝ) (l : x ≤ z) (u : z ≤ y) : Active β U z :=
    ⟨ax.1,ax.2.1.trans_le l,u.trans ay.2.2⟩
  have l := telescope x H (fun m => sliced U m f (partnerRow k) c)
    (fun m => pathCost U y m c) (fun i j li d uj =>
      path_step (I i li (d.trans uj)) (I j (li.trans d) uj) d
        (pf i ⟨li,d.trans uj⟩) (pf j ⟨li.trans d,uj⟩) ay uj py f k hc) N q ord a b
  have z : 0 ≤ H := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply le_trans (pow_le_pow_left₀ (length_nonneg _ _ _)
    (l.trans (mul_le_mul_of_nonneg_right (path_span ax ay h px py hc) z)) 2)
  rw [mul_pow,speed_eq ay]
  have j := split_square px (pf_mono U ax.1 ax.2.1.le h px py)
    (intensity_nonneg ay hc) (slack ax ay h px py hc)
  apply (mul_le_mul_of_nonneg_right j (sq_nonneg H)).trans
  unfold H
  exact le_of_eq (by ring)

#print axioms XuGap.SeaChiral.length_nonneg
#print axioms XuGap.SeaChiral.open_path

end XuGap.SeaChiral
