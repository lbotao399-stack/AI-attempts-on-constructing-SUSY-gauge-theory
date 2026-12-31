import SeaChiral.Null
import SeaChiral.Rise

/-! Bounded variation is tested on any finite monotone chain. The potential treats the complete kernel at once. -/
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
variable {t : ℝ} (atop : Active β U t) (ht : y ≤ t) (pt : 0 ≤ (vacuum U t).re)
variable (f k : Row n)

def length (v : ℝ → ℂ) (N : ℕ) (z : ℕ → ℝ) :=
  ∑ i ∈ Finset.range N, ‖v (z (i+1)) - v (z i)‖

def pathCost (U : Config n) (t x c : ℝ) :=
  if c = 0 then (vacuum U x).re / x else rise U t x c

include ax ay h px py atop ht pt in
theorem path_step (hc : c ∈ spectrumRows U) :
    ‖sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c‖ ≤
      (pathCost U t y c - pathCost U t x c) *
        (component U (dual f) c * component U (dual k) c) := by
  rcases (height_nonneg hc).eq_or_lt with d|d
  · subst c
    simpa only [pathCost,if_pos rfl] using null_increment ax ay h px py f k hc
  simp only [pathCost,if_neg d.ne']
  exact step_rise ax ay h px py atop ht pt f k hc d

theorem telescope {t : ℝ} (x z : ℝ) (v : ℝ → ℂ) (P : ℝ → ℝ)
    (hv : ∀ i j, x ≤ i → i ≤ j → j ≤ t → ‖v j-v i‖ ≤ (P j-P i) * z)
    (N : ℕ) (q : ℕ → ℝ) (ord : Monotone q) (a : x ≤ q 0) (b : q N ≤ t) :
    length v N q ≤ (P t-P x) * z := by
  have m := ord (Nat.zero_le N)
  have l := (norm_nonneg _).trans (hv _ _ le_rfl a (m.trans b))
  have u := (norm_nonneg _).trans (hv _ _ (a.trans m) b le_rfl)
  unfold length
  apply le_trans (Finset.sum_le_sum (s:=Finset.range N) (fun i hi =>
    hv _ _ (a.trans (ord (Nat.zero_le i))) (ord (Nat.le_succ i))
      ((ord (Finset.mem_range.mp hi)).trans b)))
  rw [← Finset.sum_mul,Finset.sum_range_sub (fun i => P (q i))]
  linarith only [l,u]

#print axioms XuGap.SeaChiral.length
#print axioms XuGap.SeaChiral.pathCost
#print axioms XuGap.SeaChiral.path_step
#print axioms XuGap.SeaChiral.telescope

end XuGap.SeaChiral
