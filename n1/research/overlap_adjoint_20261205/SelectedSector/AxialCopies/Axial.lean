import AxialCopies.Slide
import PatchGap.Range
import PatchGap.Gauge

/-! Construct the axial gauge as the ordered path product from the chosen lower corner. The one-edge endpoint condition is imposed in the same lift as the additive reconstruction. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open ActualNativeAxialWitnessGenerator851
variable {δ : ℝ} (U : Config n)

open PhysicalWindows

def axial (U : Config n) (b x : Site n) :=
  transport U b (fourAxis (offsets b x 0) (offsets b x 1) (offsets b x 2) (offsets b x 3))

theorem next (b x : Site n) (j : Fin 4) (hn : 1 < n) (h : offsets b x j + 1 < n) :
    axial U b (advance x j) =
      transport U b (axisPre (offsets b x) j ++ j :: axisTail (offsets b x) j) := by
  unfold axial
  simp_rw [offsets_advance b x j hn h]
  rw [axialInsert]

theorem gauge_chord (b : Site n) (e : Link n) :
    chord (PatchGap.gauge (axial U b) U e) =
      distance (axial U b (advance e.1 e.2)) (axial U b e.1 * U e) := by
  rw [PatchGap.gauge,relative,reverse]

theorem weak_axial {b : Site n} {R : Finset (Link n)} {B : ℕ} (hn : 1 < n)
    (hl : lifted b R B) (hd : 0 ≤ δ)
    (test : ∀ f ∈ axialPatchCurls b R, chord (face U f.1 f.2.1 f.2.2) ≤ δ)
    {e : Link n} (he : e ∈ R) :
    chord (PatchGap.gauge (axial U b) U e) ≤ 4*(B:ℝ)*δ := by
  have r := hl e he
  have t := prefix_slide U b e.2 (axisPre (offsets b e.1) e.2) (axisTail (offsets b e.1) e.2)
    (fun f hf => test f (Finset.mem_biUnion.mpr ⟨e,he,List.mem_toFinset.mpr hf⟩))
  rw [axialSplit,endAxial] at t
  rw [gauge_chord,next _ _ _ _ hn r.2]
  exact t.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast tailLength _ _ _ r.1) hd)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.axial
#print axioms XuGap.AxialCopies.next
#print axioms XuGap.AxialCopies.gauge_chord
#print axioms XuGap.AxialCopies.weak_axial
