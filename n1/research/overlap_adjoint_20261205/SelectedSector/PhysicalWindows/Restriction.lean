import PhysicalWindows.Subsum
import PhysicalWindows.Patch

/-! Transfer patch reconstruction from the complete channel roster to the selected frozen rows. No nonzero coefficient test is used. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}
variable {read : F → Finset (Link n)} {live fixed : Finset (Link n)}
    {offset : Coordinate n → ℝ}

theorem Compare.restrict (mask : W.active = activeSet live) (support : possible V read)
    (h : Compare W V a R Z x A D t Q) :
    Compare W (keep live read (held fixed offset V)) (a ∘ Subtype.val) R Z x A D t Q := by
  obtain ⟨w,hw,inside,outside⟩ := h
  refine ⟨w ∘ Subtype.val,(sub_cost _).trans hw,?_,?_⟩
  · intro z hz he
    have g : z ∈ activeSet live := by rwa [← mask]
    rw [selected_combine (held_possible support) g]
    exact inside z hz he
  intro z hz he
  have g : z ∈ activeSet live := by rwa [← mask]
  rw [selected_combine (held_possible support) g]
  exact outside z hz he

theorem Patch.restrict (mask : W.active = activeSet live) (support : possible V read)
    (h : Patch W V a B Kf Kc Kt R A D t x) :
    Patch W (keep live read (held fixed offset V)) (a ∘ Subtype.val) B Kf Kc Kt R A D t x := by
  obtain ⟨Z,P,Q,hz,g,v,q⟩ := h
  exact ⟨Z,P,Q,hz,g,v.restrict mask support,fun p hp => (q p hp).restrict mask support⟩

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Compare.restrict
#print axioms XuGap.PhysicalWindows.Patch.restrict
