import PatchGap.Lift
import PatchGap.Square

/-! Bound each input to the direct row using only the ordered axial stencil and one actual plaquette step. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
  ActualNativeSignedRootedPredictor851
variable {B Kf Kc Kt : ℕ} {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_self distance_add distance_symm distance_reverse)

theorem stencil_lift (h : Stencil active B Kf Kc Kt e P Q) :
    ∃ base S, lifted base S B ∧ e ∈ S ∧ P = axialPatchCurls base S := by
  cases h with
  | inside base root p q hp hq ha hb ht hl =>
    exact ⟨base,_,hl,List.mem_toFinset.mpr (center_walk hp q),rfl⟩
  | crossing site site' path path' w w' hw0 hw'0 hw hw' he he' root root' left right
      conn weight hweight0 hweight hc base p q hp hq ha hb hlen hlen' hclen htlen hl =>
    exact ⟨base,_,hl,Finset.mem_union_right _ (List.mem_toFinset.mpr (center_walk hp q)),rfl⟩

theorem radius_square (h : Stencil active B Kf Kc Kt e P Q) {p : CurlRead n} (hp : p ∈ P) :
    nativeSupDist (anchor e.1) (anchor p.1) ≤ 8*B := by
  obtain ⟨base,S,l,b,rfl⟩ := stencil_lift h
  rw [show 8*B = 4*B+4*B by omega]
  exact (distance_add _ _ _).trans (Nat.add_le_add
    ((distance_reverse _ _).trans (lift_link l b)) (lift_face l hp))

theorem one_away (p : CurlRead n) {f : Link n} (hf : f ∈ possible (loop p)) :
    nativeSupDist (anchor p.1) (anchor f.1) ≤ 1 := by
  simp only [possible,loop,List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,
    List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact (distance_self _).le.trans (Nat.zero_le _)
  · exact one_step _ _
  · exact one_step _ _
  exact (distance_self _).le.trans (Nat.zero_le _)

theorem radius_read (h : Stencil active B Kf Kc Kt e P Q) {p : CurlRead n} (hp : p ∈ P)
    {f : Link n} (hf : f ∈ possible (loop p)) :
    nativeSupDist (anchor e.1) (anchor f.1) ≤ 8*B + 1 :=
  (distance_add _ _ _).trans (Nat.add_le_add (radius_square h hp) (one_away _ hf))

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.stencil_lift
#print axioms XuGap.PatchGap.radius_square
#print axioms XuGap.PatchGap.one_away
#print axioms XuGap.PatchGap.radius_read
