import PatchGap.Run

/-! The actual link patch and its generated axial squares lie within the same uniform distance from the lower corner. -/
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

variable {base : Site n} {S : Finset (Link n)}

theorem lift_link (l : lifted base S B) (h : e ∈ S) :
    nativeSupDist (anchor base) (anchor e.1) ≤ 4*B := by
  have v := radius_path base (fourAxis (offsets base e.1 0) (offsets base e.1 1)
    (offsets base e.1 2) (offsets base e.1 3))
  rw [endAxial] at v
  exact v.trans (path_size _ (l _ h).1)

theorem lift_face (l : lifted base S B) {p : CurlRead n} (h : p ∈ axialPatchCurls base S) :
    nativeSupDist (anchor base) (anchor p.1) ≤ 4*B := by
  obtain ⟨f,hf,g⟩ := Finset.mem_biUnion.mp h
  have q := radius_face (List.mem_toFinset.mp g)
  refine ((distance_add _ _ _).trans (Nat.add_le_add (radius_path _ _) q)).trans ?_
  rw [← List.length_append,axialSplit]
  exact path_size _ (l _ hf).1

theorem center_walk {x : Site n} {p : List Step} (hp : endSigned x p = e.1) (q : List Step) :
    e ∈ pathReads x (walk e p q) := by
  induction p generalizing x with
  | nil =>
    change x = e.1 at hp
    subst x
    exact List.mem_cons_self
  | cons s p ih => exact List.mem_cons_of_mem _ (ih hp)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.lift_link
#print axioms XuGap.PatchGap.lift_face
#print axioms XuGap.PatchGap.center_walk
