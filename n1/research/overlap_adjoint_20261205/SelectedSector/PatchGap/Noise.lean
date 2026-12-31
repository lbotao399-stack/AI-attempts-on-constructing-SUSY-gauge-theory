import PatchGap.LocalBond
import PatchGap.Plaquette

/-! Use the true negative noise amplitude exactly once. All potential input coordinates lie in the double axial radius and all three weighted output rows stay in the full Gram. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]

open Sprint19 ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse)
variable {H X : Type} [Fintype H] {m : ℕ} {U : Config n} {data : Data H n m}
    {x : Coordinate n} {g : Site n → SU2} {B Kf Kc Kt R : ℕ}
    {a : Label H n m → Coordinate n} {A D t δ : ℝ} {Q : Config n → SU2}
    {p : Predictor n S T J K I}

theorem Predictor.reach {tree : List Step} {base : Site n}
    (hl : lifted base (p.crossing tree) B) (hc : x.1 ∈ p.crossing tree)
    {z : Coordinate n} (hz : z.1 ∈ p.links) : near (8*B) x z := by
  unfold near
  rw [show 8*B = 4*B+4*B by omega]
  exact (distance_add _ _ _).trans (Nat.add_le_add
    ((distance_reverse _ _).trans (lift_link hl hc)) (lift_link hl (p.sub_crossing tree hz)))

theorem noise_compare (W : Windows X (Coordinate n)) (channel : H) (bond : Link m)
    (factor : noiseFactor data channel ≠ 0) (amount : ((noiseFactor data channel)⁻¹)^2 ≤ A^2)
    (identify : ∀ i z, data.Q channel bond i z = rightRead Q U i z)
    (branch : p.branch U Q) (weak : p.WeakPatch U g Kf Kc δ)
    (budget : p.b.cost Kf Kc*δ ≤ D*t)
    (base : ∀ i, near R x (a (noise n channel bond i)))
    {tree : List Step} {corner : Site n}
    (hl : lifted corner (p.crossing tree) B) (hc : x.1 ∈ p.crossing tree) (radius : 8*B ≤ R) :
    Compare W (rows data) a R (fun e => rot (g e.1)) x A D t p.flat := by
  refine mix (noise n channel bond) _ ((g x.1.1)⁻¹*g p.start) x.2 (rightRead Q U)
    factor amount base ?_ ?_ ?_
  · intro i z
    rw [noise_entry,identify]
  · intro z _ _
    exact (p.close U z g branch weak x).trans budget
  intro z _ hz
  exact p.outside U z g branch weak (fun h => hz ((Predictor.reach (z := z) hl hc h).trans radius)) x

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.reach
#print axioms XuGap.PatchGap.noise_compare
