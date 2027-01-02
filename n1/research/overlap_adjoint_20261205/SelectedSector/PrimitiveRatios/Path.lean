import PrimitiveRatios.Neighborhood

/-! Every signed step reads the stored positive link. Whole path products and their single-coordinate derivatives preserve order and repeated visits. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}

variable {p : List (Link n × Bool)} (h : ∀ e ∈ PatchGap.possible p, U e = V e)

omit [NeZero n] in
include h in
theorem path : PatchGap.word U p = PatchGap.word V p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have a := h e.1 (by simp [PatchGap.possible])
    have b := ih fun f u => h f (by simp [PatchGap.possible] at u ⊢; exact Or.inr u)
    rw [PatchGap.word,PatchGap.word,b]
    simp only [PatchGap.value,a]

omit [NeZero n] in
include h in
theorem tangent (z : Coordinate n) : PatchGap.linear U z p = PatchGap.linear V z p := by
  have e : (fun t => PatchGap.word (PatchGap.vary U z t) p) =
      fun t => PatchGap.word (PatchGap.vary V z t) p := by
    funext t
    exact path fun l hl => by simp only [PatchGap.vary,h l hl]
  rw [← (PatchGap.word_deriv U z p).deriv,← (PatchGap.word_deriv V z p).deriv,e]

theorem travel {l : List Step} (w : Within U V x a) (g : (l.length:ℝ) ≤ a) :
    TreeSlice.travel U x l = TreeSlice.travel V x l := by
  apply (show Function.Injective fundamental from ActualSU2HaarU01.mat_injective)
  rw [TreeSlice.read,TreeSlice.read]
  refine path fun e he => w e ?_
  rw [PatchGap.possible,PatchGap.letters_reads,List.mem_toFinset] at he
  exact (Nat.cast_le.mpr (AxialCopies.read_radius he)).trans g

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.path
#print axioms XuGap.PrimitiveRatios.tangent
#print axioms XuGap.PrimitiveRatios.travel
