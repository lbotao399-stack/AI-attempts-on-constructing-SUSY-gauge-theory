import XuGap.InwardTurn

/-!
# Covariance after evaluation on an arbitrary positive energy cut

The two expansions can use different Banach spaces and energy
weights. They use one linear extension of the limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedSpace ℝ E'] [CompleteSpace E']
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}
    {cut' : ℝ → E' →L[ℂ] (H →L[ℂ] H)}
    (M : WilsonWord E) (N : WilsonWord E') (fp : FinitePart)

omit [CompleteSpace H] in
theorem WilsonWord.cut_turn {G : LorentzAction J Λ} {g : Λ} {z : ℂ}
    (h : ∀ t, 0 ≤ t → SliceTurn G g e z
      (fun c => cut c (M.field t)) (fun c => cut' c (N.field t))) :
    SliceTurn G g e z (fun c => cut c (M.integrated fp))
      (fun c => cut' c (N.integrated fp)) := by
  intro a b x y ha hb hx hy wx wy
  exact N.two_maps M fp
    ((pairFunctional ((G.motion g).W x) ((G.motion g).W y)).comp (cut' b))
    (z • (pairFunctional x y).comp (cut a))
    (fun t ht => h t ht ha hb hx hy wx wy)

#print axioms XuGap.WilsonWord.cut_turn

end XuGap
