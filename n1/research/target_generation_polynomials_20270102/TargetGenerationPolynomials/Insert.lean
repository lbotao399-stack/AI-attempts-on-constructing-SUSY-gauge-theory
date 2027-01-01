import TargetGenerationPolynomials.Symmetry

/-! Replace labels independently in a designated subword, retaining its complete exterior context. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {u v : Word V}
  {A : ℕ → Set V}
theorem change_middle (a : Words.SmearedLaws W) {f : V → V}
    (h : ∀ x, f x - x ∈ invisible a) {l w r : Word V}
    (e : Disjoined (l ++ (w ++ r))) :
    W (l ++ (words f w ++ r)) = W (l ++ (w ++ r)) := by
  induction w generalizing l with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨x,g⟩ := t
    have p : Disjoined (l ++ (f x,g) :: (w ++ r)) :=
      TargetBareDifferences.same_place (show Disjoined (l ++ (x,g) :: (w ++ r)) from e) _
    change W (l ++ (f x,g) :: (words f w ++ r)) = _
    refine Eq.trans ?_ ((same a).mp (h x) l (w ++ r) g p)
    simpa only [List.append_assoc,List.singleton_append] using
      ih (l := l ++ [(f x,g)]) (by simpa using p)

theorem change_left (a : Words.SmearedLaws W) {f : V → V}
    (h : ∀ x, f x - x ∈ invisible a) (e : Disjoined (v ++ u)) :
    W (words f v ++ u) = W (v ++ u) :=
  change_middle a h (l := []) (w := v) (r := u) e

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.change_middle
#print axioms TargetGenerationPolynomials.change_left
