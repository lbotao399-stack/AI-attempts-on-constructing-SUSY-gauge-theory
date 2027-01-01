import TargetGenerationPolynomials.Insert

/-! A left reflection never needs the chosen replacements to commute with the star operation. Reverse the Gram entry, apply the separated test and reverse back. -/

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
theorem change_ket (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : Words.SmearedLaws W) {f : V → V} (h : ∀ x, f x - x ∈ invisible a)
    (b : future u) (c : future v) :
    W (thetaPlus o u ++ words f v) = W (thetaPlus o u ++ v) := by
  rw [future_entry per lim b ((same_future f).mpr c),future_entry per lim b c]
  exact change_left a h (join c (to_past o b))

theorem two_sides (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : Words.SmearedLaws W) {f g : V → V} (h : ∀ x, f x - x ∈ invisible a)
    (j : ∀ x, g x - x ∈ invisible a) (b : future u) (c : future v) :
    W (thetaPlus o (words f u) ++ words g v) = W (thetaPlus o u ++ v) := by
  have r := (same_future f).mpr b
  rw [change_ket per lim a j r c,hermitian (oriented per lim) r c,
    change_ket per lim a h c b,hermitian (oriented per lim) b c]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.change_ket
#print axioms TargetGenerationPolynomials.two_sides
