import FdLawRead

/-!
# The finite Gram formula for two insertions and both parity signs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {F : OperatorField T}

theorem double_entry (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F))
    (V Z : T.L) (f g : Test) (i j : I) (z : ℂ) :
    Contract (Gram E) (fun k => K Z g k i) (K V f j) z ↔
      z = ⟪(E j : T.H),(F V f (F Z g (E i)) : T.H)⟫_ℂ := by
  have e : (fun k => K Z g k i) = fun k => ⟪(E k : T.H),(F Z g (E i) : T.H)⟫_ℂ :=
    funext fun k => r Z g i k
  rw [e]
  exact gram_row d r a V f j (F Z g (E i)) z

theorem pair_iff (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F)) (V Z : T.L) (c : ℂ) :
    PairData E K V Z c ↔ WordPair (withField T F) E V Z c := by
  constructor
  · intro h f g k p q i j
    obtain ⟨z,u,v⟩ := h f g k p q i j
    have m := (double_entry d r a V Z f g i j (c*z)).mp u
    rw [(double_entry d r a Z V g f i j z).mp v] at m
    exact m.symm
  · intro h f g k p q i j
    refine ⟨_,?_,(double_entry d r a Z V g f i j _).mpr rfl⟩
    exact (double_entry d r a V Z f g i j _).mpr (h f g k p q i j).symm

theorem local_iff (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F)) :
    LocalData E K ↔ WordLocal (withField T F) E := by
  simp only [LocalData,WordLocal,pair_iff d r a]
  rfl

#print axioms FieldReconstruction.double_entry
#print axioms FieldReconstruction.pair_iff
#print axioms FieldReconstruction.local_iff
end FieldReconstruction
