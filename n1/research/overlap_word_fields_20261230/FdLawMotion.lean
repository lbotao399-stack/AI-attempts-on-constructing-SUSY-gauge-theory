import FdLawRead

/-!
# Translation and Lorentz covariance recovered from the two Gram contractions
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

theorem carry_iff (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F)) (U : T.H ≃ₗᵢ[ℂ] T.H)
    (L : I → T.U.smooth) (e : ∀ i, U (E i) = (L i : T.H))
    (V Z : T.L) (f g : Test) :
    Carry E U (K V f) (K Z g) ↔ ∀ i j, ⟪(E j : T.H),U (F V f (E i))⟫_ℂ =
      ⟪(E j : T.H),(F Z g (L i) : T.H)⟫_ℂ := by
  unfold Carry
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [e i]
  simp only [gram_column d r,gram_row d r a]
  simp

theorem move_iff (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F)) :
    MoveData E K ↔ WordMove (withField T F) E := by
  constructor
  · intro h V x f g k p
    exact (carry_iff d r a (T.U.trans x) (fun i => T.U.move x (E i)) (fun _ => rfl)
      V V f g).mp (h V x f g k p)
  · intro h V x f g k p
    exact (carry_iff d r a (T.U.trans x) (fun i => T.U.move x (E i)) (fun _ => rfl)
      V V f g).mpr (h V x f g k p)

theorem lorentz_iff (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F)) :
    LorentzData E K ↔ WordLorentz (withField T F) E := by
  constructor
  · intro h V A A' f g k p y
    exact (carry_iff d r a (T.U.lor A) (fun i => lo T A (E i)) (fun _ => rfl)
      V (T.rot (A,A') V) f g).mp (h V A A' f g k p y)
  · intro h V A A' f g k p y
    exact (carry_iff d r a (T.U.lor A) (fun i => lo T A (E i)) (fun _ => rfl)
      V (T.rot (A,A') V) f g).mpr (h V A A' f g k p y)

#print axioms FieldReconstruction.carry_iff
#print axioms FieldReconstruction.move_iff
#print axioms FieldReconstruction.lorentz_iff
end FieldReconstruction
