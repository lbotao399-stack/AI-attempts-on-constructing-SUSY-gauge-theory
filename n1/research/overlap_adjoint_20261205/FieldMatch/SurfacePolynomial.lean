import SurfacePlateau

/-!
# The compact polynomial algebra is an adjoint-stable graph core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

open Continuum (Tests Fields hookTests)

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {Λ : Type*} {F : Fields m t Λ}

open Compose (localPoly)
variable {X Y T U P : Ops D}

theorem polynomial_letter (F : Fields m t Λ) (i : Λ) (f : t.compact) :
    F.generator i f ∈ localPoly F univ :=
  Algebra.subset_adjoin ⟨i,f,subset_univ _,rfl⟩

theorem polynomial_word (F : Fields m t Λ) (w : List (Λ × t.compact)) :
    F.word w ∈ localPoly F univ := by
  induction w with
  | nil => exact (localPoly F univ).one_mem
  | cons a w ih =>
    rw [F.word_cons]
    exact (localPoly F univ).mul_mem (polynomial_letter F _ _) ih

theorem polynomial_reflect (h : X ∈ localPoly F univ) :
    reflectGrade F.grade X ∈ localPoly F univ := by
  unfold localPoly at h
  induction h using Algebra.adjoin_induction with
  | mem Y hy =>
    obtain ⟨i,f,_,rfl⟩ := hy
    rw [reflect_letter]
    exact (localPoly F univ).smul_mem (polynomial_letter F _ _) _
  | algebraMap z => rw [AlgHom.commutes]; exact (localPoly F univ).algebraMap_mem z
  | add _ _ _ _ a b => rw [map_add]; exact (localPoly F univ).add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact (localPoly F univ).mul_mem a b

omit [CompleteSpace H] in
theorem dagger_scalar (z : ℂ) :
    (algebraMap ℂ (Ops D) z).dagger = algebraMap ℂ (Ops D) (conj z) := by
  apply Subtype.ext
  apply (algebraMap ℂ (Ops D) z).pair.unique
  intro x y
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  change ⟪z • x,y⟫_ℂ = ⟪x,conj z • y⟫_ℂ
  rw [inner_smul_left,inner_smul_right]

theorem polynomial_dagger (h : X ∈ localPoly F univ) : X.dagger ∈ localPoly F univ := by
  unfold localPoly at h
  induction h using Algebra.adjoin_induction with
  | mem Y hy =>
    obtain ⟨i,f,_,rfl⟩ := hy
    rw [F.generator_star]
    exact polynomial_letter F _ _
  | algebraMap z => rw [dagger_scalar]; exact (localPoly F univ).algebraMap_mem _
  | add X Y _ _ a b =>
    rw [show (X+Y).dagger = X.dagger + Y.dagger from map_add Ops.starRead X Y]
    exact (localPoly F univ).add_mem a b
  | mul X Y _ _ a b =>
    rw [Ops.reverse]
    exact (localPoly F univ).mul_mem b a

def polynomialAdd (F : Fields m t Λ) : AddCommGroup ↥(localPoly F univ) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local instance] polynomialAdd

def polynomialStates (F : Fields m t Λ) : localPoly F univ →ₗ[ℂ] D where
  toFun A := A.val.act s.Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem polynomial_graph (F : Fields m t Λ) (g : Generators m)
    (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (cyc : F.HilbertCyclic) :
    wordGraph (W := ↥(localPoly F univ)) s (polynomialStates F) := by
  let l := fun w => (⟨F.word w,polynomial_word F w⟩ : localPoly F univ)
  intro x
  obtain ⟨p,a,b⟩ := word_graph_of_fields F g pos cyc x
  refine ⟨fun n => Finsupp.linearCombination ℂ l (p n),?_,?_⟩
  · simp only [Finsupp.apply_linearCombination]
    exact a
  simp only [Finsupp.apply_linearCombination ℂ (polynomialStates F)]
  exact b

#print axioms XuGap.EnergyUnits.polynomial_letter
#print axioms XuGap.EnergyUnits.polynomial_word
#print axioms XuGap.EnergyUnits.polynomial_reflect
#print axioms XuGap.EnergyUnits.dagger_scalar
#print axioms XuGap.EnergyUnits.polynomial_dagger
#print axioms XuGap.EnergyUnits.polynomial_graph

end EnergyUnits
end XuGap
