import SurfaceValues

/-!
# Adjointness and oddness from local weak vacuum decay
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

attribute [local instance] polynomialAdd

variable (J : LocalCurrent F) (A B : localPoly F univ)

theorem surface_anti {R : Type*} [Ring R] {G T : R}
    (h : G * G = 1) (k : G * T * G = -T) : G * T = -(T * G) := by
  rw [← neg_mul,← k,mul_assoc (G*T),h,mul_one]

theorem current_finite_odd (n : ℕ) (x y : D) :
    ⟪(J.op n).act x,F.grade.parityOp.act y⟫_ℂ +
      ⟪(J.op n).act (F.grade.parityOp.act x),y⟫_ℂ = 0 := by
  have h : F.grade.parityOp * J.op n = -(J.op n * F.grade.parityOp) :=
    surface_anti (R := Ops D) (T := J.op n) (G := F.grade.parityOp) (surface_square F.grade) (J.odd n)
  rw [move_ops F.grade.parityOp,F.grade.hermitian]
  change ⟪(F.grade.parityOp * J.op n).act x,y⟫_ℂ + _ = _
  rw [h]
  change ⟪-((J.op n).act (F.grade.parityOp.act x)),y⟫_ℂ + _ = _
  rw [inner_neg_left,neg_add_cancel]

theorem current_pair : fluxPair (polynomialStates F) (currentRead J) (currentRead (currentStar J)) := by
  intro A B
  have a := current_weak J A B
  have b := (current_weak (currentStar J) B A).star
  simp only [Complex.star_def,inner_conj_symm] at b
  refine tendsto_nhds_unique a (b.congr' ?_)
  filter_upwards with n
  exact ((J.op n).pair _ _).symm

theorem current_odd :
    ⟪currentRead J A,F.grade.Γ (polynomialStates F B)⟫_ℂ +
    ⟪F.grade.Γ (polynomialStates F A),currentRead (currentStar J) B⟫_ℂ = 0 := by
  let C : localPoly F univ := ⟨reflectGrade F.grade A.val,polynomial_reflect A.property⟩
  let E : localPoly F univ := ⟨reflectGrade F.grade B.val,polynomial_reflect B.property⟩
  have k (X : Ops D) :
      ((reflectGrade F.grade X).act s.Ω:H) = F.grade.Γ (X.act s.Ω) := by
    have c : F.grade.parityOp.act s.Ω = s.Ω := Subtype.ext F.grade.evenVac
    change F.grade.Γ (X.act (F.grade.parityOp.act s.Ω)) = _
    rw [c]
  have a : (polynomialStates F C:H) = F.grade.Γ (polynomialStates F A) := k A.val
  have b : (polynomialStates F E:H) = F.grade.Γ (polynomialStates F B) := k B.val
  rw [← a,← b,← current_pair J]
  refine tendsto_nhds_unique ((current_weak J A E).add (current_weak J C B))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  have c : polynomialStates F C = F.grade.parityOp.act (polynomialStates F A) := Subtype.ext a
  have d : polynomialStates F E = F.grade.parityOp.act (polynomialStates F B) := Subtype.ext b
  rw [c,d]
  exact (current_finite_odd J n _ _).symm

#print axioms XuGap.EnergyUnits.surface_anti
#print axioms XuGap.EnergyUnits.current_finite_odd
#print axioms XuGap.EnergyUnits.current_pair
#print axioms XuGap.EnergyUnits.current_odd

end EnergyUnits
end XuGap
