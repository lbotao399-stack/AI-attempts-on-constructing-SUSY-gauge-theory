import SurfaceDerivatives
import SurfaceDouble

/-!
# All lower momenta preserve the polynomial vectors by the elementary Ward laws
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

structure CurrentSurfaces (g : Generators m) (F : Fields m t Λ) where
  row : Fin 2 → LocalCurrent F
  same : ∀ i j, currentBracket (row i) (row j) 0
  mixed : ∀ i j, currentBracket (row i) (currentStar (row j)) ((2:ℂ) • momentumOp g i j)
  shell : ∀ μ i, zeroAction (reflectGrade F.grade)
    (fun n => g.π μ * (row i).op n - (row i).op n * g.π μ) (F.generators univ)

variable (C : CurrentSurfaces g F) (i j : Fin 2) (μ : Fin 4) (A B : localPoly F univ)

theorem reflect_two {R : Type*} [Ring R] [Algebra ℂ R] {σ : R →ₐ[ℂ] R} {T U : R}
    (a : σ T = -T) (b : σ U = -U) : σ (T*U+U*T) = T*U+U*T := by
  simp only [map_add,map_mul,a,b,neg_mul_neg]

theorem reflect_even {R : Type*} [Ring R] [Algebra ℂ R] {σ : R →ₐ[ℂ] R} {P : R}
    (a : σ P = P) (X : R) :
    σ (gradedAction P false X) = gradedAction P false (σ X) := by
  rw [gradedAction_even,gradedAction_even,map_sub,map_mul,map_mul,a]

theorem bracket_compatible (J K : LocalCurrent F) (h : currentBracket J K P) :
    P ∈ surfaceCompatible (reflectGrade F.grade) (localPoly F univ) := by
  intro X hX
  refine ⟨current_double_local J (⟨X,hX⟩ : localPoly F univ) K h,?_⟩
  let V := fun n => J.op n * K.op n + K.op n * J.op n
  have d := surface_flat (R := Ops D) (T := V) (P := P) (E := F.generators univ)
    (X := X) h hX
  have k := surface_flat (R := Ops D) (T := V) (P := P) (E := F.generators univ)
    (X := reflectGrade F.grade X) h (polynomial_reflect (F := F) (X := X) hX)
  obtain ⟨n,a,b⟩ := (d.and k).exists
  have v : reflectGrade F.grade (V n) = V n :=
    reflect_two (R := Ops D) (σ := reflectGrade F.grade) (T := J.op n) (U := K.op n)
      (J.odd n) (K.odd n)
  rw [← a,← b]
  exact reflect_even (R := Ops D) (σ := reflectGrade F.grade) (P := V n) v X

include C in
theorem generator_compatible :
    g.π μ ∈ surfaceCompatible (reflectGrade F.grade) (localPoly F univ) := by
  apply compatible_frame (R := Ops D) _ g.π
  intro i j
  change (2:ℂ) • momentumOp g i j ∈ _
  exact bracket_compatible (P := (2:ℂ) • momentumOp g i j) (C.row i)
    (currentStar (C.row j)) (C.mixed i j)

def generatorPoly : localPoly F univ :=
  ⟨gradedAction (g.π μ) false A.val,(generator_compatible C μ A.val A.property).1⟩

theorem commutator_ground (P : Ops D) (k : P.act s.Ω = 0) (X : Ops D) :
    (gradedAction P false X).act s.Ω = P.act (X.act s.Ω) := by
  change P.act (X.act s.Ω) - X.act (P.act s.Ω) = _
  rw [k,map_zero,sub_zero]

theorem generator_state :
    polynomialStates F (generatorPoly C μ A) = (g.π μ).act (polynomialStates F A) :=
  commutator_ground _ (ground_momentum g μ) _

theorem generator_current :
    currentValue (C.row i) (generatorPoly C μ A) =
      gradedAction (g.π μ) false (currentValue (C.row i) A) := by
  have k := (generator_compatible C μ A.val A.property).2
  have h := zero_algebra (R := Ops D) (C.shell μ i) (X := A.val) A.property
  obtain ⟨n,hn,d,f⟩ := (h.and ((current_settles (C.row i) A).and
    (current_settles (C.row i) (generatorPoly C μ A)))).exists
  have z := surface_commutes (R := Ops D) (σ := reflectGrade F.grade)
    (P := g.π μ) (X := A.val) k ((C.row i).op n)
  rw [← d,← f]
  exact (sub_eq_zero.mp (z.trans hn)).symm

#print axioms XuGap.EnergyUnits.reflect_two
#print axioms XuGap.EnergyUnits.reflect_even
#print axioms XuGap.EnergyUnits.bracket_compatible
#print axioms XuGap.EnergyUnits.generator_compatible
#print axioms XuGap.EnergyUnits.commutator_ground
#print axioms XuGap.EnergyUnits.generator_state
#print axioms XuGap.EnergyUnits.generator_current

end EnergyUnits
end XuGap
