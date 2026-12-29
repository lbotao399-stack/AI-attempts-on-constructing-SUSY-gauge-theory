import SurfacePolynomial

/-!
# Real smearing profiles and the finite-radius adjoint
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

structure LocalCurrent (F : Fields m t Λ) where
  op : ℕ → Ops D
  poly : ∀ n, op n ∈ localPoly F univ
  odd : ∀ n, reflectGrade F.grade (op n) = -op n
  fixed : ∀ X ∈ F.generators univ, stableAction (reflectGrade F.grade) op X
  vacuum : ∀ X ∈ localPoly F univ,
    Tendsto (fun n => ⟪(op n).act s.Ω,X.act s.Ω⟫_ℂ) atTop (𝓝 0)
  reflected : ∀ X ∈ localPoly F univ,
    Tendsto (fun n => ⟪(op n).dagger.act s.Ω,X.act s.Ω⟫_ℂ) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem dagger_sub (X Y : Ops D) :
    (X-Y).dagger = X.dagger - Y.dagger := map_sub Ops.starRead X Y

omit [CompleteSpace H] in
theorem dagger_neg (X : Ops D) : (-X).dagger = -X.dagger :=
  map_neg Ops.starRead X

theorem surface_star (e : Grading s) (T X : Ops D) :
    surfaceAction (reflectGrade e) T.dagger X =
      -(surfaceAction (reflectGrade e) T (reflectGrade e X.dagger)).dagger := by
  rw [surface_apply,surface_apply,reflect_twice,dagger_sub,Ops.reverse,Ops.reverse,
    reflect_adjoint,Ops.involution,Ops.involution]
  exact (neg_sub ((reflectGrade e X) * T.dagger) (T.dagger * X)).symm

variable (J : LocalCurrent F)

theorem current_fixed (h : X ∈ localPoly F univ) :
    stableAction (reflectGrade F.grade) J.op X :=
  stable_algebra J.fixed h

def currentStar : LocalCurrent F where
  op n := (J.op n).dagger
  poly n := polynomial_dagger (J.poly n)
  odd n := by rw [reflect_adjoint,J.odd,dagger_neg]
  fixed X hX := by
    have k : X ∈ localPoly F univ := Algebra.subset_adjoin hX
    obtain ⟨Y,hy⟩ := current_fixed J (polynomial_reflect (polynomial_dagger k))
    refine ⟨-Y.dagger,?_⟩
    filter_upwards [hy] with n hn
    rw [surface_star,hn]
  vacuum := J.reflected
  reflected X hX := by
    simp only [Ops.involution]
    exact J.vacuum X hX

theorem action_inside {R : Type*} [Ring R] [Algebra ℂ R] (L : Subalgebra ℂ R)
    {σ : R →ₐ[ℂ] R} {T X : R} (k : T ∈ L) (h : X ∈ L) (a : σ X ∈ L) :
    surfaceAction σ T X ∈ L := by
  rw [surface_apply]
  exact L.sub_mem (L.mul_mem k h) (L.mul_mem a k)

theorem current_local (n : ℕ) (h : X ∈ localPoly F univ) :
    surfaceAction (reflectGrade F.grade) (J.op n) X ∈ localPoly F univ := by
  exact action_inside (R := Ops D) (T := J.op n) (X := X)
    (σ := reflectGrade F.grade) (localPoly F univ) (J.poly n) h (polynomial_reflect h)

#print axioms XuGap.EnergyUnits.dagger_sub
#print axioms XuGap.EnergyUnits.dagger_neg
#print axioms XuGap.EnergyUnits.surface_star
#print axioms XuGap.EnergyUnits.current_fixed
#print axioms XuGap.EnergyUnits.action_inside
#print axioms XuGap.EnergyUnits.current_local

end EnergyUnits
end XuGap
