import YM.CF.Scree.Form

/-!
# Fermion number modulo four

A term of the effective action is neutral if multiplying every fermion field by `i`
does not change it. The lattice measure has this symmetry exactly, because the rank of
the chiral projector is constant modulo four (`Index/BlockMod4.lean`); an arbitrary
phase is not a symmetry. The gluino mass term `λλ` is gauge invariant, so gauge
covariance does not exclude it from the effective action. Neutrality does.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Scree
open Finset SU Fock Spire Mesa Drapes Precision Pastry NormedSpace
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- The fourth roots of unity. -/
def Rot := {c : unitary ℂ // (c:ℂ)^4=1}
/-- Multiplication of every one-particle state by the phase `c`. -/
def phaseU (n : Type*) [LinearOrder n] [Fintype n] (c : Rot) : UNI n :=
  ⟨(c.val:ℂ) • (1:Op n),by
    have h := Unitary.mem_iff.mp c.val.property
    refine Unitary.mem_iff.mpr ⟨?_,?_⟩ <;> rw [star_smul,star_one,smul_mul_smul_comm,mul_one]
    · rw [h.1,one_smul]
    · rw [h.2,one_smul]⟩

lemma phaseU_comm (c : Rot) (U : UNI n) : phaseU n c*U=U*phaseU n c :=
  Subtype.ext (by change ((c.val:ℂ) • (1:Op n))*U.val=U.val*((c.val:ℂ) • (1:Op n)); simp)

/-- `Y` is invariant under the rotation of all fermion fields by a fourth root of unity. -/
def Neutral (Y : ribbon n) : Prop := ∀ c : Rot, paintR false false (phaseU n c) Y=Y

namespace Neutral
variable {X Y : ribbon n}
lemma zero : Neutral (0:ribbon n) := fun _ => map_zero _
lemma one : Neutral (1:ribbon n) := fun _ => map_one _
lemma hollow (z : ℂ) : Neutral (Pastry.hollow z : ribbon n) := fun c =>
  Subtype.ext ((twist_scalar _ _ _).trans (by rw [map_one]; rfl))
lemma add (h : Neutral X) (k : Neutral Y) : Neutral (X+Y) := fun c => by rw [map_add,h c,k c]
lemma sub (h : Neutral X) (k : Neutral Y) : Neutral (X-Y) := fun c => by rw [map_sub,h c,k c]
lemma neg (h : Neutral X) : Neutral (-X) := fun c => by rw [map_neg,h c]
lemma mul (h : Neutral X) (k : Neutral Y) : Neutral (X*Y) := fun c => by rw [map_mul,h c,k c]
lemma pow (h : Neutral X) (k : ℕ) : Neutral (X^k) := fun c => by rw [map_pow,h c]
lemma sum {ι : Type*} (s : Finset ι) {f : ι → ribbon n} (h : ∀ i∈s, Neutral (f i)) : Neutral (∑ i∈s, f i) :=
  fun c => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi c
lemma rsmul (k : ℝ) (h : Neutral X) : Neutral (k • X) := fun c => by rw [map_smul,h c]
lemma tsum {ι : Type*} {f : ι → ribbon n} (h : ∀ i, Neutral (f i)) : Neutral (∑' i, f i) := by
  by_cases hs : Summable f
  · intro c
    let L := (paintR false false (phaseU n c)).toLinearMap.toContinuousLinearMap
    exact (L.map_tsum hs).trans (tsum_congr fun i => h i c)
  · rw [tsum_eq_zero_of_not_summable hs]; exact zero
lemma exp (h : Neutral X) : Neutral (NormedSpace.exp X) := fun c => by
  letI : NormedAlgebra ℚ (ribbon n) := NormedAlgebra.restrictScalars ℚ ℝ (ribbon n)
  let L := paintR false false (phaseU n c)
  exact (map_exp L L.toLinearMap.continuous_of_finiteDimensional X).trans (congrArg _ (h c))
end Neutral
end YM.CF.Scree
end
