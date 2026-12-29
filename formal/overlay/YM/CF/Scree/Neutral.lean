import YM.CF.Scree.Form

/-!
# Fermion number

A term of the effective action is neutral if multiplying every fermion field by the
same phase does not change it. The gluino mass term `λλ` is gauge invariant, so gauge
covariance does not exclude it from the effective action. Neutrality does.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Scree
open Fock NormedSpace
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- Multiplication of every one-particle state by the phase `c`. -/
def phaseU (n : Type*) [LinearOrder n] [Fintype n] (c : unitary ℂ) : UNI n :=
  ⟨(c:ℂ) • (1:Op n),by
    have h := c.property
    rw [unitary.mem_iff] at h ⊢
    constructor <;> rw [star_smul,star_one,smul_mul_smul_comm,mul_one]
    · rw [h.1,one_smul]
    · rw [h.2,one_smul]⟩

lemma phaseU_comm (c : unitary ℂ) (U : UNI n) : phaseU n c*U=U*phaseU n c :=
  Subtype.ext (by change ((c:ℂ) • (1:Op n))*U.val=U.val*((c:ℂ) • (1:Op n)); simp)

/-- `Y` is invariant under a common phase of all fermion fields. -/
def Neutral (Y : ribbon n) : Prop := ∀ c : unitary ℂ, paintR false false (phaseU n c) Y=Y

namespace Neutral
variable {X Y : ribbon n}
lemma zero : Neutral (0:ribbon n) := fun _ => map_zero _
lemma one : Neutral (1:ribbon n) := fun _ => map_one _
lemma add (h : Neutral X) (k : Neutral Y) : Neutral (X+Y) := fun c => by rw [map_add,h c,k c]
lemma sub (h : Neutral X) (k : Neutral Y) : Neutral (X-Y) := fun c => by rw [map_sub,h c,k c]
lemma neg (h : Neutral X) : Neutral (-X) := fun c => by rw [map_neg,h c]
lemma mul (h : Neutral X) (k : Neutral Y) : Neutral (X*Y) := fun c => by rw [map_mul,h c,k c]
lemma pow (h : Neutral X) (k : ℕ) : Neutral (X^k) := fun c => by rw [map_pow,h c]
lemma sum {ι : Type*} (s : Finset ι) {f : ι → ribbon n} (h : ∀ i∈s, Neutral (f i)) : Neutral (∑ i∈s, f i) :=
  fun c => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi c
end Neutral
end YM.CF.Scree
end
