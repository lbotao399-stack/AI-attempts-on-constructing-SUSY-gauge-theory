import ChargeLimit.Probe
import ChargeLimit.Polynomial

/-! The two current coefficients enter linearly. Their adjoints
are conjugate-linear in exactly the same coefficients. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Monomials
variable {T : QuantumTheory}

def matrixElement (u v : T.domain) : Op T →ₗ[ℂ] ℂ where
  toFun A := ⟪(u:T.H),(A v:T.H)⟫_ℂ
  map_add' A B := by exact inner_add_right _ _ _
  map_smul' a A := by exact inner_smul_right _ _ _

lemma split_current (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) (f : Test) :
    T.supercurrent z y μ α f =
      z • T.supercurrent 1 0 μ α f + y • T.supercurrent 0 1 μ α f := by
  simp [QuantumTheory.supercurrent,Matrix.add_apply,Matrix.smul_apply,add_smul,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

lemma split_star (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) (f : Test) :
    currentStar T z y μ α f =
      star z • currentStar T 1 0 μ α f + star y • currentStar T 0 1 μ α f := by
  simp [currentStar,Matrix.add_apply,Matrix.smul_apply,add_smul,star_mul',
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

lemma split_left (T : QuantumTheory) (z y : ℂ) (α : Fin 2) :
    leftTest T z y α = z • leftTest T 1 0 α + y • leftTest T 0 1 α :=
  funext fun _ => split_current _ _ _ _ _ _

lemma split_right (T : QuantumTheory) (z y : ℂ) (α : Fin 2) :
    rightTest T z y α = star z • rightTest T 1 0 α + star y • rightTest T 0 1 α :=
  funext fun _ => split_star _ _ _ _ _ _

lemma split_div (T : QuantumTheory) (z y : ℂ) (α : Fin 4) (f : Test) :
    divCurrent T z y α f = z • divCurrent T 1 0 α f + y • divCurrent T 0 1 α f := by
  simp only [divCurrent,split_current T z y,Finset.sum_add_distrib,Finset.smul_sum]

lemma split_single (T : QuantumTheory) (z y : ℂ) (α : Fin 2) (n : ℕ) (b : Bool) (f : Test) :
    singleAt T z y α n b f =
      z • singleAt T 1 0 α n b f + y • singleAt T 0 1 α n b f := by
  simp only [singleAt,split_left T z y,Pi.add_apply,Pi.smul_apply,delta_first]

end ChargeLimit.Physical
