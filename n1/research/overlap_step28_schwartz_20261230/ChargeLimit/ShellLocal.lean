import ChargeLimit.ShellResponse
import ChargeLimit.CloverCurrent

/-! An algebraic condition on the location of the fermion. The clover
coefficients may depend on every gauge link and on the output spin. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open LatticeWard (Admissible Current divergence pair)
open Center (convertRaw remote)
variable {J : Current N}

def Local (J : Current N) :=
  ∀ (x : Lattice N) (μ α : Fin 4) (U : GaugeField (N*2)) (A : Grassmann N),
    remote x A → convertRaw N (A * J x μ α U) = convertRaw N A * J x μ α U

theorem clover (N : ℕ+) (z t : ℂ) : Local (Clover.current (N:=N) z t) := by
  intro x μ α U A ha
  unfold remote at ha
  simp only [Clover.current,Clover.letter,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,
    Center.insert,Center.append_eq,ha,add_zero]

lemma back (x : Lattice N) (μ : Fin 4) : distance (x-unitStep μ) x ≤ 1 := by
  rw [distance,show x-unitStep μ-x = (-unitStep μ : Lattice N) by abel]
  refine Finset.sup_le fun i _ => ?_
  rw [Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]
  by_cases hi : i = μ
  · rw [hi,unitStep,Pi.single_eq_same,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_one_eq_one_mod]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  simp [unitStep,hi]

lemma backward (hf : Far x y m) (hm : 1 < m) (μ : Fin 4) : ∀ j, x-unitStep μ ≠ y j := by
  intro j he
  have hh := hf j
  rw [← he] at hh
  exact hm.not_ge (hh.trans (back x μ))

end ChargeLimit.Separated
