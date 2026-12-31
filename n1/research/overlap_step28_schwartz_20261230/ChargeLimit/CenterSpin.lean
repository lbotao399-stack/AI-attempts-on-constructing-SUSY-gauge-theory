import ChargeLimit.CenterLinear
import ChargeLimit.CenterSpinSlot

/-! The literal spin response in one-slot form and the complete
external Wick correction, on every admitted gauge field. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

abbrev operator (U : GaugeField (N*2)) := overlap (opposite N) (fermionLinks U)

def spin (β : ℝ) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :=
  ∑ a, ∑ t, slot β x α t a U • row (operator U) (x,t,a)

def spinCross (β : ℝ) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2))
    (X : Grassmann N) :=
  ∑ a, ∑ t, slot β x α t a U • linearCross (operator U) (x,t,a) X

theorem spin_identity (β : ℝ) (x : Lattice N) (α : Fin 4)
    (h : Regular (fermionLinks U)) :
    Equation.spinRow β x α U = spin β x α U := by
  have hk : (C N * operator U)ᵀ = -(C N * operator U) := charge_overlap _ _ h
  have he : pairForm (opposite N) U = C N * operator U := rfl
  simp only [Equation.spinRow,he,slope hk,smul_neg,neg_neg,shift_eq,Finset.sum_smul,
    ← smul_smul,spin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.smul_sum,spin_contract]

theorem spin_full (β : ℝ) (x : Lattice N) (α : Fin 4) (A : Grassmann N)
    (h : Regular (fermionLinks U)) :
    convertRaw N (A * Equation.spinRow β x α U) =
      convertRaw N A * spin β x α U + spinCross β x α U (convertRaw N A) := by
  rw [spin_identity β x α h]
  simp only [spin,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,linear,smul_add,
    Finset.sum_add_distrib,spinCross]

end ChargeLimit.Center
