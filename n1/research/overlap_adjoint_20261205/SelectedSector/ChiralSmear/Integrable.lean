import ChiralSmear.Subtract

/-! The restricted gauge coefficient, the row occupations and the actual pair minors are integrable for the original product of link measures. -/
namespace XuGap.ChiralSmear
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 MeasureTheory
open PlusQuartet (joint weight)
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "J" => Site r.geometry.n × Fin 3
local notation "β" => r.beta
local notation "λ₀" => gaugeDensity r.beta U
local notation "V" => denominator (n:=r.geometry.n) r.beta 0
local notation "L" => linkMeasure r.geometry.n
local notation "a" => r.spacing
local notation "d" => ChiralQuartet.diagonal U
variable (Z : ℝ) (f g : Site r.geometry.n → ℂ)
variable (i j : Site r.geometry.n × Fin 3)

open scoped Matrix Matrix.Norms.L2Operator
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

theorem measurable_minor :
    Measurable (fun A : r.gaugeConfig => ChiralQuartet.minor A i j) := by
  have h : Measurable (fun A : r.gaugeConfig => PairedCells.cell A id 0) :=
    CellMeasure.matrix id (fun _ => by simp) 0
  have e : Continuous (fun P : Op r.geometry.n =>
    (P (ChiralQuartet.slot i 0) (ChiralQuartet.slot i 0)).re *
    (P (ChiralQuartet.slot j 0) (ChiralQuartet.slot j 0)).re -
    (‖P (ChiralQuartet.slot j 0) (ChiralQuartet.slot i 0)‖^2 +
     ‖P (ChiralQuartet.slot j 0) (ChiralQuartet.slot i 1)‖^2)) := by fun_prop
  exact e.measurable.comp h

theorem diagonal_product : 0 ≤ d i * d j ∧ d i * d j ≤ 1 :=
  ⟨mul_nonneg (ChiralQuartet.diagonal_nonnegative U _) (ChiralQuartet.diagonal_nonnegative U _),
    mul_le_one₀ (ChiralQuartet.diagonal_le U _) (ChiralQuartet.diagonal_nonnegative U _)
      (ChiralQuartet.diagonal_le U _)⟩

theorem joint_le : joint r U i j ≤ weight r U :=
  (PlusQuartet.upper r U i j).2.trans (mul_le_of_le_one_right
    (PlusQuartet.nonnegative r U) (diagonal_product r U i j).2)

theorem weight_le : weight r U ≤ KernelOrder.density β U 2 := by
  unfold weight
  split
  · exact le_rfl
  exact KernelOrder.nonnegative _ _ r.geometry.lower r.geometry.even _

theorem integrable_joint : Integrable (fun A => joint r A i j) L := by
  have h := KernelOrder.integrable β r.geometry.lower r.geometry.even 2
  refine h.mono' (h.aestronglyMeasurable.mul (measurable_minor r i j).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (PlusQuartet.upper r A i j).1]
  exact (joint_le r A i j).trans (weight_le r A)

theorem integrable_weight : Integrable (weight r) L := by
  have h : Integrable (fun A => ∑ i : J, ∑ j : J, joint r A i j) L :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_joint r i j
  simp_rw [PlusQuartet.mass r] at h
  simpa only [inv_mul_cancel_left₀ (show (2:ℝ) ≠ 0 by norm_num)] using h.const_mul (2:ℝ)⁻¹

theorem integrable_diagonal :
    Integrable (fun A => PlusQuartet.independent r A i j) L := by
  have h : Measurable (fun A : r.gaugeConfig => PairedCells.cell A id 0) :=
    CellMeasure.matrix id (fun _ => by simp) 0
  have e : Continuous (fun P : Op r.geometry.n =>
    (P (ChiralQuartet.slot i 0) (ChiralQuartet.slot i 0)).re *
    (P (ChiralQuartet.slot j 0) (ChiralQuartet.slot j 0)).re) := by fun_prop
  have w := integrable_weight r
  refine w.mono' (w.aestronglyMeasurable.mul (e.measurable.comp h).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun A => ?_)
  obtain ⟨v,u⟩ := diagonal_product r A i j
  rw [PlusQuartet.independent,Real.norm_of_nonneg (mul_nonneg (PlusQuartet.nonnegative r A) v)]
  exact mul_le_of_le_one_right (PlusQuartet.nonnegative r A) u

end

end
end XuGap.ChiralSmear
#print axioms XuGap.ChiralSmear.measurable_minor
#print axioms XuGap.ChiralSmear.diagonal_product
#print axioms XuGap.ChiralSmear.joint_le
#print axioms XuGap.ChiralSmear.weight_le
#print axioms XuGap.ChiralSmear.integrable_joint
#print axioms XuGap.ChiralSmear.integrable_weight
#print axioms XuGap.ChiralSmear.integrable_diagonal
