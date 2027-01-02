import KernelOrder.Pfaffian

/-! Double only the kernel coordinates. The massless skew form is unchanged, while the determinant of this transformation counts the entire nullity. -/
namespace XuGap.KernelOrder
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U

def doubling (x : ℝ) := if x=0 then (2:ℝ) else 1

local notation "d" => ModeProduct.spectrum (overlap U)
local notation "P" => PairedCells.cell U id 0
local notation "Z" => cfc doubling (star (overlap U) * overlap U)

theorem expand : Z = 1 + P := by
  rw [ModeProduct.evaluate,← PowerTrace.one (ModeProduct.frame D),PairedCells.diagonal,
    PowerTrace.add]
  congr 1
  funext i
  by_cases h : d i = 0 <;> norm_num [doubling,h]

theorem kill : D * P = 0 := by
  have s : SharpVariation.separates U id := fun _ _ a => a
  have e : HeightLabels.height U id 0 = 0 := by
    by_cases a : ∃ i, id (d i) = 0
    · obtain ⟨i,y⟩ := a
      change d i = 0 at y
      rw [HeightLabels.value U id s 0 i y,y,Real.sqrt_zero]
    simp [HeightLabels.height,HeightLabels.eigenvalue,HeightLabels.empty U id 0 a]
  exact norm_le_zero_iff.mp ((HeightBalance.dirac U id s 0).trans_eq e)

theorem determinant : (orderedMatrix Z).det = (2:ℂ)^(nullity U) := by
  have e : (orderedMatrix Z).det = (Z).det := det_reindex_self (slotOrder n) Z
  rw [e,ModeProduct.evaluate,PowerTrace.det_along]
  simp only [doubling,← Finset.prod_filter,Finset.prod_const,nullity,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

include g

theorem preserved : (Z)ᵀ * majoranaMatrix U masslessTuning * Z =
    majoranaMatrix U masslessTuning := by
  have a := ModeProduct.bilinear D (actual_overlap_normal β U g) _
    PowerTrace.charge_unitary (actual_overlap_charge_bilinear β U g) doubling
  have y := ModeProduct.commute D (actual_overlap_normal β U g) doubling
  have e : D*Z = D := by rw [expand,mul_add,mul_one,kill,add_zero]
  rw [majoranaMatrix,massive_zero,← mul_assoc,a,mul_assoc charge,y.eq,e,mul_assoc,e]

theorem transformed {k : ℕ} (F : Fin k → Slot n → ℂ) :
    fieldWord U masslessTuning k (fun i => F i ᵥ* Z) =
      (2:ℂ)^(nullity U) * fieldWord U masslessTuning k F := by
  have a := RelativeWord.all_degrees (orderedMatrix (majoranaMatrix U masslessTuning))
    (orderedMatrix Z) (fun i j => F i ((slotOrder n).symm j))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,preserved β U g,determinant] at a
  refine Eq.trans ?_ a
  unfold fieldWord
  congr 1
  funext i l
  exact ((slotOrder n).symm.sum_comp (fun j => F i j * (Z) j ((slotOrder n).symm l))).symm

end

/-! The nonzero massless component must use exactly as many zero-height positions as there are zero modes. This is an equality on every assignment separately. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "P" => PairedCells.cell U id 0
local notation "Z" => cfc doubling (star (overlap U) * overlap U)
open PairedCells (cell component)
open HeightLabels (height)
variable (h : SharpVariation.separates U κ)

variable {k : ℕ}

def zeros (x : Fin k → ℝ) := (Finset.univ.filter (fun i => x i = 0)).card

theorem factors (x : Fin k → ℝ) :
    (∏ i, (doubling (x i):ℂ)) = (2:ℂ)^(zeros x) := by
  rw [← Complex.ofReal_prod]
  simp only [doubling,← Finset.prod_filter,Finset.prod_const,zeros,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

include h

theorem eigenvalue (c : ι) :
    cell U κ c * Z = (doubling (height U κ c):ℂ) • cell U κ c := by
  rw [PairedCells.diagonal,ModeProduct.evaluate,PowerTrace.mul,ModeProduct.scale]
  congr 1
  funext i
  by_cases a : κ (d i) = c
  · rw [if_pos a,one_mul,mul_one,HeightLabels.value U κ h c i a]
    simp only [doubling,Real.sqrt_eq_zero (ModeProduct.nonnegative D i)]
  rw [if_neg a,zero_mul,mul_zero]

include g

theorem saturated (F : Fin k → Slot n → ℂ) (f : Fin k → ι)
    (a : component U κ F f ≠ 0) : zeros (height U κ ∘ f) = nullity U := by
  have y := transformed β U g (fun i => F i ᵥ* cell U κ (f i))
  have t (i : Fin k) :
      (F i ᵥ* cell U κ (f i)) ᵥ* Z =
        (doubling (height U κ (f i)):ℂ) • (F i ᵥ* cell U κ (f i)) := by
    rw [vecMul_vecMul,eigenvalue U κ h,Matrix.vecMul_smul]
  simp only [t] at y
  have e : (∏ i, (doubling (height U κ (f i)):ℂ)) * component U κ F f =
      (2:ℂ)^(nullity U) * component U κ F f := by
    unfold component fieldWord
    rw [← PairedCells.scale]
    exact y
  have v := mul_right_cancel₀ a e
  change (∏ i, (doubling ((height U κ ∘ f) i):ℂ)) = _ at v
  rw [factors] at v
  apply (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using v

end

end
end XuGap.KernelOrder
#print axioms XuGap.KernelOrder.doubling
#print axioms XuGap.KernelOrder.expand
#print axioms XuGap.KernelOrder.kill
#print axioms XuGap.KernelOrder.determinant
#print axioms XuGap.KernelOrder.preserved
#print axioms XuGap.KernelOrder.transformed
#print axioms XuGap.KernelOrder.zeros
#print axioms XuGap.KernelOrder.factors
#print axioms XuGap.KernelOrder.eigenvalue
#print axioms XuGap.KernelOrder.saturated
