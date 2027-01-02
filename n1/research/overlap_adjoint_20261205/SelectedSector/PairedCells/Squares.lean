import PairedCells.Reflection

/-! Group the spectrum by any function of the Gram eigenvalue. Tied modes therefore stay together. -/
namespace XuGap.PairedCells
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)

def cell (c : ι) : Op n := cfc (fun x : ℝ => if κ x = c then (1:ℝ) else 0) L

local notation "V" => ModeProduct.frame (overlap U)
local notation "λ₀" => ModeProduct.spectrum (overlap U)

theorem diagonal (c : ι) :
    cell U κ c = PowerTrace.along V (fun i => if κ (λ₀ i) = c then 1 else 0) :=
  ModeProduct.evaluate _ _

theorem flip (σ : ι → ℝ) (c : ι) :
    cell U κ c * cfc (fun x => σ (κ x)) L = (σ c : ℂ) • cell U κ c := by
  rw [diagonal,ModeProduct.evaluate,PowerTrace.mul,ModeProduct.scale]
  congr 1
  funext i
  by_cases h : κ (λ₀ i) = c <;> simp [h]

theorem total [Fintype ι] : ∑ c, cell U κ c = 1 := by
  rw [← PowerTrace.one (ModeProduct.frame D)]
  simp only [diagonal,PowerTrace.along,← map_sum]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.sum_apply,apply_ite]
  simp [Matrix.sum_apply,Matrix.diagonal_apply_ne _ h]

theorem row [Fintype ι] (f : Slot n → ℂ) : ∑ c, f ᵥ* cell U κ c = f := by
  rw [← Matrix.vecMul_sum,total,vecMul_one]

theorem commute (c : ι) (h : gaugeDensity β U ≠ 0) : Commute (cell U κ c) D :=
  ModeProduct.commute D (actual_overlap_normal β U h) _

end

/-! The full word is the sum over unrestricted cell assignments. Any assignment supporting a nonzero word must pass every independent cell sign test. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)

variable {k : ℕ} (F : Fin k → Slot n → ℂ) (f : Fin k → ι)

def component : ℂ :=
  fieldWord U masslessTuning k (fun i => F i ᵥ* cell U κ (f i))

theorem expansion [Fintype ι] :
    fieldWord U masslessTuning k F = ∑ j : Fin k → ι, component U κ F j := by
  unfold component fieldWord
  have a := expand (orderedMatrix (majoranaMatrix U masslessTuning))
    (fun i c j => (F i ᵥ* cell U κ c) ((slotOrder n).symm j))
  refine Eq.trans ?_ a
  congr 1
  funext i j
  rw [← Finset.sum_apply]
  exact congrFun (row U κ (F i)).symm _

include g even in
theorem selection (y : component U κ F f ≠ 0) : paired f := by
  intro σ h
  have a := invariant β U g even (fun x => σ (κ x)) (fun x => h _)
    (fun i => F i ᵥ* cell U κ (f i))
  have e (i : Fin k) : (F i ᵥ* cell U κ (f i)) ᵥ* cfc (fun x => σ (κ x)) L =
      (σ (f i) : ℂ) • (F i ᵥ* cell U κ (f i)) := by
    rw [vecMul_vecMul,flip,Matrix.vecMul_smul]
  simp only [e] at a
  have b : (∏ i, (σ (f i) : ℂ)) * component U κ F f = component U κ F f := by
    unfold component fieldWord
    rw [← scale]
    exact a
  have c := mul_right_cancel₀ y (b.trans (one_mul _).symm)
  rw [← Complex.ofReal_prod,← Complex.ofReal_one] at c
  exact Complex.ofReal_injective c

end

/-! Pythagoras for arbitrary spectral cells in the actual row norm. The count of cells is unrestricted. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)

theorem self_adjoint (c : ι) : star (cell U κ c) = cell U κ c := by
  rw [diagonal]
  unfold PowerTrace.along
  rw [← map_star]
  congr 1
  ext i k
  by_cases e : i=k
  · subst k; simp
  simp [e,Ne.symm e]

theorem projector (c : ι) : cell U κ c * cell U κ c = cell U κ c := by
  rw [diagonal,PowerTrace.mul]
  congr 1
  funext i
  split <;> simp

omit [NeZero n] in
theorem square_norm (f : Slot n → ℂ) :
    length f ^ 2 = (f ⬝ᵥ star f).re := by
  rw [OrderedBound.length_sq,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.sq_norm]

theorem collapse (c : ι) (f : Slot n → ℂ) :
    length (f ᵥ* cell U κ c) ^ 2 = (f ᵥ* cell U κ c ⬝ᵥ star f).re := by
  rw [square_norm,star_vecMul,← Matrix.star_eq_conjTranspose,self_adjoint,
    dotProduct_mulVec,vecMul_vecMul,projector]

theorem parseval [Fintype ι] (f : Slot n → ℂ) :
    ∑ c, length (f ᵥ* cell U κ c) ^ 2 = length f ^ 2 := by
  simp only [collapse,← Complex.re_sum,← sum_dotProduct,row]
  exact (square_norm f).symm

theorem euclidean [Fintype ι] (f : Slot n → ℂ) :
    size (fun c => length (f ᵥ* cell U κ c)) = length f := by
  rw [size,parseval,Real.sqrt_sq (OrderedBound.positive _)]

end

end
end XuGap.PairedCells
#print axioms XuGap.PairedCells.cell
#print axioms XuGap.PairedCells.diagonal
#print axioms XuGap.PairedCells.flip
#print axioms XuGap.PairedCells.total
#print axioms XuGap.PairedCells.row
#print axioms XuGap.PairedCells.commute
#print axioms XuGap.PairedCells.component
#print axioms XuGap.PairedCells.expansion
#print axioms XuGap.PairedCells.selection
#print axioms XuGap.PairedCells.self_adjoint
#print axioms XuGap.PairedCells.projector
#print axioms XuGap.PairedCells.square_norm
#print axioms XuGap.PairedCells.collapse
#print axioms XuGap.PairedCells.parseval
#print axioms XuGap.PairedCells.euclidean
