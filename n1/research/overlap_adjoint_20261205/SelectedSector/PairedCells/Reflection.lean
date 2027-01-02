import PairedCells.Count

/-! Two identities for the original normalized ordered coefficient. The sum runs over independent labels for the ordered positions, before cancellations. -/
namespace XuGap.PairedCells
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open OrderedBound (read sources pairs)
variable {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)

theorem scale (F : Fin k → Fin N → ℂ) (c : Fin k → ℂ) :
    orderedWord N k A (fun i j => c i * F i j) =
      (∏ i, c i) * orderedWord N k A F := by
  by_cases a : k ≤ N ∧ (N-k)%2 = 0
  · have e : k+((N-k)/2)*2=N := by omega
    rw [read e,read e,OrderedBound.sum,OrderedBound.sum,← mul_div_assoc,Finset.mul_sum]
    refine congrArg (fun x => x / OrderedBound.divisor ((N-k)/2)) ?_
    exact Finset.sum_congr rfl fun π _ => by
      rw [sources,sources,Finset.prod_mul_distrib]
      ring
  by_cases y : N = 0
  · have o : k ≠ 0 := by omega
    simp [orderedWord,y,o]
  simp [orderedWord,y,a]

theorem expand {ι : Type} [Fintype ι] (F : Fin k → ι → Fin N → ℂ) :
    orderedWord N k A (fun i j => ∑ c, F i c j) =
      ∑ f : Fin k → ι, orderedWord N k A (fun i => F i (f i)) := by
  by_cases a : k ≤ N ∧ (N-k)%2 = 0
  · have e : k+((N-k)/2)*2=N := by omega
    simp only [read e,OrderedBound.sum,← Finset.sum_div]
    rw [Finset.sum_comm (s:=Finset.univ (α:=Fin k → ι))]
    refine congrArg (fun x => x / OrderedBound.divisor ((N-k)/2)) ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [sources,Fintype.prod_sum,Finset.mul_sum,Finset.sum_mul]
  by_cases y : N = 0
  · have o : k ≠ 0 := by omega
    simp [orderedWord,y,o]
  simp [orderedWord,y,a]

end

/-! Changing the sign of arbitrary Gram eigenspaces preserves the charge orientation and the ordered massless word. The determinant follows from the unit-mass Pfaffian, even at massless singular fields. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable (ε : ℝ → ℝ) (a : ∀ x, ε x * ε x = 1)
local notation "T" => cfc ε (star (overlap U) * overlap U)

include a

theorem square : T * T = 1 := by
  rw [ModeProduct.evaluate,PowerTrace.mul,← PowerTrace.one (ModeProduct.frame D)]
  exact congrArg (PowerTrace.along _) (funext (fun _ => a _))

include g

theorem charge_form : (T)ᵀ * charge * T = charge := by
  have b := ModeProduct.bilinear D (actual_overlap_normal β U g) _
    PowerTrace.charge_unitary (actual_overlap_charge_bilinear β U g) ε
  rw [b,mul_assoc,square U ε a,mul_one]

theorem form : (T)ᵀ * majoranaMatrix U masslessTuning * T =
    majoranaMatrix U masslessTuning := by
  have b := ModeProduct.commute D (actual_overlap_normal β U g) ε
  rw [majoranaMatrix,massive_zero,← mul_assoc,mul_assoc,b.eq.symm,
    ← mul_assoc,charge_form β U g ε a]

include even

theorem oriented : (orderedMatrix T).det = 1 := by
  have y := pf_congr_even (slotCount_even n) (orderedMatrix charge) (orderedMatrix T)
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,charge_form β U g ε a,
    RelativeWord.orientation n even,mul_one] at y
  exact y.symm

theorem invariant {k : ℕ} (F : Fin k → Slot n → ℂ) :
    fieldWord U masslessTuning k (fun i => F i ᵥ* T) = fieldWord U masslessTuning k F := by
  have b := RelativeWord.all_degrees (orderedMatrix (majoranaMatrix U masslessTuning))
    (orderedMatrix T) (fun i j => F i ((slotOrder n).symm j))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,form β U g ε a,
    oriented β U g even ε a,one_mul] at b
  refine Eq.trans ?_ b
  unfold fieldWord
  congr 1
  funext i l
  exact ((slotOrder n).symm.sum_comp (fun j => F i j * (T) j ((slotOrder n).symm l))).symm

end

end
end XuGap.PairedCells
#print axioms XuGap.PairedCells.scale
#print axioms XuGap.PairedCells.expand
#print axioms XuGap.PairedCells.square
#print axioms XuGap.PairedCells.charge_form
#print axioms XuGap.PairedCells.form
#print axioms XuGap.PairedCells.oriented
#print axioms XuGap.PairedCells.invariant
