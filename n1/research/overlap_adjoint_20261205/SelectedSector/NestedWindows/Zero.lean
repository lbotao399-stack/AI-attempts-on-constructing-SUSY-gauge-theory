import NestedWindows.Prefix

/-! At threshold zero only fields of exactly the requested nullity contribute. The sharp integrated constant is the reduced Pfaffian coefficient. -/
namespace XuGap.NestedWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open SpectralWindows (splitAt)
open PairedCells (cell)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (b : Fin k → ℝ) (m : Monotone b)
local notation "N" => slotCount n
local notation "D" => overlap U
local notation "G" => gaugeDensity β U
local notation "J" => Equiv.symm (slotOrder n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "V" => Matrix.submatrix (Subtype.val (ModeProduct.frame (overlap U))) (Equiv.symm (slotOrder n)) (Equiv.symm (slotOrder n))
local notation "W" => fieldWord U masslessTuning k
variable (lo : 2 ≤ n) (even : Even n) (hk : Even k)
local notation "Y" => Fin k → Slot n → ℂ
local notation "T" => MaximumWord.order U
open MeasurableMaximum (maxima)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (E : Set (Config n))
    (t : ℝ)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "M" => fun A : Config n => ModeProduct.density β A k

open KernelOrder (nullity)

theorem at_zero : (modes U 0).card = nullity U := by
  unfold modes KernelOrder.nullity
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h => (Real.sqrt_eq_zero (ModeProduct.nonnegative D _)).mp
      (le_antisymm h (Real.sqrt_nonneg _))
  intro h
  rw [h,Real.sqrt_zero]

theorem zero_window : U ∈ event n (fun _ : Fin k => 0) ↔ k ≤ nullity U := by
  rw [common,Set.mem_setOf_eq,at_zero]

include lo even in
theorem coefficient (j : ℕ) :
    density β U (fun _ : Fin (2*j) => 0) = KernelOrder.density β U j := by
  by_cases h : nullity U = 2*j
  · rw [density,Set.indicator_of_mem ((zero_window U).mpr h.ge),
      KernelOrder.reduced β U lo even j h,h]
  rw [KernelOrder.outside β U j h,density]
  by_cases y : 2*j ≤ nullity U
  · rw [Set.indicator_of_mem ((zero_window U).mpr y),ModeProduct.density,
      ModeProduct.vanish D (2*j) (show 2*j < nullity U by omega),mul_zero]
  exact Set.indicator_of_notMem (mt (zero_window U).mp y) _

include lo even ha hβ in
theorem kernel (j : ℕ) :
    maxima (n:=n) β a (project (fun _ : Fin (2*j) => 0)) Set.univ
      (a^j * KernelOrder.moment (n:=n) β j / Z) := by
  have h := maximum (n:=n) β (fun _ : Fin (2*j) => 0) monotone_const lo even
    (even_two_mul j) a ha hβ Set.univ
  rw [← total,Measure.restrict_univ,show 2*j/2=j by omega] at h
  simpa only [fun A : Config n => coefficient β A lo even j,KernelOrder.moment] using h

end
end XuGap.NestedWindows
#print axioms XuGap.NestedWindows.at_zero
#print axioms XuGap.NestedWindows.zero_window
#print axioms XuGap.NestedWindows.coefficient
#print axioms XuGap.NestedWindows.kernel
