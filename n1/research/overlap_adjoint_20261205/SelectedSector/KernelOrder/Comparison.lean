import KernelOrder.Saturated

/-! The fixed-nullity sets are Borel. Only the first nonzero Pfaffian coefficient contributes to their reduced weights. At nullity zero the integrated weight is exactly the original partition. -/
namespace XuGap.KernelOrder
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    (j : ℕ)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "law" => linkMeasure n
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

def stratum (n : ℕ) [NeZero n] (j : ℕ) := {A : Config n | nullity A = 2*j}

def density := (stratum n j).indicator (fun A => MassPolynomial.density β A j) U

def moment := ∫ A : Config n, density β A j ∂law

theorem trace : (Matrix.trace P).re = (nullity U:ℝ) := by
  rw [PairedCells.diagonal,PowerTrace.trace_along,nullity]
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases y : ModeProduct.spectrum D i = 0 <;> simp [y]

theorem measurable : MeasurableSet (stratum n j) := by
  have h : Measurable (fun A : Config n => PairedCells.cell A id 0) :=
    CellMeasure.matrix id (fun _ => by simp) 0
  have e : Continuous (fun M : Op n => (Matrix.trace M).re) := by
    unfold Matrix.trace
    fun_prop
  have y : stratum n j = {A : Config n | (Matrix.trace (PairedCells.cell A id 0)).re =
      ((2*j:ℕ):ℝ)} := by
    ext A
    simp only [stratum,Set.mem_setOf_eq,trace,Nat.cast_inj]
  rw [y]
  exact measurableSet_eq_fun (e.measurable.comp h) measurable_const

theorem equal (e : nullity U = 2*j) : density β U j = MassPolynomial.density β U j :=
  Set.indicator_of_mem (show U ∈ stratum n j from e) _

theorem outside (e : nullity U ≠ 2*j) : density β U j = 0 :=
  Set.indicator_of_notMem (show U ∉ stratum n j from e) _

include lo even

theorem integrable : Integrable (fun A : Config n => density β A j) law :=
  (MassPolynomial.integrable β lo even j).indicator (measurable j)

theorem reduced (e : nullity U = 2*j) : density β U j = ModeProduct.density β U (nullity U) := by
  rw [equal β U j e,MassPolynomial.density,ModeProduct.density]
  by_cases g : gaugeDensity β U = 0
  · simp [g]
  have y := twice β U g lo even
  have u : j = orderAtZero U := by omega
  rw [u,first β U g lo even]

theorem base : density β U 0 = ModeProduct.density β U 0 := by
  by_cases h : nullity U = 2*0
  · rw [reduced β U lo even _ h,h]
  rw [outside β U 0 h,ModeProduct.density,ModeProduct.vanish D 0
    (show 0 < nullity U by omega),mul_zero]

theorem vacuum : moment (n:=n) β 0 = (denominator (n:=n) β masslessTuning).re := by
  simp only [moment,fun A : Config n => base β A lo even]
  exact ModeProduct.partition β lo even

end

/-! Equation insertions cannot occupy kernel slots. A nonvanishing component consumes its entire nullity among the unrestricted gluino positions. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open PairedCells (cell component)
open HeightLabels (height)
variable (h : SharpVariation.separates U κ)
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Fin k → Slot n → ℂ) (f : Fin k → ι)
local notation "Q" => HeightBalance.rows U a s F
local notation "X" => height U κ ∘ f
local notation "W" => component U κ Q f

include g h ha

theorem only_gluino (u : W ≠ 0) :
    Finset.univ.filter (fun i => X i = 0) ⊆ s := by
  intro i hi
  by_contra e
  have z : HeightBalance.balanced a s X 0 1 := by
    rw [HeightBalance.balanced,Finset.prod_eq_zero (Finset.mem_univ i)
      (show HeightBalance.above a s X i = 0 by
        rw [HeightBalance.above,if_neg e,(Finset.mem_filter.mp hi).2,Real.sqrt_zero]),
      mul_zero,zero_mul]
  have b := HeightBalance.assignment β U g κ h a ha s F f 0 le_rfl 1 z
  rw [one_mul,zero_mul,mul_zero] at b
  exact u (norm_le_zero_iff.mp b)

theorem capacity (u : W ≠ 0) : nullity U ≤ s.card := by
  rw [← saturated β U g κ h Q f u]
  exact Finset.card_le_card (only_gluino β U g κ h a ha s F f u)

end

/-! The fixed-nullity coefficient excludes all other mass insertion orders. Its reduced integral is bounded by the full coefficient, with equality at order zero. -/
section
open Matrix ActualFiniteSU2OverlapU01 MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    (j : ℕ)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "law" => linkMeasure n

include lo even

theorem nonnegative : 0 ≤ density β U j := by
  by_cases e : nullity U = 2*j
  · rw [equal β U j e]
    exact MassPolynomial.nonnegative β U lo even j
  rw [outside β U j e]

theorem dominated : density β U j ≤ MassPolynomial.density β U j := by
  by_cases e : nullity U = 2*j
  · exact (equal β U j e).le
  rw [outside β U j e]
  exact MassPolynomial.nonnegative β U lo even j

theorem moment_nonnegative : 0 ≤ moment (n:=n) β j :=
  integral_nonneg (fun A => nonnegative β A lo even j)

theorem upper : moment (n:=n) β j ≤ MassPolynomial.moment (n:=n) β j :=
  integral_mono (integrable β lo even j) (MassPolynomial.integrable β lo even j)
    (fun A => dominated β A lo even j)

theorem leading (e : nullity U = 2*j) :
    density β U j = ModeProduct.density β U (2*j) := by
  rw [reduced β U lo even j e,e]

end

end
end XuGap.KernelOrder
#print axioms XuGap.KernelOrder.stratum
#print axioms XuGap.KernelOrder.density
#print axioms XuGap.KernelOrder.moment
#print axioms XuGap.KernelOrder.trace
#print axioms XuGap.KernelOrder.measurable
#print axioms XuGap.KernelOrder.equal
#print axioms XuGap.KernelOrder.outside
#print axioms XuGap.KernelOrder.integrable
#print axioms XuGap.KernelOrder.reduced
#print axioms XuGap.KernelOrder.base
#print axioms XuGap.KernelOrder.vacuum
#print axioms XuGap.KernelOrder.only_gluino
#print axioms XuGap.KernelOrder.capacity
#print axioms XuGap.KernelOrder.nonnegative
#print axioms XuGap.KernelOrder.dominated
#print axioms XuGap.KernelOrder.moment_nonnegative
#print axioms XuGap.KernelOrder.upper
#print axioms XuGap.KernelOrder.leading
