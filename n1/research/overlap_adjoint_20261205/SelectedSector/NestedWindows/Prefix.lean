import NestedWindows.Ordered

/-! The trace counts the singular modes up to and including the given height. All prefix conditions are measurable on the original link space. -/
namespace XuGap.NestedWindows
noncomputable section
open scoped BigOperators

section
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
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

variable (t : ℝ)

theorem trace : (Matrix.trace (cell U (splitAt t) true)).re =
    ((modes U t).card : ℝ) := by
  rw [PairedCells.diagonal,PowerTrace.trace_along,modes,Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases y : Real.sqrt (d i) ≤ t <;> simp [splitAt,y]

theorem projection : Measurable (fun A : Config n => cell A (splitAt t) true) :=
  CellMeasure.matrix (splitAt t) (SpectralWindows.borel t) true

theorem entries (i : Fin k) (j l : Slot n) :
    Measurable (fun A => project b A i j l) := by
  have v : Continuous (fun M : Op n => M j l) :=
    continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) j l
  exact v.measurable.comp (projection (b i))

theorem measurable : MeasurableSet (event n b) := by
  have h : event n b =
      ⋂ i : Fin k, {A : Config n | (i.val:ℝ) <
        (Matrix.trace (cell A (splitAt (b i)) true)).re} := by
    ext A
    simp only [event,Set.mem_setOf_eq,Set.mem_iInter,trace,Nat.cast_lt]
  have v : Continuous (fun M : Op n => (Matrix.trace M).re) := by
    unfold Matrix.trace
    fun_prop
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (v.measurable.comp (projection (b i)))

theorem integrable : Integrable (fun A : Config n => density β A b) (linkMeasure n) :=
  (ModeProduct.integrable β k).indicator (measurable b)

theorem nonnegative : 0 ≤ density β U b :=
  Set.indicator_nonneg (fun A _ => ModeProduct.nonnegative_density β A k) U

theorem borel : Measurable (fun A : Config n => density β A b) :=
  (ModeProduct.borel β k).indicator (measurable b)

include lo even hk in
theorem realize :
    ∃ F : Config n → Fin k → Slot n → ℂ, (∀ i, BareBound.BoundedRow (fun A => F A i)) ∧
      ∀ A, (∀ i, length (F A i) ≤ 1) ∧ (∀ i, F A i ᵥ* project b A i = F A i) ∧
        (gaugeDensity β A : ℂ) * fieldWord A masslessTuning k (F A) = (density β A b : ℂ) :=
  MeasurableMaximum.realize β (project b) (entries b) _
    (Complex.continuous_ofReal.measurable.comp (borel β b))
    (fun A => point β A b lo even hk)

end

/-! On each event the exact sharp constant for nested gluino windows is the integrated leading product restricted to the rank conditions. -/
section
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

theorem common : event n (fun _ : Fin k => t) =
    {A : Config n | k ≤ (modes A t).card} := by
  ext A
  constructor
  · intro h
    by_cases y : k = 0
    · exact y ▸ Nat.zero_le _
    have e := h ⟨k-1,by omega⟩
    change k-1 < (modes A t).card at e
    change k ≤ (modes A t).card
    omega
  exact fun h i => i.isLt.trans_le h

theorem total :
    (∫ A in E, density β A b ∂law) =
      ∫ A in E ∩ event n b, M A ∂law := by
  unfold density
  rw [integral_indicator (measurable b),Measure.restrict_restrict (measurable b),Set.inter_comm]

include lo even ha hβ hk

include m in
theorem maximum :
    maxima β a (project b) E (a^(k/2) * (∫ A in E ∩ event n b, M A ∂law) / Z) := by
  rw [← total,← MeasurableMaximum.power a ha hk]
  exact MeasurableMaximum.greatest β lo even a ha hβ _ _
    (fun A => upper β A b m) (realize β b lo even hk)
    (fun A => nonnegative β A b) (integrable β b) E

theorem cutoff :
    maxima β a (project (fun _ : Fin k => t)) E
      (a^(k/2) * (∫ A in E ∩ {A | k ≤ (modes A t).card}, M A ∂law) / Z) := by
  rw [← common]
  exact maximum β _ monotone_const lo even hk a ha hβ E

theorem low :
    maxima (n:=n) β a (project (fun _ : Fin k => t)) Set.univ
      (a^(k/2) * (∫ A in {A | k ≤ (modes A t).card}, M A ∂law) / Z) := by
  simpa only [Set.univ_inter] using cutoff (n:=n) β lo even hk a ha hβ Set.univ t

end

/-! Only the first j tests are restricted. An unrestricted later position can use the entire spectrum, since the actual overlap is a contraction. -/
section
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

variable (j : ℕ) (u : j ≤ k) (v : t ≤ 1)

def initial (k j : ℕ) (t : ℝ) (i : Fin k) := if i.val < j then t else 1

theorem ordered_initial (h : t ≤ 1) : Monotone (initial k j t) := by
  intro l i p
  have a : l.val ≤ i.val := p
  unfold initial
  split_ifs <;> first | exact le_rfl | exact h | omega

theorem all_modes : modes U 1 = Finset.univ := by
  ext i
  have p := ModeProduct.interval D (ModeProduct.dirac U) i
  simp [modes,p]

theorem identity (i : Fin k) (h : j ≤ i.val) :
    project (initial k j t) U i = 1 := by
  rw [project,initial,if_neg h.not_gt,PairedCells.diagonal,
    ← PowerTrace.one (frame D)]
  refine congrArg (PowerTrace.along _) (funext fun l => if_pos ?_)
  have p := ModeProduct.interval D (ModeProduct.dirac U) l
  simp [splitAt,p]

include u in
theorem segment (r : k ≤ N) : U ∈ event n (initial k j t) ↔ j ≤ (modes U t).card := by
  constructor
  · intro h
    by_cases z : j=0
    · omega
    have a := h ⟨j-1,by omega⟩
    simp only [initial,if_pos (show j-1 < j by omega)] at a
    omega
  intro h i
  rw [initial]
  split
  · omega
  rw [all_modes,Finset.card_univ,Fintype.card_congr (slotOrder n),Fintype.card_fin]
  exact i.isLt.trans_le r

include u v lo even ha hβ hk in
theorem first :
    maxima (n:=n) β a (project (initial k j t)) Set.univ
      (a^(k/2) * (∫ A in {A | j ≤ (modes A t).card}, M A ∂law) / Z) := by
  have h := maximum (n:=n) β (initial k j t) (ordered_initial t j v) lo even hk a ha hβ Set.univ
  rw [Set.univ_inter] at h
  by_cases e : k ≤ N
  · have y : event n (initial k j t) = {A | j ≤ (modes A t).card} :=
      Set.ext fun A => segment A t j u e
    rwa [y] at h
  have z (A : Config n) : ModeProduct.density β A k = 0 := by
    rw [ModeProduct.density,MeasurableMaximum.excess A (lt_of_not_ge e),mul_zero]
  simpa only [z,integral_zero] using h

end

end
end XuGap.NestedWindows
#print axioms XuGap.NestedWindows.trace
#print axioms XuGap.NestedWindows.projection
#print axioms XuGap.NestedWindows.entries
#print axioms XuGap.NestedWindows.measurable
#print axioms XuGap.NestedWindows.integrable
#print axioms XuGap.NestedWindows.nonnegative
#print axioms XuGap.NestedWindows.borel
#print axioms XuGap.NestedWindows.realize
#print axioms XuGap.NestedWindows.common
#print axioms XuGap.NestedWindows.total
#print axioms XuGap.NestedWindows.maximum
#print axioms XuGap.NestedWindows.cutoff
#print axioms XuGap.NestedWindows.low
#print axioms XuGap.NestedWindows.initial
#print axioms XuGap.NestedWindows.ordered_initial
#print axioms XuGap.NestedWindows.all_modes
#print axioms XuGap.NestedWindows.identity
#print axioms XuGap.NestedWindows.segment
#print axioms XuGap.NestedWindows.first
