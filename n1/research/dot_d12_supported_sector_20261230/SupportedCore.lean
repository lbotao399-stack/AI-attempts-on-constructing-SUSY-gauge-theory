import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.Compact

open Set MeasureTheory Filter
set_option linter.unusedSectionVars false
open scoped Topology
namespace DotD12

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The support of a positive restricted compact set is a nonempty compact
core of full original mass. Every neighborhood of every retained point
has positive mass *inside the original compact set*. -/
theorem supported_core (μ : Measure X) {K : Set X}
    (hK : IsCompact K) (hp : 0 < μ K) :
    let S := (μ.restrict K).support
    IsCompact S ∧ S ⊆ K ∧ μ S = μ K ∧ S.Nonempty ∧
      ∀ x ∈ S, ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ (U ∩ K) := by
  let ν := μ.restrict K
  change IsCompact ν.support ∧ ν.support ⊆ K ∧ μ ν.support = μ K ∧
    ν.support.Nonempty ∧ ∀ x ∈ ν.support, ∀ U : Set X,
      IsOpen U → x ∈ U → 0 < μ (U ∩ K)
  have hs : ν.support ⊆ K := by
    intro x hx
    have hx' := (Measure.support_restrict_subset (μ := μ) (s := K) hx).1
    simpa [hK.isClosed.closure_eq] using hx'
  have hc : IsClosed ν.support := Measure.isClosed_support
  have hm : ν ν.support = μ K := by
    have h := measure_add_measure_compl (μ := ν) hc.measurableSet
    rw [ν.measure_compl_support, add_zero] at h
    simpa [ν, Measure.restrict_apply_univ] using h
  have hm' : μ ν.support = μ K := by
    change μ.restrict K ν.support = μ K at hm
    rw [Measure.restrict_apply hc.measurableSet, Set.inter_eq_left.mpr hs] at hm
    exact hm
  have hn : ν.support.Nonempty := by
    apply ν.nonempty_support
    intro hz
    have hzero : ν Set.univ = 0 := by rw [hz]; simp
    have hz' : μ K = 0 := by simpa [ν, Measure.restrict_apply_univ] using hzero
    exact (ne_of_gt hp) hz'
  refine ⟨hK.of_isClosed_subset hc hs, hs, hm', hn, ?_⟩
  intro x hx U hU hxU
  have h := (Measure.mem_support_iff_forall (μ := ν) x).1 hx U (hU.mem_nhds hxU)
  change 0 < μ.restrict K U at h
  rwa [Measure.restrict_apply hU.measurableSet] at h

/-- A simultaneous conull countable family of sector properties has a witness.
The probability space excludes the vacuity of the zero measure. -/
theorem simultaneous_witness (μ : Measure X) [IsProbabilityMeasure μ]
    (P : ℕ → X → Prop) (h : ∀ n, ∀ᵐ x ∂μ, P n x) :
    ∃ x, ∀ n, P n x := by
  have h' : ∀ᵐ x ∂μ, ∀ n, P n x := ae_all_iff.2 h
  exact h'.exists


/-- Every neighborhood of a selected restricted-support point has positive
mass in the supported core itself, not merely in the original compact. -/
theorem core_local_mass (μ : Measure X) {K : Set X}
    (hK : IsCompact K) (hp : 0 < μ K) {x : X}
    (hx : x ∈ (μ.restrict K).support) {U : Set X} (hU : IsOpen U)
    (hxU : x ∈ U) : 0 < μ (U ∩ (μ.restrict K).support) := by
  let ν := μ.restrict K
  have hdata := supported_core μ hK hp
  have hs : ν.support ⊆ K := hdata.2.1
  have hc : IsClosed ν.support := Measure.isClosed_support
  have hpos := (Measure.mem_support_iff_forall (μ := ν) x).1 hx U (hU.mem_nhds hxU)
  have heq : (U ∩ ν.support : Set X) =ᵐ[ν] U := by
    filter_upwards [ν.support_mem_ae] with y hy
    apply propext
    change (y ∈ U ∧ y ∈ ν.support) ↔ y ∈ U
    exact ⟨And.left, fun h => ⟨h, hy⟩⟩
  have hn : 0 < ν (U ∩ ν.support) := (measure_congr heq).symm ▸ hpos
  change 0 < μ.restrict K (U ∩ ν.support) at hn
  rw [Measure.restrict_apply (hU.measurableSet.inter hc.measurableSet),
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans hs)] at hn
  exact hn

end DotD12

namespace DotD12Selection
open Set Filter
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

def minimize (f : Y → ℝ) (S : Set Y) : Set Y :=
  S ∩ ⋂ y : S, {x | f x ≤ f y}

theorem minimize_subset (f : Y → ℝ) (S : Set Y) : minimize f S ⊆ S :=
  inter_subset_left

theorem minimize_closed {f : Y → ℝ} {S : Set Y}
    (hS : IsClosed S) (hf : Continuous f) : IsClosed (minimize f S) := by
  apply hS.inter
  exact isClosed_iInter fun _ => isClosed_le hf continuous_const

theorem minimize_nonempty {f : Y → ℝ} {S : Set Y}
    (hS : IsCompact S) (hn : S.Nonempty) (hf : Continuous f) :
    (minimize f S).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hS.exists_isMinOn hn hf.continuousOn
  refine ⟨x, hx, mem_iInter.2 ?_⟩
  intro y
  exact hm y.property

def stages (S : Set Y) (f : ℕ → Y → ℝ) : ℕ → Set Y
  | 0 => S
  | n+1 => minimize (f n) (stages S f n)

theorem stages_regular (S : Set Y) (f : ℕ → Y → ℝ)
    (hS : IsCompact S) (hn : S.Nonempty) (hf : ∀ n, Continuous (f n)) :
    ∀ n, IsCompact (stages S f n) ∧ (stages S f n).Nonempty := by
  intro n
  induction n with
  | zero => exact ⟨hS, hn⟩
  | succ n ih =>
    exact ⟨ih.1.of_isClosed_subset (minimize_closed ih.1.isClosed (hf n))
       (minimize_subset (f n) (stages S f n)),
       minimize_nonempty ih.1 ih.2 (hf n)⟩

/-- Successive minimization of a separating enumeration on a nonempty
compact set yields exactly one point in the nested intersection. -/
theorem lex_unique (S : Set Y) (f : ℕ → Y → ℝ)
    (hS : IsCompact S) (hn : S.Nonempty) (hf : ∀ n, Continuous (f n))
    (hsep : ∀ x y : Y, (∀ n, f n x = f n y) → x = y) :
    ∃! x : Y, ∀ n, x ∈ stages S f n := by
  have hr := stages_regular S f hS hn hf
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (stages S f) (fun n => minimize_subset (f n) (stages S f n))
    (fun n => (hr n).2) hS (fun n => (hr n).1.isClosed)
  have hx' : ∀ n, x ∈ stages S f n := mem_iInter.1 hx
  refine ⟨x, hx', ?_⟩
  intro y hy
  apply hsep y x
  intro n
  have hxn : x ∈ minimize (f n) (stages S f n) := hx' (n+1)
  have hyn : y ∈ minimize (f n) (stages S f n) := hy (n+1)
  exact le_antisymm (mem_iInter.1 hyn.2 ⟨x, hx' n⟩)
    (mem_iInter.1 hxn.2 ⟨y, hy n⟩)

end DotD12Selection

#print axioms DotD12.supported_core
#print axioms DotD12.simultaneous_witness

#print axioms DotD12.core_local_mass
#print axioms DotD12Selection.lex_unique
