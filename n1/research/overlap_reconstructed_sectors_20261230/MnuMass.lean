import MnuClaim

/-!
# From recurring low failure probability to a small set of eventual failures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem rare_failures (fail : ℕ → Set X) {ε : ℝ≥0∞}
    (h : ∀ N, ∃ q ≥ N, μ (fail q) < ε) :
    μ {x | ∀ᶠ q in atTop, x ∈ fail q} ≤ ε := by
  let b (N : ℕ) := {x | ∀ q ≥ N, x ∈ fail q}
  have mo : Monotone b := fun _ _ w _ t n hn => t n (w.trans hn)
  have u : {x | ∀ᶠ q in atTop, x ∈ fail q} ⊆ ⋃ N, b N := by
    intro x hx
    obtain ⟨N,p⟩ := eventually_atTop.1 hx
    exact mem_iUnion.mpr ⟨N,p⟩
  apply (measure_mono u).trans
  rw [mo.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨q,w,t⟩ := h N
  exact (measure_mono (show b N ⊆ fail q from fun _ f => f q w)).trans t.le

theorem finite_cover [IsFiniteMeasure μ] {I : Type} [Countable I]
    (good : I → Set X) (m : ∀ i, MeasurableSet (good i))
    (h : ∀ᵐ x ∂μ, ∃ i, x ∈ good i) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ s : Finset I, μ {x | ¬ ∃ i ∈ s, x ∈ good i} < ε := by
  classical
  let b (s : Finset I) := {x | ¬ ∃ i ∈ s, x ∈ good i}
  have a : Antitone b := fun _ _ w _ t v =>
    t (by obtain ⟨i,h,g⟩ := v; exact ⟨i,w h,g⟩)
  have u : μ (⋂ s, b s) = 0 := by
    rw [← nonpos_iff_eq_zero]
    apply (measure_mono (show (⋂ s, b s) ⊆ {x | ¬ ∃ i, x ∈ good i} from ?_)).trans
    · exact (ae_iff.mp h).le
    intro x hx y
    obtain ⟨i,g⟩ := y
    exact (mem_iInter.mp hx {i}) ⟨i,Finset.mem_singleton_self i,g⟩
  have z (s : Finset I) : MeasurableSet (b s) := by
    rw [show b s = (⋃ i ∈ s, good i)ᶜ by ext x; simp [b]]
    exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => m i).compl
  rw [a.measure_iInter (fun s => (z s).nullMeasurableSet) ⟨∅,measure_ne_top _ _⟩] at u
  exact iInf_lt_iff.mp (u.trans_lt e)

#print axioms SourcedLimits.rare_failures
#print axioms SourcedLimits.finite_cover
end SourcedLimits
