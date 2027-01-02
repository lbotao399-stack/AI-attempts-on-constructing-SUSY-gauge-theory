import GroupedPaths.FiniteTable
import GroupedPaths.PathBudget

/-! The grouped numerical table is a limit over all finite sets of actual path occurrences. Each pair uses its own contraction series. No bound on the norm of an exterior-algebra change of basis is used. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]
open ActualWickTablePolynomial851 Filter Topology
variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)

variable {wo : ∀ i, O i → ℝ} {wp : ∀ i j, P i j → ℝ} {s b : ℝ}
    (ho : ∀ i p, ‖a i p‖ ≤ wo i p) (hp : ∀ i j p, ‖c i j p‖ ≤ wp i j p)
    (rows : Rows wo wp s b)

include ho rows in
theorem toOutput_summable (i : Fin n) (y : Out) : Summable (toOutput a target i y) := by
  have sm : Summable (wo i) :=
    summable_of_sum_le (fun p => (norm_nonneg _).trans (ho i p)) (rows.opn i)
  refine Summable.of_norm_bounded sm ?_
  intro p
  rw [toOutput]
  split
  · exact ho i p
  · rw [norm_zero]
    exact (norm_nonneg _).trans (ho i p)

include hp rows in
theorem pair_summable (i j : Fin n) : Summable (c i j) := by
  have sm : Summable (fun q : Sigma (P i) => wp i q.1 q.2) :=
    summable_of_sum_le (fun q => (norm_nonneg _).trans (hp i q.1 q.2)) (rows.pair i)
  have inj : Function.Injective (fun x : P i j => (⟨j, x⟩ : Sigma (P i))) := by
    intro x y e
    simpa using e
  exact Summable.of_norm_bounded (sm.comp_injective inj) (hp i j)

variable [Fintype Out]

def completeRead (out : Finset Out) : ℂ :=
  actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
    (fun i y => ∑' p, toOutput a target i y p)
    (fun i j => (∑' p, c i j p)/(h : ℂ)^2) (List.finRange n) out

theorem table_tendsto {X : Type} {f : Filter X}
    (A : X → Fin n → Out → ℂ) (C : X → Fin n → Fin n → ℂ)
    {a' : Fin n → Out → ℂ} {c' : Fin n → Fin n → ℂ}
    (hA : Tendsto A f (𝓝 a')) (hC : Tendsto C f (𝓝 c')) (out : Finset Out) :
    Tendsto (fun x => actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
      (A x) (C x) (List.finRange n) out) f
      (𝓝 (actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
        a' c' (List.finRange n) out)) := by
  have cont := actualTableReadContinuous (fun _ : Fin n => (Finset.univ : Finset Out).toList)
    (fun z : (Fin n → Out → ℂ) × (Fin n → Fin n → ℂ) => z.1)
    (fun z => z.2) (List.finRange n) out (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
  have t := (cont.tendsto (a', c')).comp (hA.prodMk_nhds hC)
  exact t

include ho hp rows in
theorem finite_read_limit (out : Finset Out) :
    Tendsto (fun u : Finset (Σ i, SlotChoice (O := O) (P := P) i) =>
      ∑ d ∈ finiteRoster (openCut u) (pairCut u), generatedActualPayload a c target h out d)
      atTop (𝓝 (completeRead a c target h out)) := by
  let A := fun u : Finset (Σ i, SlotChoice (O := O) (P := P) i) =>
    fun i y => ∑ p ∈ openCut u i, toOutput a target i y p
  let C := fun u : Finset (Σ i, SlotChoice (O := O) (P := P) i) =>
    fun i j => (∑ p ∈ pairCut u i j, c i j p)/(h : ℂ)^2
  have hA : Tendsto A atTop (𝓝 (fun i y => ∑' p, toOutput a target i y p)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro y
    have t : Tendsto (fun v : Finset (O i) => ∑ p ∈ v, toOutput a target i y p)
        atTop (𝓝 (∑' p, toOutput a target i y p)) :=
      (toOutput_summable a target ho rows i y).hasSum
    exact t.comp (tendsto_finset_preimage_atTop_atTop (openIndex_injective i))
  have hC : Tendsto C atTop (𝓝 (fun i j => (∑' p, c i j p)/(h : ℂ)^2)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have t : Tendsto (fun v : Finset (P i j) => ∑ p ∈ v, c i j p)
        atTop (𝓝 (∑' p, c i j p)) := (pair_summable c hp rows i j).hasSum
    exact (t.div_const ((h : ℂ)^2)).comp
      (tendsto_finset_preimage_atTop_atTop (pairIndex_injective i j))
  have p := table_tendsto A C hA hC out
  refine p.congr ?_
  exact fun u => (finite_table a c target h (openCut u) (pairCut u) out).symm

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.toOutput_summable
#print axioms XuGap.GroupedPaths.pair_summable
#print axioms XuGap.GroupedPaths.completeRead
#print axioms XuGap.GroupedPaths.table_tendsto
#print axioms XuGap.GroupedPaths.finite_read_limit
