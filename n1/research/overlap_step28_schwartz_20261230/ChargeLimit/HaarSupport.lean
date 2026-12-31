import ChargeLimit.HaarWeight
import ChargeLimit.IndexWindow

/-! Exact support of the nonnegative Wilson marginal in the sense
of nonzero values. This also passes regularity and the mod-four
restriction to the reduced integral. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

theorem marginal_pos_iff {g : GaugeField (N*2) → ℝ} (hc : Continuous g)
    (hg : ∀ U, 0 ≤ g U) (X : Retained N) :
    0 < marginal g X ↔ ∃ U, retain U = X ∧ 0 < g U := by
  constructor
  · intro hp
    by_contra! hz
    have he (U : GaugeField (N*2)) : g (rebuild U X) = 0 :=
      le_antisymm (hz _ (retain_rebuild U X)) (hg _)
    simp [marginal,he] at hp
  rintro ⟨V,rfl,hV⟩
  have he : Continuous (fun U : GaugeField (N*2) => g (rebuild U (retain V))) :=
    section_cont (f:=rebuild (N:=N)) (rebuild_continuous N) hc (retain V)
  have hi := he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=gaugeMeasure (N*2))
  rw [marginal,integral_pos_iff_support_of_nonneg (fun _ => hg _) hi]
  refine Measure.measure_pos_of_mem_nhds (x:=V) _ ?_
  have hv : 0 < g (rebuild V (retain V)) := by rwa [rebuild_self]
  exact (he.continuousAt.eventually (lt_mem_nhds hv)).mono fun _ => ne_of_gt

variable {c : SU2 → ℝ} {β : ℝ} {X : Retained N}

theorem action_pos_iff (β : ℝ) (hc : IsCutoff c) (X : Retained N) :
    0 < actionWeight β c X ↔ ∃ U, retain U = X ∧ 0 < wilsonWeight β c U :=
  marginal_pos_iff (wilsonFamily N β hc).continuous (wilsonFamily N β hc).nonneg _

theorem regular (hc : IsCutoff c) (h : actionWeight β c X ≠ 0) : Paper.Regular X.1 := by
  obtain ⟨U,rfl,hU⟩ := (action_pos_iff β hc X).mp ((action_nonneg β hc X).lt_of_ne h.symm)
  exact (wilsonFamily N β hc).regular U hU.ne'

theorem window (hc : IsCutoff c) (hw : ChargeLimit.Finite.IndexWindow N c)
    (h : actionWeight β c X ≠ 0) : ∃ j : ℤ, latticeIndex (opposite N) X.1 = 4*j := by
  obtain ⟨U,rfl,hU⟩ := (action_pos_iff β hc X).mp ((action_nonneg β hc X).lt_of_ne h.symm)
  exact (hw β U hU.ne').2

end ChargeLimit.Haar
