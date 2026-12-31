import ChargeLimit.PeriodResult

/-! Return to the original sequence. This includes uniform
vanishing on each compact set of distinct points and an
asymptotic cone comparison, even if the Gram matrix has
several limit points. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Table α}
variable {i u v : ℕ → ℕ} {E : ℕ → ℝ}

def Clusters (P : Setup D) (V : Series D α) (E : ℕ → ℝ) :=
  ∀ u : Run, ∃ v : Run, Certified P (V ∘ u.val ∘ v.val) (E ∘ u.val ∘ v.val)

structure Asymptotic (P : Setup D) (V : Series D α) : Prop where
  ward : ∀ n (l : α n) (K : Set (Tuple4 n)), IsCompact K → K ⊆ off n →
    TendstoUniformlyOn (fun k => (V k).ward n l) (fun _ => 0) atTop K
  mates : ∀ t, 0 < t → ∀ j x y,
    Tendsto (fun k => (V k).entry x (P.S t 0 (P.q.left j y)) -
      (V k).entry (P.q.right j x) (P.S t 0 y)) atTop (𝓝 0)
  steps : ∀ t, 0 < t → ∀ a, ‖a‖ ≤ t → ∀ x, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, wordNorm (V k).entry (P.S t a x - P.S t 0 x) <
      wordNorm (V k).entry (x - P.S t 0 x) + ε

namespace Clusters
variable (h : Clusters P V E)
include h

lemma extract : ∃ i : ℕ → ℕ, StrictMono i ∧ Certified P (V ∘ i) (E ∘ i) := by
  obtain ⟨i,hi⟩ := h ⟨id,strictMono_id⟩
  exact ⟨i.val,i.property,hi⟩

lemma eventually (R : ℕ → Prop) (hr : ∀ i : ℕ → ℕ, StrictMono i →
    ∀ G f, Result P (V ∘ i) (E ∘ i) G f → ∀ᶠ k in atTop, R (i k)) :
    ∀ᶠ k in atTop, R k := by
  by_contra hn
  obtain ⟨i,hi,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨j,G,f,hg⟩ := h ⟨i,hi⟩
  obtain ⟨k,hk⟩ := (hr (i ∘ j.val) (hi.comp j.property) G f hg).exists
  exact hb (j.val k) hk

theorem full : Asymptotic P V := by
  constructor
  · intro n l K hk ho
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    simp only [dist_zero_left]
    exact h.eventually _ fun i _ G f hr => hr.functions.vanishing hr.laws.ward l hk ho he
  · intro t ht j x y
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    refine h.eventually _ fun i _ G f hr => ?_
    have hu := (match_iff (hr.form x (P.S t 0 (P.q.left j y)))
      (hr.form (P.q.right j x) (P.S t 0 y))).mpr
        (hr.laws.reflected t ht j x (Submodule.mem_top) y (Submodule.mem_top))
    exact Metric.tendsto_nhds.mp hu ε he
  intro t ht a ha x ε he
  refine h.eventually _ fun i _ G f hr => ?_
  have hu := (hr.form.lengths (P.S t a x - P.S t 0 x)).sub (hr.form.lengths (x-P.S t 0 x))
  have he' := (sub_nonpos.mpr (hr.laws.words.test t ht a ha x)).trans_lt he
  filter_upwards [hu.eventually (gt_mem_nhds he')] with k hk
  exact sub_lt_iff_lt_add'.mp hk

end Clusters
end ChargeLimit.Heat.Period
