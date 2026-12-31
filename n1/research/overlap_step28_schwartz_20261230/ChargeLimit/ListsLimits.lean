import ChargeLimit.ListsDiagonal

/-! Replace real tolerances by one sequence approaching zero.
The reflected double keeps its one-sided bound and the order of
the separation, physical scale and regulator limits. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Feasibility
open Physical Ordered Reflection Reconstruction Coordinates
variable {B : TestFamily} {C : Choice} {u : ℕ → Box}

lemma tolerance {ε : ℝ} (h : 0 < ε) : ∃ r : ℕ, node r < ε :=
  ((node_tendsto.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h)).exists

def system (C : Choice) (u : ℕ → Box) := (sequence C.c u).full

lemma system_along (C : Choice) (u : ℕ → Box) (σ : ℕ → ℕ) :
    system C (u ∘ σ) = (system C u).along σ := rfl

lemma scale_iff : (∀ r, Demand.scale r ∈ achieved B C u) ↔ (system C u).Scaling := by
  constructor
  · intro h
    have hs (r : ℕ) : ∀ᶠ n in atTop, (u n).a < node r ∧
        (r:ℝ) ≤ ((u n).N:ℝ) * (u n).a ∧ (r:ℝ) ≤ (u n).β := h r
    refine ⟨C.cutoff,fun n => (u n).positive,?_,?_,?_,fun n => expand_graded (u n).grading⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε he
      obtain ⟨r,hr⟩ := tolerance he
      filter_upwards [hs r] with n hn
      change dist (u n).a 0 < ε
      rw [Real.dist_eq,sub_zero,abs_of_pos (u n).positive]
      exact hn.1.trans hr
    · refine tendsto_atTop.mpr fun b => ?_
      obtain ⟨r,hr⟩ := exists_nat_ge b
      exact (hs r).mono fun _ hn => hr.trans hn.2.1
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨r,hr⟩ := exists_nat_ge b
    exact (hs r).mono fun _ hn => hr.trans hn.2.2
  intro h r
  exact (h.spacing.eventually (gt_mem_nhds (node_pos r))).and
    ((h.period.eventually (eventually_ge_atTop (r:ℝ))).and
      (h.coupling.eventually (eventually_ge_atTop (r:ℝ))))

lemma reflection_iff : (∀ F r, Demand.reflection F r ∈ achieved B C u) ↔
    CountedReflection (system C u) := by
  constructor
  · intro h F hF ε he
    obtain ⟨r,hr⟩ := tolerance he
    have hs : ∀ᶠ m in atTop,
        -node r ≤ (F (raw (system C u) m)).re ∧ |(F (raw (system C u) m)).im| ≤ node r :=
      h ⟨F,hF⟩ r
    exact hs.mono fun _ hn => ⟨(neg_le_neg hr.le).trans hn.1,hn.2.trans hr.le⟩
  exact fun h F r => h F.val F.property _ (node_pos r)

def Compares (C : Choice) (L : Regulators) := Free.LatticeComparison L C.g C.r C.d

lemma compares_iff :
    ((∀ r, ∀ᶠ q in atTop, Demand.pair r q ∈ achieved B C u) ∧
     (∀ᶠ j in atTop, ∀ r, ∀ᶠ q in atTop, Demand.double j r q ∈ achieved B C u)) ↔
      Compares C (system C u) := by
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨C.pos,C.scale,?_,?_⟩
    · intro ε he
      obtain ⟨r,hr⟩ := tolerance he
      refine (h r).mono fun q hq => ?_
      change ∀ᶠ n in atTop, holds C (u n) (Demand.pair (B:=B) r q) at hq
      simp only [holds] at hq
      exact hq.mono fun _ hn => hn.trans hr.le
    filter_upwards [h'] with j hj
    intro ε he
    obtain ⟨r,hr⟩ := tolerance he
    refine (hj r).mono fun q hq => ?_
    change ∀ᶠ n in atTop, holds C (u n) (Demand.double (B:=B) j r q) at hq
    simp only [holds] at hq
    exact hq.mono fun _ hn => hn.trans (by gcongr)
  exact fun h => ⟨fun r => h.two _ (node_pos r),h.four.mono fun _ hj r => hj _ (node_pos r)⟩

end ChargeLimit.Feasibility
