import ExactContacts.Sheets
import ExactContacts.Regions

/-!
# Distance modulo the period in lattice units

The distance is the sup norm on the unit torus. One and the same
positive radius represents a fixed fraction of the physical side
at every cutoff.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

def translations : Set (Fin 4 → ℝ) :=
  Set.range fun k : Fin 4 → ℤ => fun i => (k i : ℝ)

theorem translations_nonempty : translations.Nonempty :=
  ⟨_,Set.mem_range_self (0 : Fin 4 → ℤ)⟩

theorem translations_closed : IsClosed translations := by
  have e : translations = ⋂ i : Fin 4,
      (fun x : Fin 4 → ℝ => x i) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [translations,Set.mem_range,Set.mem_iInter,Set.mem_preimage]
    refine ⟨?_,?_⟩
    · rintro ⟨k,rfl⟩ i
      exact ⟨k i,rfl⟩
    intro h
    choose k u using h
    exact ⟨k,funext u⟩
  rw [e]
  exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (continuous_apply i)

theorem periodic_dist (x z : Fin 4 → ℝ) (e : z ∈ translations) :
    Metric.infDist (x+z) translations = Metric.infDist x translations := by
  obtain ⟨k,rfl⟩ := e
  apply le_antisymm
  · apply (Metric.le_infDist translations_nonempty).mpr
    rintro _ ⟨l,rfl⟩
    have a : (fun i => (l i : ℝ)) + (fun i => (k i : ℝ)) ∈ translations :=
      ⟨l+k,by ext; simp⟩
    exact (Metric.infDist_le_dist_of_mem a).trans_eq (dist_add_right _ _ _)
  apply (Metric.le_infDist translations_nonempty).mpr
  rintro _ ⟨l,rfl⟩
  have a : (fun i => (l i : ℝ)) - (fun i => (k i : ℝ)) ∈ translations :=
    ⟨l-k,by ext; simp⟩
  refine (Metric.infDist_le_dist_of_mem a).trans_eq ?_
  rw [← dist_add_right x _ (fun i => (k i : ℝ)),sub_add_cancel]

def separation (d : ℝ) (p : E4 × E4) :=
  Metric.infDist (chart d p.1 - chart d p.2) translations

theorem separation_continuous (d : ℝ) : Continuous (separation d) :=
  (Metric.continuous_infDist_pt _).comp
    (((chart_smooth d).continuous.comp continuous_fst).sub
      ((chart_smooth d).continuous.comp continuous_snd))

theorem apart_iff {d : ℝ} (p : 0 < d) (x y : E4) :
    Apart d x y ↔ 0 < separation d (x,y) := by
  classical
  unfold separation
  rw [lt_iff_le_and_ne,and_iff_right Metric.infDist_nonneg,ne_comm,Ne,
    ← translations_closed.mem_iff_infDist_zero translations_nonempty]
  constructor
  · rintro h ⟨k,a⟩
    obtain ⟨i,b⟩ := h (fun i => k (i-1))
    have v := congrFun a (i-1)
    change (k (i-1):ℝ) = x (i-1+1)/d - y (i-1+1)/d at v
    rw [sub_add_cancel,← sub_div] at v
    exact b (by rw [eq_div_iff p.ne'] at v; linarith)
  intro h k
  by_contra! a
  refine h ⟨fun i => k (i+1),?_⟩
  ext i
  simp only [Pi.sub_apply,chart,← sub_div,eq_div_iff p.ne']
  rw [a (i+1)]
  ring

theorem positive_radius {d : ℝ} (p : 0 < d) {K : Set (E4 × E4)}
    (c : IsCompact K) (s : K ⊆ interiorPairs d) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, r ≤ separation d z :=
  c.exists_forall_le' (separation_continuous d).continuousOn
    (fun z h => (apart_iff p z.1 z.2).mp (s h).2)

end ExactContacts.Marked
