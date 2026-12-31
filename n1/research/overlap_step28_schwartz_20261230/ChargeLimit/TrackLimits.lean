import ChargeLimit.TrackGrid

/-! Tail shifts discard only stages with an invalid spacing or
grading. They may depend on the schedule. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}
variable {D : Data}

def tail (σ : ℕ → Stage) (m n : ℕ) := σ (n+m)

def Valid (Z : Grid) (σ : ℕ → Stage) :=
  ∃ m, (Z.curve (tail σ m)).full.Scaling

theorem valid (h : Z.Scaling) : Track (Valid Z) := by
  have ht := (Track.tendsto h.spacing).both ((Track.tendsto h.length).both
    ((Track.tendsto h.coupling).both (Track.eventual h.good)))
  refine ht.mono ?_
  rintro σ ⟨ha,hp,hb,hv⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp hv
  have h₀ := tendsto_add_atTop_nat m
  exact ⟨m,h.cutoff,fun n => (hm _ (Nat.le_add_left m n)).1,ha.comp h₀,hp.comp h₀,
    hb.comp h₀,fun n => expand_graded (hm _ (Nat.le_add_left m n)).2⟩

def Probes (Z : Grid) (D : Data) (l : Filter Stage) : Prop :=
  ∀ k (j : Fin k → Paper.Field) n (p : ↥(chosen k n)),
    Tendsto (fun s => (finite Z s).get j p.val.val.val) l (𝓝 (D.get j p.val.val.val))

def OnCurve (Z : Grid) (D : Data) (σ : ℕ → Stage) : Prop :=
  ∀ k (j : Fin k → Paper.Field) n (p : ↥(chosen k n)),
    Tendsto ((Z.curve σ).full.correlation j p.val.val.val) atTop (𝓝 (D.get j p.val.val.val))

def Limits (Z : Grid) (D : Data) (l : Filter Stage) : Prop :=
  ∀ k (j : Fin k → Paper.Field) (p : 𝓢(Points k,ℂ)), TimeOrdered p →
    Tendsto (fun s => (finite Z s).get j p) l (𝓝 (D.get j p))

def OrderedCurve (Z : Grid) (D : Data) (σ : ℕ → Stage) :=
  Limits Z D (map σ atTop)

theorem Probes.tracked (h : Probes Z D nested) : Track (OnCurve Z D) := by
  letI (k n : ℕ) : Countable (chosen k n) := (chosen_countable k n).to_subtype
  exact Track.all fun k => Track.all fun j => Track.all fun n =>
    Track.all fun p => Track.tendsto (h k j n p)

theorem Limits.probes {l : Filter Stage} (h : Limits Z D l) : Probes Z D l :=
  fun k j _ p => h k j _ (local_order p.val.val)

theorem OrderedCurve.bound (h : OrderedCurve Z D σ) : (Z.curve σ).full.Bounded := by
  intro k j p hp
  obtain ⟨C,hC⟩ := (tendsto_map'_iff.mp (h _ j p hp)).cauchySeq.isBounded_range.exists_norm_le
  exact ⟨C,fun m => hC _ (mem_range_self m)⟩

lemma OrderedCurve.tendsto (h : OrderedCurve Z D σ) (j : Fin k → Paper.Field)
    (p : 𝓢(Points k,ℂ)) (hp : TimeOrdered p) :
    Tendsto ((Z.curve σ).full.correlation j p) atTop (𝓝 (D.get j p)) :=
  tendsto_map'_iff.mp (h _ j p hp)

theorem limits_of_track (h : Track (OrderedCurve Z D)) : Limits Z D nested := by
  intro k j p hp
  exact Track.tendsto_iff.mp (h.mono (fun _ hu => hu.tendsto j p hp))

end ChargeLimit.Heat.Mesh
