import ChargeLimit.TrackLimits

/-! A criterion at two regulator indices with one common family
of rate and convergence tests for all labels and joint profiles. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}
variable {D : Data}

theorem OnCurve.ordered (h : OnCurve Z D σ) (hd : LocalLinear D)
    (hs : (Z.curve σ).full.Scaling) (hb : (Z.curve σ).full.Bounded) :
    OrderedCurve Z D σ := by
  let L := (Z.curve σ).full
  have hc : L.Converges := piece_convergence.mp ⟨hs,piece_bound_iff.mpr hb,
    fun {k} j n p hp => (h k j n ⟨p,hp⟩).cauchySeq⟩
  have he : SamePieces L.table D := by
    intro k j n p hp
    exact tendsto_nhds_unique (hc.limit j _ (local_order p.val)) (h k j n ⟨p,hp⟩)
  intro k j p hp
  have ha := (same_pieces_iff hc.localLinear hd).mp he k j p hp
  rw [← ha]
  exact tendsto_map'_iff.mpr (hc.limit j p hp)

lemma OnCurve.tail (h : OnCurve Z D σ) (m : ℕ) : OnCurve Z D (tail σ m) :=
  fun _ j n p => (h _ j n p).comp (tendsto_add_atTop_nat m)

lemma bounded_tail (h : (Z.curve σ).full.Bounded) (m : ℕ) :
    (Z.curve (tail σ m)).full.Bounded := by
  intro k j f hf
  obtain ⟨C,hC⟩ := h j f hf
  exact ⟨C,fun n => hC (n+m)⟩

theorem OnCurve.limits (h : OnCurve Z D σ) (hd : LocalLinear D)
    (hv : Valid Z σ) (hb : (Z.curve σ).full.Bounded) : OrderedCurve Z D σ := by
  obtain ⟨m,hm⟩ := hv
  have hu := (h.tail m).ordered hd hm (bounded_tail hb m)
  intro k j p hp
  apply tendsto_map'_iff.mpr
  exact (tendsto_add_atTop_iff_nat m).mp (hu.tendsto j p hp)

structure Compared (Z : Grid) (D : Data) : Prop where
  tight : Tight Z
  probes : Probes Z D nested

theorem compared_iff (hs : Z.Scaling) (hd : LocalLinear D) :
    Compared Z D ↔ Track (OrderedCurve Z D) := by
  constructor
  · intro h
    exact ((h.probes.tracked.both (valid hs)).both (track_iff.mpr h.tight)).mono
      (fun _ ht => ht.1.1.limits hd ht.1.2 ht.2)
  intro h
  exact ⟨track_iff.mp (h.mono fun _ ht => ht.bound),(limits_of_track h).probes⟩

theorem Compared.limits (h : Compared Z D) (hs : Z.Scaling) (hd : LocalLinear D) :
    Limits Z D nested := limits_of_track ((compared_iff hs hd).mp h)

theorem joint_iff (hs : Z.Scaling) (hd : LocalLinear D) :
    Compared Z D ↔ Uniform Z ∧ Limits Z D nested :=
  ⟨fun h => ⟨tight_iff.mp h.tight,h.limits hs hd⟩,
    fun h => ⟨tight_iff.mpr h.1,h.2.probes⟩⟩

end ChargeLimit.Heat.Mesh
