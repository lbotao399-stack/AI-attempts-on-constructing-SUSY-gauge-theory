import ChargeLimit.Barycenter

/-! At a regular aggregate the probe decoder agrees with the
arithmetic mean on every bounded-length sector hierarchy. There is
no domination assumption on a family of holomorphic interpolants. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical GNS
variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
    {E : Data} {T : S → QuantumTheory} {n : ℕ}

theorem Regular.decode (h : Regular E) (hg : LocalMoments E.moment) (u : Input n) :
    u.Reconstruction E (E.moment u.word) := by
  let R := hilbert hg.fields.positive
  let A := R.theory hg.invariant E
  have hs (m : ℕ) : Recovers (u.grid E m) (endpoint (u.scale m))
      (E.smeared u.labels u.tests (node m)) := by
    have he : u.grid E m = fun i =>
        deform (E.extension u.labels) (packet u.tests) (node m) u.radius (node i) :=
      funext fun i => ((R.agrees hg.invariant E h n) _ _ (u.ordered m i)).trans
        (u.sample A m i)
    rw [he]
    exact read_deform (h.provides u.labels).1 (packet_smooth u.tests).continuous
      (packet_compact u.compact) (node_pos m) u.size
  have he : u.interior E = fun m => E.smeared u.labels u.tests (node m) :=
    funext fun m => (hs m).eq
  refine ⟨fun m => by rw [he]; exact hs m,?_⟩
  rw [he]
  exact (h.boundary u.labels u.tests).2.comp node_tendsto

variable (hm : WordMean P (fun s => (D s).moment) E.moment)
  (ht : Matches P D T) (hw : ∀ᵐ s ∂P, IsWightman (T s))
include hm ht hw

lemma Matches.value (w : Word) :
    MeanValue P (fun s => Moment.value (T s) (fun R => product R w)) (E.moment w) := by
  apply (hm w).congr _ rfl
  filter_upwards [ht,hw] with s ha W
  rw [moment_of_agrees W ha,Moment.value_eq (kin W)]
  rfl

theorem Matches.represents [IsProbabilityMeasure P] (hr : Regular E) (d : ℕ) :
    ∃ M, Moment.Represents P T d M ∧ Reads E d M := by
  have ha : Moment.Raw P T d := fun w _ _ => (ht.value hm hw w).integrable
  have hs : ∀ᵐ s ∂P, LocalMoments (D s).moment := by
    filter_upwards [ht,hw] with s he W
    have g := moment_axioms (numbers_of_sector W he)
    exact ⟨g.fields,g.invariant⟩
  obtain ⟨M,hM⟩ := ha.represents
  refine ⟨M,hM,?_⟩
  intro k hk u
  rw [hM.average (Moment.word u.compact_word (by rwa [Input.length])),
    (ht.value hm hw _).mean]
  exact hr.decode (hm.local_mean hs) u

theorem Matches.common [IsProbabilityMeasure P] (B : TestFamily) (hr : Regular E)
    (hi : ∀ᵐ s ∂P, Interacting (T s)) :
    Passes B (measurements B E) ↔ CommonWard P T := by
  obtain ⟨M,hM,hr'⟩ := ht.represents hm hw hr 6
  exact (passes_iff B hr').trans (B.common_fit_iff hM (hw.and hi))

end ChargeLimit.Ordered
