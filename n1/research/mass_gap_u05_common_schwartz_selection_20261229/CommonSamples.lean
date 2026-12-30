import XuGap.CommonJet

/-!
# One sequence of probes approximates in every finite Schwartz seminorm

Use the range of the full jet map. This keeps the sample space
countable even when the order in a bound depends on the period.
-/

noncomputable section
open TopologicalSpace Topology Filter Set
namespace XuGap.CommonOS

theorem samples_in_range {X Y : Type*} [Nonempty X] [TopologicalSpace Y]
    [SecondCountableTopology Y] (v : X → Y) :
    ∃ u : ℕ → X, ∀ x, ∃ a : ℕ → ℕ,
      Tendsto (fun n => v (u (a n))) atTop (𝓝 (v x)) := by
  classical
  letI : Nonempty (range v) := ⟨⟨_,Classical.arbitrary X,rfl⟩⟩
  let d := denseSeq (range v)
  choose u hu using (fun i => (d i).property)
  refine ⟨u,fun x => ?_⟩
  let y : range v := ⟨_,x,rfl⟩
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (range v) y)
  choose a ha using hz
  refine ⟨a, (continuous_subtype_val.continuousAt.tendsto.comp ht).congr ?_⟩
  intro n
  change (z n : Y) = v (u (a n))
  rw [hu, ← ha]

def DenseInside (K : Set Point) (u : ℕ → Probe) : Prop :=
  (∀ i, tsupport (u i) ⊆ K) ∧
  ∀ f : Probe, tsupport f ⊆ K → ∀ s : Orders, ∀ ε : ℝ, 0 < ε →
    ∃ i, size s (f - u i) < ε

theorem eventually_smaller {E : Type} [SeminormedAddCommGroup E] {u : ℕ → E} {x : E}
    (h : Tendsto u atTop (𝓝 x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖x - u n‖ < ε := by
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
  rwa [← dist_eq_norm,dist_comm]

theorem sample (K : Set Point) (hk : IsCompact K) :
    ∃ u : ℕ → Probe, DenseInside K u := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  haveI (n : ℕ) : SecondCountableTopology (Jet n) := by
    letI := jet_finite n
    exact inferInstance
  let X := {f : Probe // tsupport f ⊆ K}
  letI : Nonempty X := ⟨⟨0,by simp [tsupport]⟩⟩
  obtain ⟨u,h⟩ := samples_in_range (fun f : X => view K f)
  refine ⟨fun i => u i, fun i => (u i).property, fun f hf s ε hε => ?_⟩
  obtain ⟨a,ha⟩ := h ⟨f,hf⟩
  have he : ∀ᶠ n in atTop, ∀ j ∈ s, ‖view K f j - view K (u (a n)) j‖ < ε := by
    rw [eventually_all_finset s]
    intro j _
    exact eventually_smaller (E := C(K, Jet j.2)) (x := view K f j)
      (u := fun n => view K (u (a n)) j) (ha.apply_nhds j) hε
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨a n,Seminorm.finset_sup_apply_lt hε ?_⟩
  exact fun j hj => (jet_control hf (u (a n)).property j).trans_lt (hn j hj)

#print axioms XuGap.CommonOS.samples_in_range
#print axioms XuGap.CommonOS.DenseInside
#print axioms XuGap.CommonOS.eventually_smaller
#print axioms XuGap.CommonOS.sample

end XuGap.CommonOS
