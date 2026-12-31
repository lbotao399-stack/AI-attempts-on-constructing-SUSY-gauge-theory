import ChargeLimit.IntrinsicFiniteSix

/-! Enumeration and synchronization of all six-reading stencils.
The enumeration uses only the fixed countable test family. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}

lemma enumeration (B : TestFamily) : ∃ e : ℕ → Index B, Function.Surjective e := by
  obtain ⟨f,hf⟩ := B.dense_letters.nonempty
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hf
  let g := (⟨f,hn⟩ : ↥(B.atRadius n))
  let p : Slot B := (⟨0,.inl rfl⟩,⟨n,g,0,0,0⟩,0,0,0,0)
  haveI : Nonempty (Index B) := ⟨p,0,⟨n,g⟩⟩
  haveI := index_countable B
  exact exists_surjective_nat _

def library (B : TestFamily) : ℕ → Index B := (enumeration B).choose

theorem covers (B : TestFamily) : Function.Surjective (library B) :=
  (enumeration B).choose_spec

lemma contains_good (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    ∃ j, (sample L.table (library B j)).good := by
  obtain ⟨i,hi⟩ := good_exists h B
  obtain ⟨j,rfl⟩ := covers B i
  exact ⟨j,hi⟩

theorem Approximates.track {r : Stage → Six} {a : Six} (h : Approximates nested r a) :
    Track (fun σ => Approximates atTop (r ∘ σ) a) := by
  have ht := (Track.tendsto h.divS).both ((Track.tendsto h.divT).both
    ((Track.tendsto h.weight).both ((Track.tendsto h.energy).both
      ((Track.tendsto h.actS).both (Track.tendsto h.actT)))))
  exact ht.mono fun _ g => ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2⟩

theorem schedule (U : Patch 2) (V : Patch 3) (B : TestFamily) (hb : BoundedLimit L) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      ∀ i : Index B, Approximates atTop (finiteSix U V L i ∘ σ) (sample L.table i) := by
  haveI := index_countable B
  exact (Track.all fun i => (finite_six U V hb i).track).pick

end ChargeLimit.Intrinsic
