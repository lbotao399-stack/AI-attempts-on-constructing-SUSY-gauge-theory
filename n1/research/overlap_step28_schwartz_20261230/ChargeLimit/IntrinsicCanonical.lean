import ChargeLimit.IntrinsicStable
import ChargeLimit.IntrinsicSignal

/-! The same signed limit, rephased by measured data alone. An
arbitrary selection among qualified indices is harmless. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

theorem recover (h : ChargedLaw L z y w Interacting) {i : Index B}
    (ha : (sample L.table i).good) :
    let a := sample L.table i
    a.det ≠ 0 ∧ 0 < a.w ∧ a.z ≠ 0 ∧ ChargedLaw L a.z a.y (a.w:ℂ) Interacting := by
  have hs := system h i
  refine ⟨hs.invertible ha,hs.pos ha,?_,?_⟩
  · rw [hs.decode_z ha]
    exact mul_ne_zero (left_ne_zero_of_mul ((phase_conj hs.nonzero).trans_ne one_ne_zero))
      (hs.leading ha)
  rw [hs.decode_z ha,hs.decode_y ha,hs.norm ha]
  exact rephase h

theorem independent (h : ChargedLaw L z y w Interacting) {C : TestFamily}
    {i : Index B} {j : Index C} (ha : (sample L.table i).good)
    (hb : (sample L.table j).good) :
    let a := sample L.table i
    let b := sample L.table j
    a.z = b.z ∧ a.y = b.y ∧ a.w = b.w := by
  have hi := system h i
  have hj := system h j
  exact ⟨(hi.decode_z ha).trans (hj.decode_z hb).symm,
    (hi.decode_y ha).trans (hj.decode_y hb).symm,(hi.norm ha).trans (hj.norm hb).symm⟩

theorem qualified_congr {i : Index B} (he : Agrees D E 2) :
    (sample D i).good ↔ (sample E i).good := by
  change i.1.read D 0 1 ≠ 0 ∧ i.2.weight D ≠ 0 ↔ i.1.read E 0 1 ≠ 0 ∧ i.2.weight E ≠ 0
  unfold Channel.weight weight2
  rw [i.1.agrees he,same_reading (finite_reading _) he]

def pick {ι : Type} (q : ι → Prop) : Option ι := by
  classical
  exact if h : ∃ i, q i then some h.choose else none

def selected (B : TestFamily) (D : Data) :=
  pick (fun i : Index B => (sample D i).good)

lemma select_congr (B : TestFamily) (he : Agrees D E 2) : selected B D = selected B E :=
  congrArg pick (funext fun _ => propext (qualified_congr he))

lemma select_good (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    ∃ i : Index B, selected B L.table = some i ∧ (sample L.table i).good := by
  have he := good_exists h B
  unfold selected pick
  rw [dif_pos he]
  exact ⟨_,rfl,he.choose_spec⟩

def canonical (B : TestFamily) (D : Data) : Six :=
  ((selected B D).map (sample D)).getD ⟨0,0,0,0,0,0⟩

lemma canonical_congr (B : TestFamily) (he : Agrees D E 2) (hh : Agrees D E 3) :
    canonical B D = canonical B E := by
  rw [canonical,canonical,select_congr B he,show sample D (B:=B) = sample E from
    funext (same_sample he hh)]

theorem canonical_law (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    let a := canonical B L.table
    a.good ∧ a.det ≠ 0 ∧ 0 < a.w ∧ a.z ≠ 0 ∧ ChargedLaw L a.z a.y (a.w:ℂ) Interacting := by
  obtain ⟨i,he,hg⟩ := select_good h B
  unfold canonical
  rw [he]
  exact ⟨hg,recover h hg⟩

end ChargeLimit.Intrinsic
