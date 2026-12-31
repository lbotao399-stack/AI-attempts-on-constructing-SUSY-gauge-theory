import ChargeLimit.IntrinsicTarget

/-! The canonical output agrees with every qualified reading in a
normalized sector. In particular it has a countable graph description. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → Data}

def Six.triple (a : Six) : ℂ × ℂ × ℝ := (a.z,a.y,a.w)

lemma Normalized.systems (h : Normalized B D) :
    (∃ i : Index B, (sample D i).good) ∧
    ∃ z y w, ∀ i : Index B, System (sample D i) z y w := by
  obtain ⟨T,⟨W,hi,⟨A⟩⟩,ha⟩ := (running_valid_iff B D).mp ((normalized_iff B D).mp h)
  obtain ⟨i,hg⟩ := sector_good W hi A B
  refine ⟨⟨i,(qualified_congr (ha 2)).mpr hg⟩,A.z,A.y,A.w,fun j => ?_⟩
  rw [same_sample (ha 2) (ha 3)]
  exact sector_system W hi A j

lemma Normalized.agree (h : Normalized B D) (i : Index B) (hi : (sample D i).good) :
    (sample D i).triple = (canonical B D).triple := by
  obtain ⟨he,z,y,w,hs⟩ := h.systems
  have ht (j : Index B) (hj : (sample D j).good) :
      (sample D j).triple = (Ordered.phase w*z,Ordered.phase w*y,‖w‖) := by
    rw [Six.triple,(hs j).decode_z hj,(hs j).decode_y hj,(hs j).norm hj]
  unfold canonical selected pick
  rw [dif_pos he]
  exact (ht i hi).trans (ht _ he.choose_spec).symm

end ChargeLimit.Intrinsic
