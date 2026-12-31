import ChargeLimit.IntrinsicDecode
import ChargeLimit.IntrinsicSignal

/-! Equality of the six qualified readings, possibly from different
test libraries on different theories, already determines the triple
up to one phase. No equivalence of representations is asserted. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}
variable {a b : Six} {C : TestFamily}

lemma System.phase (h : System a z y w) (g : System a u v t) (ha : a.good) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w := by
  let p := t / w
  have ht : t = p * w := (div_mul_cancel₀ _ h.nonzero).symm
  have hu : u = p * z := by
    apply mul_right_cancel₀ (h.invertible ha)
    rw [g.cramer_z,mul_assoc p,h.cramer_z,ht]
    ring
  have hv : v = p * y := by
    apply mul_right_cancel₀ (h.invertible ha)
    rw [g.cramer_y,mul_assoc p,h.cramer_y,ht]
    ring
  have he := (g.norm ha).symm.trans (h.norm ha)
  rw [ht,norm_mul] at he
  have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr h.nonzero) (he.trans (one_mul _).symm)
  exact ⟨p,⟨h1,hu,hv,ht⟩,fun _ hp => mul_right_cancel₀ h.nonzero (hp.2.2.2.symm.trans ht)⟩

theorem identify_six (h : ChargedLaw L z y w Interacting) (g : ChargedLaw K u v t Interacting)
    {i : Index B} {j : Index C} (ha : (sample L.table i).good)
    (he : sample L.table i = sample K.table j) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w :=
  (system h i).phase (he.symm ▸ system g j) ha

theorem identify (h : ChargedLaw L z y w Interacting) (g : ChargedLaw K u v t Interacting)
    (he : Agrees L.table K.table 2) (hh : Agrees L.table K.table 3) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨i,hi⟩ := good_exists h B
  exact identify_six h g hi (same_sample he hh i)

theorem law_z (h : ChargedLaw L z y w Interacting) : z ≠ 0 := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨i,hi⟩ := good_exists h B
  exact (system h i).leading hi

end ChargeLimit.Intrinsic
