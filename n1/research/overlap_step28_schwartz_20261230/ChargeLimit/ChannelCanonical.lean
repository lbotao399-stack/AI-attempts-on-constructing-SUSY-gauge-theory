import ChargeLimit.ChannelCycle

/-! After Bianchi, exactly one derivative-curvature operator remains. The sign identifies the classical gluino equation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

theorem trim_classical (c : Bool) : trim (classical c) = -force c := by
  have h := (sum_cyclic c).trim
  rw [trim_add,(force_closed c).trim] at h
  exact eq_neg_of_add_eq_zero_left h

theorem trim_combine (c : Bool) (u v : ℂ) :
    trim (combine c u v) = (v-u) • force c := by
  rw [combine,trim_add,trim_scale,trim_scale,trim_classical,(force_closed c).trim,
    smul_neg,sub_smul]
  abel

def coefficient (c : Bool) (A : Kernel) := 2 * (right c A - left c A)

lemma coefficient_combine (c : Bool) (u v : ℂ) :
    coefficient c (combine c u v) = v-u := by
  rw [coefficient,convert,left_combo,right_combo]
  ring

lemma coefficient_force (c : Bool) (z : ℂ) :
    coefficient c (z • force c) = z := by
  have he := coefficient_combine c 0 z
  simpa only [combine,zero_smul,zero_add,sub_zero] using he

lemma reduction (h : Current c A) : trim A = coefficient c A • force c := by
  have ht := h.classify
  rw [inverse] at ht
  rw [← ht,trim_combine,coefficient_combine]

theorem canonical (h : Current c A) (hc : Closed A) :
    A = coefficient c A • force c := hc.trim.symm.trans (reduction h)

theorem Weak.unique (h : Weak c A) :
    ∃! z : ℂ, Equivalent A (z • force c) := by
  have hj (z : ℂ) : Current c (z • force c) :=
    (space c).smul_mem _ (force_current c)
  have hv := canonical (weak_iff.mp h).2 (trim_closed A)
  refine ⟨coefficient c (trim A),?_,?_⟩
  · dsimp only
    rw [quotient h.skew (hj _).skew,trim_scale,(force_closed c).trim]
    exact hv
  intro z hz
  rw [quotient h.skew (hj _).skew,trim_scale,(force_closed c).trim] at hz
  exact smul_left_injective ℂ (force_ne c) (hz.symm.trans hv)

end ChargeLimit.Channel
