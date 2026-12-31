import ChargeLimit.IntrinsicStencil

/-! Both ordered Euclidean tests and boundary words can be
approximated inside the same chosen patch. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}
open LatticeWard

lemma accessible_test (P : Patch k) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    (fun D : Data => D.get l f) ∈ accessible P := by
  obtain ⟨φ,hφ⟩ := wick_test l hf
  apply accessible_eq (accessible_momentum P l φ)
  intro D hd
  have hr := envelope_iff.mp hd l
  exact ((hr.ordered f hf).trans (hφ _ hr.cuts)).symm

theorem accessible_words (P : Patch k) : readings k ≤ accessible P := by
  apply Submodule.span_le.mpr
  rintro F ⟨u,_,rfl,rfl⟩
  let l := fun i => (u.get i).1
  let f := fun i => (u.get i).2
  apply accessible_eq (accessible_momentum P l (𝓕⁻ (productTest f)))
  intro D hd
  simpa only [l,f,tuple,Prod.mk.eta,List.ofFn_get] using
    ((envelope_iff.mp hd l).moment f).symm

lemma accessible_sum {ι : Type} [Fintype ι] (v : ι → Data → ℂ)
    (h : ∀ i, v i ∈ accessible P) : (fun D : Data => ∑ i, v i D) ∈ accessible P := by
  rw [show (fun D : Data => ∑ i, v i D) = ∑ i, v i from funext fun D =>
    (Finset.sum_apply _ _ _).symm]
  exact Submodule.sum_mem _ fun i _ => h i

theorem accessible_slot (P : Patch 2) (p : Slot B) (z y : ℂ) :
    (fun D : Data => p.read D z y) ∈ accessible P := by
  unfold Slot.read divergenceTest
  refine accessible_sum _ fun μ => accessible_sum _ fun d => ?_
  exact (accessible P).smul_mem (euclideanRows z y μ p.1.val d)
    (accessible_test P (append (LatticeWard.first p.label) d)
      (diff_supported p.ordered (axis (Fin.last 1) μ)))

end ChargeLimit.Intrinsic
