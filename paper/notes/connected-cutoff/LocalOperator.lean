import WordDensity
import ChargeCommutator

/-! Densely tested identities between *finite* field polynomials. No
assertion of Hilbert boundedness of a field or its closure is needed. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

/-- Formal adjoint on the common field domain, needed only at a finite radius. -/
def QuantumTheory.adjointOnDomain (T : QuantumTheory) (A : T.domain →ₗ[ℂ] T.domain) : Prop :=
  ∀ y : T.domain, ∃ z : T.domain, ∀ x : T.domain,
    ⟪(A x:T.H),(y:T.H)⟫_ℂ = ⟪(x:T.H),(z:T.H)⟫_ℂ

namespace QuantumTheory.adjointOnDomain
variable {A B : T.domain →ₗ[ℂ] T.domain}

theorem zero : T.adjointOnDomain 0 := fun _ => ⟨0,fun _ => by simp⟩

theorem adjoint_smul (hA : T.adjointOnDomain A) (z : ℂ) : T.adjointOnDomain (z • A) := by
  intro y
  obtain ⟨y',hy⟩ := hA y
  exact ⟨star z • y',fun x => by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,hy]
    rfl⟩

theorem sub (hA : T.adjointOnDomain A) (hB : T.adjointOnDomain B) : T.adjointOnDomain (A-B) := by
  intro y
  obtain ⟨y',hy⟩ := hA y
  obtain ⟨y'',hz⟩ := hB y
  exact ⟨y'-y'',fun x => by
    simp only [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_left,inner_sub_right,hy,hz]⟩

theorem comp (hA : T.adjointOnDomain A) (hB : T.adjointOnDomain B) :
    T.adjointOnDomain (A.comp B) := by
  intro y
  obtain ⟨y',hy⟩ := hA y
  obtain ⟨y'',hz⟩ := hB y'
  exact ⟨y'',fun x => (hy (B x)).trans (hz x)⟩

theorem sum {ι : Type*} [Fintype ι] {F : ι → T.domain →ₗ[ℂ] T.domain}
    (hf : ∀ i, T.adjointOnDomain (F i)) : T.adjointOnDomain (∑ i, F i) := by
  intro y
  choose z hz using fun i => hf i y
  exact ⟨∑ i, z i,fun x => by
    simp only [LinearMap.sum_apply,Submodule.coe_sum,sum_inner,inner_sum,hz]⟩

end QuantumTheory.adjointOnDomain

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem field_adjoint_on_domain (l : Field) (f : 𝓢(Space,ℂ)) :
    T.adjointOnDomain (T.field l f) := by
  intro y
  let g := chargeConjugateProfile f
  refine ⟨∑ m, conjugation l m • T.field m g y, fun x => ?_⟩
  rw [hw.adjoint l f g x y (chargeConjugateProfile_apply _)]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,inner_smul_right]

theorem bilinear_adjoint (u : Bool) (f g : 𝓢(Space,ℂ))
    (hg : ∀ x, g x = star (f x)) (ψ χ : T.domain) :
    ⟪(T.field (.bilinear (!u)) g ψ:T.H),(χ:T.H)⟫_ℂ =
      ⟪(ψ:T.H),(T.field (.bilinear u) f χ:T.H)⟫_ℂ := by
  rw [hw.adjoint _ g f ψ χ (fun x => by rw [hg,star_star])]
  rw [Finset.sum_eq_single (.bilinear u)]
  · cases u <;> simp [conjugation]
  · intro m _ hm
    cases m with
    | bilinear v => cases u <;> cases v <;> simp_all [conjugation]
    | strength i j k => simp [conjugation]
  · simp

theorem orthogonal_compact_words {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    {y : T.H} (h : ∀ v : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ v, HasCompactSupport p.2) →
      ⟪(T.word v Ω:T.H),y⟫_ℂ = 0) : y = 0 := by
  apply (hw.compact_word_dense hΩ).eq_of_inner_right ℂ
  rintro _ ⟨x,hx,rfl⟩
  rw [inner_zero_right]
  change ⟪(x:T.H),y⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    exact h v hv
  | zero => simp
  | add _ _ _ _ hx hy => simp only [Submodule.coe_add,inner_add_left,hx,hy,add_zero]
  | smul _ _ _ hx => simp only [Submodule.coe_smul_of_tower,inner_smul_left,hx,mul_zero]

theorem zero_on_compact_words {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    {A : T.domain →ₗ[ℂ] T.domain} (hA : T.adjointOnDomain A)
    (h : ∀ v w : List (Field × 𝓢(Space,ℂ)),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      ⟪(T.word v Ω:T.H),(A (T.word w Ω):T.H)⟫_ℂ = 0) : A = 0 := by
  have hz (w : List (Field × 𝓢(Space,ℂ))) (hw' : ∀ p ∈ w, HasCompactSupport p.2) :
      (A (T.word w Ω):T.H) = 0 := hw.orthogonal_compact_words hΩ (fun v hv => h v w hv hw')
  ext x
  apply hw.dense_domain.eq_of_inner_left ℂ
  intro y hy
  obtain ⟨z,hz'⟩ := hA ⟨y,hy⟩
  have he : (z:T.H) = 0 := hw.orthogonal_compact_words hΩ (fun v hv => by
    rw [← hz',hz v hv,inner_zero_left])
  change ⟪(A x:T.H),((⟨y,hy⟩:T.domain):T.H)⟫_ℂ = _
  rw [hz',he]
  simp

end IsWightman
end
end Paper
