import ChargeLimit.ReflectionBound
import ChargeLimit.OnePoint

/-! The two-slot diagonal always samples opposite momenta on the
joint cone. Both factors need to match on neighborhoods, not merely
at those momenta. -/
noncomputable section
open Paper Filter FourierTransform Complex
open scoped Topology FourierTransform SchwartzMap ComplexConjugate
namespace ChargeLimit.Tubes
open Physical Ordered

lemma opposite_pair {ξ : Bundle 2} (hξ : ξ ∈ jointCone 2) :
    weakFuture (-ξ 0) ∧ weakFuture (ξ 1) := by
  have h0 := total_zero hξ
  rw [tailSum_apply,Fin.sum_univ_two] at h0
  simp only [Nat.zero_le,if_true] at h0
  have he : -ξ 0 = ξ 1 := (eq_neg_of_add_eq_zero_right h0).symm
  have h1 : tailSum 2 1 ξ = ξ 1 := by simp [tailSum_apply,Fin.sum_univ_two]
  have hq : weakFuture (tailSum 2 1 ξ) := (hξ 1).2
  rw [h1] at hq
  exact ⟨he.symm ▸ hq,hq⟩

def diagonalProduct (u : Test) : 𝓢(Bundle 2,ℂ) :=
  productTest (twoSlots (reversed u) u)

lemma diagonalProduct_apply (u : Test) (ξ : Bundle 2) :
    diagonalProduct u ξ = conj (u (-ξ 0)) * u (ξ 1) := by
  rw [diagonalProduct,product_apply,Fin.prod_univ_two]
  rfl

theorem Restricted.diagonal_radial {F : Functional 2} (h : Restricted F) (s : ℝ)
    {u v : Test} (he : ∀ ξ, weakFuture ξ → ∀ᶠ p in 𝓝 ξ, u p = cap (s • p) * v p) :
    F (diagonalProduct u) = F (radial (capProduct 2) (diagonalProduct v) s) := by
  apply h.congr
  intro ξ hξ
  have ha : Continuous (fun p : Bundle 2 => -p 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => X) 0).neg
  have hb : Continuous (fun p : Bundle 2 => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => X) 1
  obtain ⟨h0,h1⟩ := opposite_pair hξ
  filter_upwards [(ha.tendsto ξ).eventually (he _ h0),
    (hb.tendsto ξ).eventually (he _ h1)] with p hp hq
  rw [diagonalProduct_apply,radial_apply,diagonalProduct_apply,hp,hq,smul_neg,cap_neg,
    map_mul,starRingEnd_self_apply,capProduct,product_apply,Fin.prod_univ_two]
  simp only [PiLp.smul_apply]
  ring

end ChargeLimit.Tubes
namespace ChargeLimit.Ordered
open Tubes

theorem WightmanData.diagonal_transform {D : Data} (p : WightmanData D) (u : Test) :
    D.moment (pairWord (𝓕 u)) = D.momentum pairLabels (diagonalProduct u) := by
  rw [diagonalProduct,← p.transform]
  have he : pairWord (𝓕 u) = tuple pairLabels (fun j => 𝓕 (twoSlots (reversed u) u j)) := by
    simp only [tuple,List.ofFn_succ,List.ofFn_zero]
    change pairWord (𝓕 u) = [(.bilinear false,𝓕 (reversed u)),(.bilinear true,𝓕 u)]
    rw [reversed_fourier]
    rfl
  rw [he]

end ChargeLimit.Ordered
