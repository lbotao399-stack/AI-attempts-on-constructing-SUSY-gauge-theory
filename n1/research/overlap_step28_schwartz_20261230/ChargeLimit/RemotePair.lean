import ChargeLimit.RemoteProfile

/-! A purely ordered measurement of the remote diagonal.
Both frequency arguments agree on neighborhoods, not just
pointwise on the cone. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered

def remotePair (D : Data) (g : Test) (n : ℕ) :=
  D.euclideanPair (reflect (retreat g n)) (retreat g n)

lemma unit_dilation (g : Test) : dilate 1 g = g := by
  ext x
  rw [dilate_apply one_pos,inv_one,one_smul]

theorem same_diagonal {F : Functional 2} (h : Restricted F) {u v : Test}
    (he : ∀ ξ, weakFuture ξ → ∀ᶠ p in 𝓝 ξ, u p = v p) :
    F (diagonalProduct u) = F (diagonalProduct v) := by
  apply h.congr
  intro ξ hξ
  have ha : Continuous (fun p : Bundle 2 => -p 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => X) 0).neg
  have hb : Continuous (fun p : Bundle 2 => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => X) 1
  obtain ⟨h0,h1⟩ := opposite_pair hξ
  filter_upwards [(ha.tendsto ξ).eventually (he _ h0),
    (hb.tendsto ξ).eventually (he _ h1)] with p hp hq
  rw [diagonalProduct_apply,diagonalProduct_apply,hp,hq]

end ChargeLimit.Tubes
namespace ChargeLimit.Ordered
open Tubes Physical
variable {D : Data} {g : Test}

theorem WightmanData.remote_pair (p : WightmanData D) (h : Before g) (n : ℕ) :
    remotePair D g n = D.moment (pairWord (𝓕 (remote n h.profile))) := by
  have he := p.euclidean_diagonal (h.retreat n) (r:=1) one_pos
  simp only [unit_dilation,Before.boundaryTest] at he
  rw [remotePair,he,p.diagonal_transform,p.diagonal_transform]
  exact same_diagonal (p.restricted _) (fun _ hc => h.retreat_near n hc)

end ChargeLimit.Ordered
