import ChargeLimit.DiagonalFrequency
import ChargeLimit.ProfileScale

/-! Exact scaling bridge from the separated Euclidean bilinear to
a Minkowski diagonal with one nonvarying Schwartz profile. Neither a
short-distance limit nor an interchange with such a limit is assumed. -/
noncomputable section
open Paper Filter FourierTransform
open scoped FourierTransform Topology
namespace ChargeLimit.Ordered
open Physical Tubes
variable {D : Data} {g : Test}

lemma WightmanData.diagonal_cut (p : WightmanData D) (h : Before g) (n : ℕ) :
    D.moment (cutWord pairLabels h.ordered.compact2 n) =
      D.momentum pairLabels (diagonalProduct (integralWave (node_pos n) h.compact)) := by
  rw [cut_pair h.ordered,← p.diagonal_transform]
  change D.moment (twoWord (waveTest n (reflect_compact h.compact)) (waveTest n h.compact)) = _
  rw [waveTest_reflect]
  rfl

theorem WightmanData.euclidean_diagonal (p : WightmanData D) (h : Before g)
    {r : ℝ} (hr : 0 < r) :
    D.euclideanPair (dilate r (reflect g)) (dilate r g) =
      D.moment (pairWord (dilate r h.boundaryTest)) := by
  let q := h.dilation hr
  let v := 𝓕⁻ (dilate r h.boundaryTest)
  have ht := ordered_limit p pair_factor q.ordered.compact2 q.ordered.ordered2
  have he : D.momentum pairLabels (diagonalProduct v) =
      D.moment (pairWord (dilate r h.boundaryTest)) := by
    rw [← p.diagonal_transform]
    unfold v
    rw [fourier_fourierInv_eq]
  rw [← he,← reflect_dilate hr]
  apply tendsto_nhds_unique ht
  have hc := ((D.momentum pairLabels).continuous.tendsto _).comp
    ((radial_limit (capProduct_zero 2) (diagonalProduct v)).comp node_tendsto)
  refine hc.congr fun n => ?_
  rw [p.diagonal_cut q]
  symm
  exact (p.restricted pairLabels).diagonal_radial _ (fun _ hξ => h.agreement (node_pos n) hr hξ)

end ChargeLimit.Ordered
