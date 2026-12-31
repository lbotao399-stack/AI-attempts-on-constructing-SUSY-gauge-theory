import ChargeLimit.TotalFrequency
import ChargeLimit.OrderedGraph

/-! A common Euclidean time translation at an arbitrary point
of the tube. The multiplier condition at zero total frequency
excludes normal derivatives. -/
noncomputable section
open Paper Filter Complex
open scoped Topology Real SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered Reconstruction
variable {k : ℕ} {F : Functional k} {z w : ComplexPoints k}

lemma common_exponent (t : ℝ) (he : ∀ i μ, w i μ = z i μ - if μ = 3 then t * I else 0)
    (ξ : Bundle k) : exponent k w ξ = 2*π*t*tailSum k 0 ξ 3 + exponent k z ξ := by
  have hc : tailSum k 0 ξ 3 = ∑ j, ξ j 3 := by
    change clock (tailSum k 0 ξ) = _
    simp only [tailSum_apply,Nat.zero_le,if_true,map_sum]
    rfl
  rw [exponent_apply,exponent_apply,hc,ofReal_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [he,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  ring_nf
  simp [I_sq]

theorem Restricted.common (h : Restricted F) (hz : z ∈ tube k) (hw : w ∈ tube k)
    (t : ℝ) (he : ∀ i μ, w i μ = z i μ - if μ = 3 then t * I else 0) :
    continuation F w = continuation F z := by
  let g := cutWave one_pos (tick t)
  have hg (p : X) : g p = cap p * exp (2*π*t*p 3) := by
    simp [g,cutWave_apply,phase_split,mul_assoc]
  have h0 : g 0 = 1 := by simp [hg,cap_zero]
  obtain ⟨φ,hφ⟩ := fits_exists hz
  rw [h.value hz hφ,← one_mul (F φ),← h0,← h.total]
  apply h.value hw
  intro ξ hξ
  have ht := (tailSum k 0).continuous.tendsto ξ
  rw [total_zero hξ] at ht
  filter_upwards [ht.eventually cap_near,hφ ξ hξ] with p hp hp'
  rw [mult_apply,hg,hp,one_mul,hp',common_exponent t he,exp_add]

theorem stationary {D : Data} (h : Envelope D) (l : Fin k → Paper.Field)
    (hz : z ∈ tube k) (hw : w ∈ tube k) (t : ℝ)
    (he : ∀ i μ, w i μ = z i μ - if μ = 3 then t * I else 0) :
    D.extension l w = D.extension l z := by
  have hF := h.realizes l
  rw [hF.provides.eq hw,hF.provides.eq hz]
  exact hF.cuts.common hz hw t he

end ChargeLimit.Tubes
