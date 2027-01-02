import TargetLocalNoise.MaxWitness
import TargetLocalNoise.Moments


/-! The price of moving the density is only paid at positive order in the noise. The base mass can be controlled separately. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B K : Ω → ℝ}
variable {V : Ω → ℝ}
variable {I : Type*} [Fintype I] [Nonempty I] {G : I → Ω → ℝ}
variable {p q : ℕ} {m v R D : ℝ} [IsProbabilityMeasure μ]
def noiseCost (k p q : ℕ) (m v R D : ℝ) :=
  priceJoint R D * costMoment k (p+6*q) m v

def Growth (G : I → Ω → ℝ) (p q : ℕ) (R D : ℝ) (B V K : Ω → ℝ) (w : Ω) : Prop :=
  (∃ i, B w + V w ≤ R*(1+|G i w|)^p) ∧ (∃ j, K w ≤ D*(1+|G j w|)^q)

omit [IsProbabilityMeasure μ] in
theorem joint_measurable (hb : AEMeasurable B μ) (hv : AEMeasurable V μ)
    (hk : AEMeasurable K μ) : AEMeasurable (joint B V K) μ := by
  exact (hb.add hv).mul (hk.mul ((aemeasurable_const.add hk).pow_const 5))

theorem joint_price (g : Marginals μ G m v) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hb : AEMeasurable B μ) (he : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (hp : ∀ᵐ w ∂μ, 0 ≤ B w ∧ 0 ≤ V w ∧ 0 ≤ K w)
    (h : ∀ᵐ w ∂μ, Growth G p q R D B V K w) :
    Integrable (joint B V K) μ ∧
      (∫ w, joint B V K w ∂μ) ≤ noiseCost (Fintype.card I) p q m v R D := by
  unfold noiseCost
  refine polynomial (n:=p+6*q) (u:=joint B V K) (D:=priceJoint R D) g hm hv (joint_measurable hb he hk)
    (show 0 ≤ priceJoint R D by unfold priceJoint; positivity) ?_
  filter_upwards [h,hp] with w hw hw'
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hw
  exact combined (p:=p) (q:=q) (G:=G) (B:=B) (V:=V) (K:=K) (i:=i) (j:=j) (w:=w) hr hd hw'.1 hw'.2.1 hw'.2.2 hi hj

theorem base_price (g : Marginals μ G m v) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hr : 0 ≤ R) (hb : AEMeasurable B μ) (hp : ∀ᵐ w ∂μ, 0 ≤ B w ∧ 0 ≤ V w)
    (h : ∀ᵐ w ∂μ, Growth G p q R D B V K w) :
    Integrable B μ ∧ (∫ w, B w ∂μ) ≤ R * costMoment (Fintype.card I) p m v := by
  refine polynomial (n:=p) (u:=B) (D:=R) g hm hv hb hr ?_
  filter_upwards [h,hp] with w hw hw'
  obtain ⟨i,hi⟩ := hw.1
  exact ⟨i,hw'.1,(le_add_of_nonneg_right hw'.2).trans hi⟩

end
end TargetLocalNoise

#print axioms TargetLocalNoise.noiseCost
#print axioms TargetLocalNoise.Growth
#print axioms TargetLocalNoise.joint_measurable
#print axioms TargetLocalNoise.joint_price
#print axioms TargetLocalNoise.base_price
