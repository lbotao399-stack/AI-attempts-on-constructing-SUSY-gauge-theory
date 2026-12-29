import XuGap.OriginalU10FreeBumpMargin851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
variable (b:ContDiffBump actualFreeOddCenter) (a:ℝ)(ha:0<a) (z:Momentum)
/-- Literal Short §1 profile f((x-z)/a_q), with no inserted volume
factor. The original I_q field carries its own normalization. -/
def originalU10PhysicalBump851 (x:Momentum):ℂ:=
   (b.normed volume (a⁻¹ • (x-z)):ℂ)
theorem originalU10PhysicalBump_cont851:Continuous (originalU10PhysicalBump851 b a z):=by
  unfold originalU10PhysicalBump851
  exact Complex.continuous_ofReal.comp
    (b.continuous_normed.comp ((continuous_id.sub continuous_const).const_smul _))
include ha in
theorem originalU10PhysicalBump_compact851:HasCompactSupport (originalU10PhysicalBump851 b a z):=by
  let K:= (fun x:Momentum=>z+a•x) '' tsupport (b.normed volume)
  have hK:IsCompact K:=b.hasCompactSupport_normed.image
    (continuous_const.add (continuous_id.const_smul _))
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
  intro x hx
  let w:Momentum:=a⁻¹ • (x-z)
  have hw:w∈tsupport (b.normed volume):=subset_tsupport _ (by
    intro h
    exact hx (by simp [originalU10PhysicalBump851,w,h]))
  refine ⟨w,hw,?_⟩
  dsimp [w]
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,add_sub_cancel]
variable (δ:ℝ) (hm : ∀ x, b.normed volume x ≠ 0 → δ ≤ x 0 ∧ δ ≤ 1 - x 0)
 (hz:z 0=0)
include ha hm hz in
/-- Fixed free margin scales to actual original physical slab margin,
same boundary plane z_0=0 and actual ε_q=a_q. -/
theorem originalU10PhysicalBump_margin851 (x:Momentum)
    (hx:originalU10PhysicalBump851 b a z x≠0):
    a*δ≤x 0 ∧ a*δ≤a-x 0:=by
  let w:Momentum:=a⁻¹ • (x-z)
  have hw:b.normed volume w≠0:=by
    intro h
    exact hx (by simp [originalU10PhysicalBump851,w,h])
  have h:=hm w hw
  have he:a*w 0=x 0:=by
    simp [w,PiLp.smul_apply,PiLp.sub_apply,hz,←mul_assoc,ha.ne']
  constructor
  · exact (mul_le_mul_of_nonneg_left h.1 ha.le).trans_eq he
  · have hh:=mul_le_mul_of_nonneg_left h.2 ha.le
    rw [mul_sub,mul_one,he] at hh
    exact hh
#print axioms originalU10PhysicalBump_cont851
#print axioms originalU10PhysicalBump_compact851
#print axioms originalU10PhysicalBump_margin851
end
end XuGap.NativeSchwartz
