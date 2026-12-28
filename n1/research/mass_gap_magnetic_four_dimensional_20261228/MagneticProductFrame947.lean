import XuGap.MagneticGroundProjection947
import XuGap.MagneticLandauFiniteFubini947
namespace XuGap.MagneticProductFrame947
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace BigOperators
open XuGap.MagneticSectionHilbert947 XuGap.MagneticGroundProjection947
open XuGap.MagneticGroundFrame947 XuGap.MagneticLandauNormIdentity947

def normalizedSection (m:ℕ) (hm:0 < m) (r:Fin m) : sectionSpace m :=
  (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ) • groundSection m hm r

def φ (m:ℕ) (hm:0 < m) (r:Fin m) (z:Rect) : ℂ :=
  (normalizedSection m hm r).1 z

theorem normalizedSection_Lp (m:ℕ) (hm:0 < m) (r:Fin m) :
    magLinear m (normalizedSection m hm r)=groundUnit m hm r := by
  unfold normalizedSection groundUnit
  rw [map_smul]

theorem normalizedSection_integral_orth (m:ℕ) (hm:0 < m) (r q:Fin m) :
    ∫ z, star (φ m hm r z)*φ m hm q z ∂magMeasure=if r=q then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (groundUnit_orthonormal m hm)) r q
  rw [←normalizedSection_Lp,←normalizedSection_Lp,L2.inner_def] at h
  have he : (∫ z, ⟪(magLinear m (normalizedSection m hm r)) z,
      (magLinear m (normalizedSection m hm q)) z⟫_ℂ ∂magMeasure) =
        ∫ z, star (φ m hm r z)*φ m hm q z ∂magMeasure := by
    apply integral_congr_ae
    filter_upwards [(section_memLp m (normalizedSection m hm r)).coeFn_toLp,
      (section_memLp m (normalizedSection m hm q)).coeFn_toLp] with z hr hq
    change ⟪(toMag m (normalizedSection m hm r)) z,(toMag m (normalizedSection m hm q)) z⟫_ℂ=_
    unfold toMag
    rw [hr,hq,RCLike.inner_apply']
    rfl
  rw [←he,h]

/-- Actual product θ frame on four-dimensional fundamental Haar rectangle. -/
def tensorRow (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (z:Rect×Rect) : ℂ :=
  φ m hm p.1 z.1*φ n hn p.2 z.2

theorem tensorRow_memLp (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    MemLp (tensorRow m n hm hn p) 2 (magMeasure.prod magMeasure) := by
  have h1 := section_memLp m (normalizedSection m hm p.1)
  have h2 := section_memLp n (normalizedSection n hn p.2)
  have hc : Continuous (tensorRow m n hm hn p) :=
    ((normalizedSection m hm p.1).2.1.comp continuous_fst).mul
      ((normalizedSection n hn p.2).2.1.comp continuous_snd)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hi1 : Integrable (fun z=>‖φ m hm p.1 z‖^2) magMeasure := h1.integrable_norm_pow (by norm_num)
  have hi2 : Integrable (fun z=>‖φ n hn p.2 z‖^2) magMeasure := h2.integrable_norm_pow (by norm_num)
  simpa only [tensorRow,norm_mul,mul_pow] using hi1.mul_prod hi2

def tensorVector (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    Lp ℂ 2 (magMeasure.prod magMeasure) :=
  (tensorRow_memLp m n hm hn p).toLp (tensorRow m n hm hn p)

/-- Ground frame orthonormality on the actual 4D Haar measure is the
finite product of independently calibrated two-plane physical overlaps. -/
theorem tensorFrame_orthonormal (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Orthonormal ℂ (tensorVector m n hm hn) := by
  letI : SFinite magMeasure := by unfold magMeasure; infer_instance
  rw [orthonormal_iff_ite]
  intro p q
  rw [L2.inner_def]
  have he : (∫ z, ⟪tensorVector m n hm hn p z,tensorVector m n hm hn q z⟫_ℂ ∂(magMeasure.prod magMeasure)) =
    ∫ z, (star (φ m hm p.1 z.1)*φ m hm q.1 z.1)*
      (star (φ n hn p.2 z.2)*φ n hn q.2 z.2) ∂(magMeasure.prod magMeasure) := by
    apply integral_congr_ae
    filter_upwards [(tensorRow_memLp m n hm hn p).coeFn_toLp,
      (tensorRow_memLp m n hm hn q).coeFn_toLp] with z hp hq
    unfold tensorVector
    rw [hp,hq,RCLike.inner_apply']
    unfold tensorRow
    change star (φ m hm p.1 z.1*φ n hn p.2 z.2)*(φ m hm q.1 z.1*φ n hn q.2 z.2)=_
    rw [star_mul]
    ring
  rw [he]
  rw [integral_prod_mul (fun z:Rect=>star (φ m hm p.1 z)*φ m hm q.1 z) (fun z:Rect=>star (φ n hn p.2 z)*φ n hn q.2 z),normalizedSection_integral_orth,normalizedSection_integral_orth]
  by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;> simp [h1,h2,Prod.ext_iff]

/-- The four-dimensional positive-flux scalar ground product span has
complex rank exactly m*n, since its actual Haar frame is orthonormal. -/
theorem tensorFrame_finrank (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (tensorVector m n hm hn)))=m*n := by
  rw [finrank_span_eq_card (tensorFrame_orthonormal m n hm hn).linearIndependent]
  simp

end
end XuGap.MagneticProductFrame947
#print axioms XuGap.MagneticProductFrame947.normalizedSection_Lp
#print axioms XuGap.MagneticProductFrame947.normalizedSection_integral_orth
#print axioms XuGap.MagneticProductFrame947.tensorRow_memLp
#print axioms XuGap.MagneticProductFrame947.tensorFrame_orthonormal
#print axioms XuGap.MagneticProductFrame947.tensorFrame_finrank
