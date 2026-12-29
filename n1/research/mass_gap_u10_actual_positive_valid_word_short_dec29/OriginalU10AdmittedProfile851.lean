import XuGap.OriginalU10PhysicalValidChart851
import Mathlib.Analysis.Calculus.ContDiff.Operations
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate ContDiff
/-- Literal Euclidean time vector as a continuous real-linear map. -/
def originalU10TimeVectorCLM851:ℝ→L[ℝ]Momentum:=
  (show ℝ→ₗ[ℝ]Momentum from
    { toFun:=originalU10TimeVector851
      map_add':=originalU10TimeVector_add851
      map_smul':=by
        intro c t
        ext j
        simp only [originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        split <;> simp_all }).mkContinuous 1 (by
      intro t
      change ‖originalU10TimeVector851 t‖≤1*‖t‖
      simp [originalU10TimeVector851,EuclideanSpace.norm_single])
theorem originalU10TimeReflection_smooth851:
    ContDiff ℝ ∞ originalU10TimeReflection851:=by
  change ContDiff ℝ ∞ (fun x:Momentum=>x-originalU10TimeVectorCLM851 (2*x 0))
  have hproj:ContDiff ℝ ∞ (fun x:Momentum=>x 0):=
    (PiLp.proj (p:=2) (β:=fun _:Fin 4=>ℝ) (𝕜:=ℝ) (0:Fin 4)).contDiff
  exact contDiff_id.sub (originalU10TimeVectorCLM851.contDiff.comp (contDiff_const.mul hproj))

variable {ι:Type}
/-- Actual admissible original Euclidean profile: verified support
interval and smooth compact profile, never arbitrary metadata regarded
as an OS field. The reflected label may be negative-time, but valid
ordered raw states require lower bound positive. -/
def OriginalU10PhysicalLabel851.admitted (A:OriginalU10PhysicalLabel851 ι):Prop:=
  A.supportTime ∧ ContDiff ℝ ∞ A.profile ∧ HasCompactSupport A.profile

theorem originalU10PhysicalAdmitted_shift851 (A:OriginalU10PhysicalLabel851 ι)
    (h:A.admitted)(s:ℝ):(originalU10PhysicalLabelShift851 s A).admitted:=by
  refine ⟨originalU10PhysicalLabelShift_support851 A h.1 s,?_,?_⟩
  · exact h.2.1.comp (contDiff_id.sub contDiff_const)
  · let K:=(fun x:Momentum=>x+originalU10TimeVector851 s) '' tsupport A.profile
    have hK:IsCompact K:=h.2.2.image (continuous_id.add continuous_const)
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro x hx
    refine ⟨x-originalU10TimeVector851 s,subset_tsupport _ hx,?_⟩
    simp

theorem originalU10PhysicalAdmitted_reflect851 (c:ι→ι)(A:OriginalU10PhysicalLabel851 ι)
    (h:A.admitted):(originalU10PhysicalLabelReflect851 c A).admitted:=by
  refine ⟨originalU10PhysicalLabelReflect_support851 c A h.1,?_,?_⟩
  · exact Complex.conjCLE.contDiff.comp (h.2.1.comp originalU10TimeReflection_smooth851)
  · let K:=originalU10TimeReflection851 '' tsupport A.profile
    have hK:IsCompact K:=h.2.2.image originalU10TimeReflection_smooth851.continuous
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro x hx
    have hh:A.profile (originalU10TimeReflection851 x)≠0:=by
      intro hz;exact hx (by simp [originalU10PhysicalLabelReflect851,hz])
    exact ⟨originalU10TimeReflection851 x,subset_tsupport _ hh,originalU10TimeReflection_invol851 x⟩

abbrev OriginalU10AdmittedLabel851 (ι:Type):={A:OriginalU10PhysicalLabel851 ι // A.admitted}
def originalU10AdmittedShift851 (s:ℝ)(A:OriginalU10AdmittedLabel851 ι):OriginalU10AdmittedLabel851 ι:=
  ⟨originalU10PhysicalLabelShift851 s A.val,originalU10PhysicalAdmitted_shift851 A.val A.property s⟩
def originalU10AdmittedReflect851 (c:ι→ι)(A:OriginalU10AdmittedLabel851 ι):OriginalU10AdmittedLabel851 ι:=
  ⟨originalU10PhysicalLabelReflect851 c A.val,originalU10PhysicalAdmitted_reflect851 c A.val A.property⟩
variable (c:ι→ι)(hc:Function.Involutive c)
 (scale:ℕ→ℝ)(base:ℕ→OriginalU10AdmittedLabel851 ι)
def originalU10AdmittedNormAtom851 (q:ℕ)(z:OriginalU10ShortAtom851):OriginalU10AdmittedLabel851 ι:=
  originalU10AdmittedShift851 (z.shift*scale q)
    (if z.reflected then originalU10AdmittedReflect851 c (base q) else base q)
theorem originalU10AdmittedNormShift851 (q:ℕ)(T:ℝ)(z:OriginalU10ShortAtom851):
    originalU10AdmittedNormAtom851 c scale base q (originalU10ShortAtomShift851 T z)=
      originalU10AdmittedShift851 (T*scale q) (originalU10AdmittedNormAtom851 c scale base q z):=by
  apply Subtype.ext
  simpa only [originalU10AdmittedNormAtom851,originalU10AdmittedShift851,
    originalU10AdmittedReflect851,originalU10PhysicalNormAtom851,apply_ite] using
      originalU10PhysicalNormShift851 c scale (fun q=>(base q).val) q T z
include hc in
theorem originalU10AdmittedNormReflect851 (q:ℕ)(z:OriginalU10ShortAtom851):
    originalU10AdmittedReflect851 c (originalU10AdmittedNormAtom851 c scale base q z)=
      originalU10AdmittedNormAtom851 c scale base q (originalU10ShortAtomReflect851 z):=by
  apply Subtype.ext
  simpa only [originalU10AdmittedNormAtom851,originalU10AdmittedShift851,
    originalU10AdmittedReflect851,originalU10PhysicalNormAtom851,apply_ite] using
      originalU10PhysicalNormReflect851 c scale (fun q=>(base q).val) hc q z
#print axioms originalU10AdmittedNormShift851
#print axioms originalU10AdmittedNormReflect851
end
end XuGap.NativeSchwartz
