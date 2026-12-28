import XuGap.TensorPart

/-!
# The weight projection and charged intertwiners

The charge may shift the weight. The projection on its target
then changes by precisely the same factor.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {M : Module.End ℂ V} {a b c : ℂ} {x v w : V}

variable (d : TensorSpectrum M)

def TensorSpectrum.project (a : ℂ) : Module.End ℂ V where
  toFun v := (d.exists_part a v).choose
  map_add' _ _ := TensorPart.unique d (d.exists_part _ _).choose_spec
    ((d.exists_part _ _).choose_spec.add (d.exists_part _ _).choose_spec)
  map_smul' c _ := TensorPart.unique d (d.exists_part _ _).choose_spec
    ((d.exists_part _ _).choose_spec.scale c)

theorem TensorSpectrum.part (a : ℂ) (v : V) : TensorPart M a v (d.project a v) :=
  (d.exists_part _ _).choose_spec

theorem TensorSpectrum.project_eigen (h : M v = b • v) (a : ℂ) :
    d.project a v = if b = a then v else 0 :=
  TensorPart.unique d (d.part a v) (TensorPart.eigen a h)

theorem TensorSpectrum.fixes (h : M v = a • v) : d.project a v = v := by
  rw [d.project_eigen h,if_pos rfl]

theorem TensorSpectrum.twist (L : Module.End ℂ V) (h : ∀ v, L (M v) = c • M (L v))
    (hc : c ≠ 0) (a : ℂ) (v : V) :
    L (d.project (c*a) v) = d.project a (L v) := by
  apply TensorPart.unique d _ (d.part _ _)
  obtain ⟨e,x,k⟩ := d.part (c*a) v
  refine ⟨?_,c • L x,?_⟩
  · have u := congrArg L e
    rw [h,map_smul,mul_smul] at u
    exact (smul_eq_zero.mp (by rw [smul_sub,u,sub_self] :
      c • (M (L (d.project (c*a) v)) - a • L (d.project (c*a) v)) = 0)).resolve_left hc
      |> sub_eq_zero.mp
  conv_lhs => rw [k]
  rw [map_add,map_sub,h,map_smul,map_smul]
  module

theorem TensorSpectrum.commute (L : Module.End ℂ V) (h : ∀ v, L (M v) = M (L v))
    (a : ℂ) (v : V) :
    L (d.project a v) = d.project a (L v) := by
  simpa only [one_mul] using d.twist L (fun x => by rw [h,one_smul]) one_ne_zero a v

#print axioms XuGap.TensorSpectrum.part
#print axioms XuGap.TensorSpectrum.project_eigen
#print axioms XuGap.TensorSpectrum.fixes
#print axioms XuGap.TensorSpectrum.twist
#print axioms XuGap.TensorSpectrum.commute

end XuGap
