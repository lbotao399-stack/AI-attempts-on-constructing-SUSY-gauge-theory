import XuGap.TensorSpectrum

/-!
# Extracting one weight as a linear map
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {M : Module.End ℂ V} {a b c : ℂ} {x v w : V}

theorem TensorPart.add (h : TensorPart M a v w) {v' w' : V} (k : TensorPart M a v' w') :
    TensorPart M a (v+v') (w+w') := by
  obtain ⟨e,x,hx⟩ := h
  obtain ⟨f,y,hy⟩ := k
  exact ⟨by rw [map_add,e,f,smul_add],x+y,by rw [hx,hy,map_add,smul_add]; abel⟩

theorem TensorPart.scale (h : TensorPart M a v w) (c : ℂ) :
    TensorPart M a (c • v) (c • w) := by
  obtain ⟨e,x,hx⟩ := h
  refine ⟨by rw [map_smul,e,smul_comm],c • x,?_⟩
  rw [hx,smul_add,smul_sub,map_smul,smul_comm c a]

theorem TensorPart.unique (d : TensorSpectrum M) (h : TensorPart M a v w)
    (k : TensorPart M a v x) : w = x := by
  obtain ⟨a₁,y,h₁⟩ := h
  obtain ⟨a₂,z,h₂⟩ := k
  apply sub_eq_zero.mp
  apply d.disjoint (x := z-y) (a := a)
  · rw [map_sub,a₁,a₂,smul_sub]
  rw [map_sub,smul_sub]
  linear_combination (norm := module) h₂ - h₁

theorem TensorPart.eigen (a : ℂ) (h : M v = b • v) :
    TensorPart M a v (if b = a then v else 0) := by
  split_ifs with e
  · exact ⟨e ▸ h,0,by simp⟩
  refine ⟨by simp,(b-a)⁻¹ • v,?_⟩
  rw [zero_add,map_smul,h,smul_comm a (b-a)⁻¹,← smul_sub,← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.mpr e)]

theorem TensorSpectrum.exists_part (d : TensorSpectrum M) (a : ℂ) (v : V) :
    ∃ w, TensorPart M a v w := by
  obtain ⟨n,l,y,rfl,k⟩ := d v
  suffices ∀ s : Finset (Fin n), ∃ w, TensorPart M a (∑ i ∈ s, y i) w from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w,hw⟩ := ih
    rw [Finset.sum_insert hi]
    exact ⟨_,(TensorPart.eigen a (k i)).add hw⟩

#print axioms XuGap.TensorPart.add
#print axioms XuGap.TensorPart.scale
#print axioms XuGap.TensorPart.unique
#print axioms XuGap.TensorPart.eigen
#print axioms XuGap.TensorSpectrum.exists_part

end XuGap
