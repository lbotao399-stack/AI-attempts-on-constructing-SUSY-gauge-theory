import XuGap.TensorAxes
import XuGap.TensorSpectrum

/-!
# Reading copy labels from the two spin squares

The assertions are algebraic. No topology on the point fields and
no common bound on the spin of all fields are required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V] (B₀ : TensorBasis V)

theorem TensorBasis.central_basis (a : B₀.L.copy → ℂ) (i : B₀.L.indices) :
    B₀.central a (B₀.basis i) = a i.1 • B₀.basis i := by
  obtain ⟨k,i⟩ := i
  rw [← B₀.inject_unit,B₀.central_read]

theorem TensorBasis.central_coordinate (a : B₀.L.copy → ℂ)
    (v : V) (i : B₀.L.indices) :
    B₀.basis.repr (B₀.central a v) i = a i.1 * B₀.basis.repr v i := by
  suffices (B₀.basis.coord i).comp (B₀.central a) = a i.1 • B₀.basis.coord i from
    LinearMap.congr_fun this v
  apply B₀.basis.ext
  intro j
  rw [LinearMap.comp_apply,B₀.central_basis,map_smul,LinearMap.smul_apply,
    Basis.coord_apply,Basis.repr_self_apply]
  split
  · next e => rw [e]
  · simp

theorem TensorBasis.central_spectrum (a : B₀.L.copy → ℂ) : TensorSpectrum (B₀.central a) := by
  intro v
  let s := (B₀.basis.repr v).support
  let b := fun i => (B₀.basis.repr v) i • B₀.basis i
  let f := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s,fun i => a (f i).val.1,fun i => b (f i).val,?_,?_⟩
  · exact (B₀.decompose v).symm.trans ((Finset.sum_attach s b).symm.trans
      (f.sum_comp (fun i : s => b i.val)).symm)
  intro i
  unfold b
  rw [map_smul,B₀.central_basis,smul_comm]

theorem TensorBasis.left_zero {v : V} (h : B₀.leftSquare v = 0) (i : B₀.L.indices)
    (hi : i ∈ (B₀.basis.repr v).support) : B₀.L.undotted i.1 = 0 := by
  have a := B₀.central_coordinate (fun k => spinCasimir (B₀.L.undotted k)) v i
  rw [← leftSquare,h,map_zero,Finsupp.zero_apply] at a
  exact (spinCasimir_zero _).mp ((mul_eq_zero.mp a.symm).resolve_right
    (Finsupp.mem_support_iff.mp hi))

theorem TensorBasis.trivial_left {v : V} (h : B₀.leftSquare v = 0) :
    B₀.axis diagonalRate v = 0 := by
  rw [← B₀.decompose v,map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨k,j⟩ := i
  have a := B₀.left_zero h ⟨k,j⟩ hi
  have z (m n : ℕ) (he : m = 0) : diagonalRate.gen m n = 0 := by
    subst m
    exact slotCartan_zero n
  rw [map_smul,← B₀.inject_unit,B₀.axis_read,z _ _ a,LinearMap.zero_apply,map_zero,smul_zero]

#print axioms XuGap.TensorBasis.central_basis
#print axioms XuGap.TensorBasis.central_coordinate
#print axioms XuGap.TensorBasis.central_spectrum
#print axioms XuGap.TensorBasis.left_zero
#print axioms XuGap.TensorBasis.trivial_left

end XuGap
