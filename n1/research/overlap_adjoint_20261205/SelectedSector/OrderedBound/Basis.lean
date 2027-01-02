import OrderedBound.Trace

/-! The source rows and the paired bilinear form define one top alternating form. Its first slots carry the original ordered linear rows. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)
open ActualU2PfaffianCongruence (pairedMultilinear bilin_columns)
variable (T : Matrix (Fin N) (Fin N) ℂ)

def row (v : Fin N → ℂ) : (Fin N → ℂ) →ₗ[ℂ] ℂ where
  toFun x := v ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def factors : MultilinearMap ℂ (fun _ : Fin k => Fin N → ℂ) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap (fun i => row (f i))

def mixed : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ :=
  MultilinearMap.alternatization
    (((TensorProduct.lid ℂ ℂ).toLinearMap.compMultilinearMap
      ((factors f).domCoprod (pairedMultilinear r A.toBilin'))).domDomCongr (blocks h))

def cols (j i : Fin N) := T i j

def rotate (i : Fin k) := f i ᵥ* T

theorem columns :
    mixed h A f (cols T) = sum h (Tᵀ*A*T) (rotate f T) := by
  rw [mixed,MultilinearMap.alternatization_apply]
  unfold sum
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [MultilinearMap.domDomCongr_apply,LinearMap.compMultilinearMap_apply,
    MultilinearMap.domCoprod_apply,LinearEquiv.coe_coe,TensorProduct.lid_tmul,
    smul_eq_mul,Units.smul_def,zsmul_eq_mul]
  simp only [factors,MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,
    pairedMultilinear,MultilinearMap.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,row]
  rw [mul_assoc ((Perm.sign π : ℤ):ℂ) (sources _ _ _)]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) rfl ?_)
  refine Finset.prod_congr rfl fun j _ => ?_
  exact bilin_columns A T _ _

end

/-! A simultaneous basis change of all slots costs a single determinant. No skewness, invertibility or nonzero vacuum value is needed. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)
open ActualU2PfaffianCongruence (pairedMultilinear bilin_columns)
variable (T : Matrix (Fin N) (Fin N) ℂ)

theorem volume (B : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ) :
    B (cols T) = T.det * B (cols 1) := by
  let e := Pi.basisFun ℂ (Fin N)
  have t : e.toMatrix (cols T) = T := by
    ext i j
    change (Pi.basisFun ℂ (Fin N)).repr (cols T j) i = T i j
    simp [cols,Pi.basisFun_repr]
  have i : cols (1 : Matrix (Fin N) (Fin N) ℂ) = e := by
    funext j l
    simp [cols,e,one_apply,Pi.single_apply]
  have a := congrArg (fun (g : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ) => g (cols T))
    (AlternatingMap.eq_smul_basis_det e B)
  change B (cols T) = B e * e.det (cols T) at a
  rw [a,i]
  change B e * (e.toMatrix (cols T)).det = _
  rw [t,mul_comm]

theorem transformed :
    sum h (Tᵀ*A*T) (rotate f T) = T.det * sum h A f := by
  have e : rotate f 1 = f := by funext i; exact vecMul_one _
  rw [← columns,volume,columns,transpose_one,one_mul,mul_one,e]

include h in
theorem congruence :
    orderedWord N k (Tᵀ*A*T) (rotate f T) = T.det * orderedWord N k A f := by
  rw [read h,read h,transformed,mul_div_assoc]

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.row
#print axioms XuGap.OrderedBound.factors
#print axioms XuGap.OrderedBound.mixed
#print axioms XuGap.OrderedBound.cols
#print axioms XuGap.OrderedBound.rotate
#print axioms XuGap.OrderedBound.columns
#print axioms XuGap.OrderedBound.volume
#print axioms XuGap.OrderedBound.transformed
#print axioms XuGap.OrderedBound.congruence
