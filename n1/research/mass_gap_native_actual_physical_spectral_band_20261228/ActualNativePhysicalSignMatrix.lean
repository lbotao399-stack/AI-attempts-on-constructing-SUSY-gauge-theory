import XuGap.ActualNativeColorMatrix
import XuGap.ActualNativePhysicalSignSize
import XuGap.ActualNativePhysicalSignWeightedDefect
import XuGap.ActualMagneticSignMatrix
namespace XuGap.ActualNativePhysicalSignMatrix
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeColorMatrix XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignWeightedDefect XuGap.ActualNativePhysicalSignSize XuGap.ActualNativePhysicalSignStar XuGap.ActualNativeQColor
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticSignMatrix XuGap.ActualNativeBandSignHaar

abbrev FullIndex (n:ℕ):=ActualNativeTorusWeight.Site n×CIndex

def flatten {n:ℕ} (B:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp):
    Matrix (FullIndex n) (FullIndex n) ℂ:=fun a b=>colorEntry (B a.1 b.1) a.2 b.2

theorem flatten_mul {n:ℕ} [NeZero n]
    (B C:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp):
    flatten (fun x y=>∑ z:ActualNativeTorusWeight.Site n,B x z*C z y)=flatten B*flatten C:=by
  ext a b
  simp only [flatten,colorEntry_sum,colorEntry_mul,Matrix.mul_apply,Fintype.sum_prod_type]

theorem flatten_one {n:ℕ} [NeZero n]:
    flatten (fun x y:ActualNativeTorusWeight.Site n=>if x=y then (1:COp) else 0)=1:=by
  ext a b
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  by_cases h:x=y
  · subst y
    simp [flatten,colorEntry_one,Matrix.one_apply]
  · simp [flatten,colorEntry,Matrix.one_apply,h]

theorem flatten_sub {n:ℕ}
    (B C:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp):
    flatten (fun x y=>B x y-C x y)=flatten B-flatten C:=by
  ext a b
  exact colorEntry_sub _ _ _ _

theorem flatten_hermitian {n:ℕ}
    (B:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp)
    (hB:∀ x y,star (B x y)=B y x):(flatten B).IsHermitian:=by
  change star (flatten B)=flatten B
  ext a b
  change star (colorEntry (B b.1 a.1) b.2 a.2)=colorEntry (B a.1 b.1) a.2 b.2
  rw [←colorEntry_star,hB]

def fullWeight (n:ℕ) [NeZero n] (a b:FullIndex n):ℝ:=torusWeight n nativeRate a.1 b.1

theorem flatten_row {n:ℕ} [NeZero n]
    (B:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp) (C:ℝ)
    (hB:∀ x,∑ y:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖B x y‖≤C)
    (a:FullIndex n):∑ b:FullIndex n,fullWeight n a b*‖flatten B a b‖≤12*C:=by
  rw [Fintype.sum_prod_type]
  calc
    _≤∑ y:ActualNativeTorusWeight.Site n,∑ j:CIndex,torusWeight n nativeRate a.1 y*‖B a.1 y‖:=by
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (colorEntry_norm _ _ _) (zero_le_one.trans (torusWeight_ge n nativeRate nativeRate_nonneg _ _))
    _=12*(∑ y:ActualNativeTorusWeight.Site n,torusWeight n nativeRate a.1 y*‖B a.1 y‖):=by
      simp [Fintype.card_prod,Finset.mul_sum,nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_left (hB a.1) (by norm_num)

theorem flatten_col {n:ℕ} [NeZero n]
    (B:ActualNativeTorusWeight.Site n → ActualNativeTorusWeight.Site n → COp) (C:ℝ)
    (hB:∀ y,∑ x:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖B x y‖≤C)
    (b:FullIndex n):∑ a:FullIndex n,fullWeight n a b*‖flatten B a b‖≤12*C:=by
  rw [Fintype.sum_prod_type]
  calc
    _≤∑ x:ActualNativeTorusWeight.Site n,∑ i:CIndex,torusWeight n nativeRate x b.1*‖B x b.1‖:=by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (colorEntry_norm _ _ _) (zero_le_one.trans (torusWeight_ge n nativeRate nativeRate_nonneg _ _))
    _=12*(∑ x:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x b.1*‖B x b.1‖):=by
      simp [Fintype.card_prod,Finset.mul_sum,nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_left (hB b.1) (by norm_num)

def actualSignMatrix (n:ℕ) [NeZero n] (k:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat):
    Matrix (FullIndex n) (FullIndex n) ℂ:=flatten (physicalSignKernel n k U)

theorem actualSignMatrix_hermitian (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a))):
    (actualSignMatrix n k U).IsHermitian:=flatten_hermitian _ (physicalSignKernel_star n k U hU hstar)

/-- Actual flattened finite spectral sign error, with fixed 12-dimensional
spin-color entry price. No native gauge-field assumption is absorbed:
hU,hcancel,hloop,hstar are literal signed-edge conditions. -/
theorem actualSignMatrix_spectral_error (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hconcat:∀ (x:ActualNativeTorusWeight.Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(ActualNativeHaarWeights.indexLength r+ActualNativeHaarWeights.indexLength s)^2)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1):
    let S:=actualSignMatrix n k U
    let hS:=actualSignMatrix_hermitian n k U hU hstar
    let T := (hS.eigenvectorUnitary:Matrix (FullIndex n) (FullIndex n) ℂ) *
      Matrix.diagonal (fun j=>((hS.eigenvalues j/|hS.eigenvalues j|:ℝ):ℂ)) *
      star (hS.eigenvectorUnitary:Matrix (FullIndex n) (FullIndex n) ℂ)
    let q:=96*δ*nativeMoment 2*nativeMoment 0
    (∀ i,∑ j,fullWeight n i j*‖(T-S) i j‖≤12*nativeMoment 0*(q/(1-q)))∧
    (∀ j,∑ i,fullWeight n i j*‖(T-S) i j‖≤12*nativeMoment 0*(q/(1-q))):=by
  let B:=physicalSignKernel n k U
  let S:=actualSignMatrix n k U
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  let A:=12*nativeMoment 0
  have hS: S.IsHermitian:=actualSignMatrix_hermitian n k U hU hstar
  have hq0:0≤q:=by
    dsimp [q]
    have h2:=nativeMoment_nonneg 2
    have h0:=nativeMoment_nonneg 0
    positivity
  have hA:0≤A:=by
    dsimp [A]
    have h0:=nativeMoment_nonneg 0
    positivity
  have hrow:=flatten_row B _ (physicalSignKernel_row n k U hU)
  have hcol:=flatten_col B _ (physicalSignKernel_col n k U hU hstar)
  let E (x y:ActualNativeTorusWeight.Site n):COp:=(∑ z:ActualNativeTorusWeight.Site n,B x z*B z y)-(if x=y then 1 else 0)
  have hE:flatten E=S*S-1:=by
    unfold E S actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have hd:=physicalSignKernel_defect_fromConcat n k U δ hδ hU hconcat
  have hr:=flatten_row E _ hd.1
  have hc:=flatten_col E _ hd.2
  rw [hE] at hr hc
  have he:12*(8*δ*nativeMoment 2*nativeMoment 0)=q:=by dsimp [q];ring
  rw [he] at hr hc
  exact weighted_spectral_sign_error (fullWeight n)
    (fun i j=>torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)
    (fun i=>torusWeight_diagonal n nativeRate i.1)
    (fun i j k=>torusWeight_triangle n nativeRate nativeRate_nonneg i.1 j.1 k.1)
    S hS q A hq0 hq hA hrow hcol hr hc

end
end XuGap.ActualNativePhysicalSignMatrix
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_mul
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_one
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_sub
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_hermitian
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_row
#print axioms XuGap.ActualNativePhysicalSignMatrix.flatten_col
#print axioms XuGap.ActualNativePhysicalSignMatrix.actualSignMatrix_hermitian
#print axioms XuGap.ActualNativePhysicalSignMatrix.actualSignMatrix_spectral_error
