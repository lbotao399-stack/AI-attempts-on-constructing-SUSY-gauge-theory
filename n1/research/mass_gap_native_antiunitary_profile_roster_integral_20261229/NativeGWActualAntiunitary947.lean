import XuGap.NativeGWActualKernelReality947
import XuGap.NativeGWMatrixProjection947
namespace XuGap.NativeGWActualAntiunitary947
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeGWActualKernelReality947
open XuGap.NativeGWMatrixProjection947
open XuGap.ActualNativeColorReality XuGap.ActualNativeQColor
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeBandSpinReality XuGap.MagneticSpin947

/-- Literal real-word physical antiunitary on the same Euclidean
coordinates used by the native occupied matrix. -/
def nativeJ {n:ℕ} [NeZero n] (u:Euc (FullIndex n)):Euc (FullIndex n):=
  (WithLp.equiv 2 (FullIndex n→ℂ)).symm (rawJ (fun i=>u i))

theorem nativeJ_entry {n:ℕ} [NeZero n] (u:Euc (FullIndex n)) (i:FullIndex n):
    nativeJ u i=jSign i*star (u (jRev i)):=rfl

theorem nativeJ_twice {n:ℕ} [NeZero n] (u:Euc (FullIndex n)):nativeJ (nativeJ u)= -u:=by
  ext i
  change rawJ (rawJ (fun j=>u j)) i= -u i
  rw [rawJ_twice]

theorem nativeJ_inner {n:ℕ} [NeZero n] (u v:Euc (FullIndex n)):
    ⟪nativeJ u,nativeJ v⟫_ℂ=star ⟪u,v⟫_ℂ:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,dotProduct,star_sum]
  change (∑ i:FullIndex n,nativeJ v i * star (nativeJ u i))=
    ∑ i:FullIndex n,star (v i*star (u i))
  calc
    _=∑ i:FullIndex n,star (v (jRev i)*star (u (jRev i))):=by
      apply Finset.sum_congr rfl
      intro i _
      have hreal:star (jSign i)=jSign i:=by
        change star (spinSign i.2.2:ℂ)=(spinSign i.2.2:ℂ)
        simp
      have hs:jSign i*jSign i=1:=spinSign_sq i.2.2
      simp only [nativeJ_entry,star_mul,star_star,hreal]
      calc
        _=(star (v (jRev i))*u (jRev i))*(jSign i*jSign i):=by ring
        _=_:=by rw [hs,mul_one]; ring
    _= _:=Equiv.sum_comp ((show Function.Involutive (jRev (n:=n)) from jRev_rev).toPerm)
      (fun i=>star (v i*star (u i)))

theorem nativeJ_add {n:ℕ} [NeZero n] (u v:Euc (FullIndex n)):
    nativeJ (u+v)=nativeJ u+nativeJ v:=by
  ext i
  simp only [nativeJ_entry,PiLp.add_apply,star_add,mul_add]

theorem nativeJ_smul {n:ℕ} [NeZero n] (c:ℂ) (u:Euc (FullIndex n)):
    nativeJ (c • u)=star c • nativeJ u:=by
  ext i
  simp only [nativeJ_entry,PiLp.smul_apply,smul_eq_mul,star_mul]
  ring

theorem nativeJ_norm {n:ℕ} [NeZero n] (u:Euc (FullIndex n)):
    ‖nativeJ u‖=‖u‖:=by
  have h:=congrArg Complex.re (nativeJ_inner u u)
  have hs : ‖nativeJ u‖^2=‖u‖^2:=by
    rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ]
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem nativeJ_self_orth {n:ℕ} [NeZero n] (u:Euc (FullIndex n)):⟪u,nativeJ u⟫_ℂ=0:=by
  have h:=nativeJ_inner u (nativeJ u)
  have hs:star ⟪u,nativeJ u⟫_ℂ=⟪nativeJ u,u⟫_ℂ:=inner_conj_symm (nativeJ u) u
  rw [nativeJ_twice,inner_neg_right,hs] at h
  have h0:⟪nativeJ u,u⟫_ℂ=0:=by linear_combination -h/2
  exact star_eq_zero.mp (hs.trans h0)

theorem nativeJ_kernel {n:ℕ} [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F)
    (u:Euc (FullIndex n)) (hu:u∈LinearMap.ker (Matrix.toEuclideanLin (occupiedHalfOverlap n F))):
    nativeJ u∈LinearMap.ker (Matrix.toEuclideanLin (occupiedHalfOverlap n F)):=by
  rw [LinearMap.mem_ker] at hu ⊢
  have hz:(occupiedHalfOverlap n F).mulVec (fun i=>u i)=0:=by
    funext i
    have h:=congrArg (fun x:Euc (FullIndex n)=>x i) hu
    rw [Matrix.toEuclideanLin_apply] at h
    exact h
  have hh:=actualOccupied_kernel_rawJ F hF (fun i=>u i) hz
  ext i
  rw [Matrix.toEuclideanLin_apply]
  exact congrFun hh i

end
end XuGap.NativeGWActualAntiunitary947
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_entry
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_twice
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_inner
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_add
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_smul
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_norm
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_self_orth
#print axioms XuGap.NativeGWActualAntiunitary947.nativeJ_kernel
