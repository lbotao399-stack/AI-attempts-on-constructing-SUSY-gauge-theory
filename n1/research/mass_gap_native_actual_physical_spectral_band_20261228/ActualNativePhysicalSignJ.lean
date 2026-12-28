import XuGap.ActualNativePhysicalSignMatrix
import XuGap.ActualNativePhysicalSignReality
namespace XuGap.ActualNativePhysicalSignJ
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignReality XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeColorReality XuGap.ActualNativeBandSpinReality
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.MagneticSpin947

def jRev {n:ℕ} (a:FullIndex n):FullIndex n:=(a.1,a.2.1,Fin.rev a.2.2)
def jSign {n:ℕ} (a:FullIndex n):ℂ:=spinSign a.2.2
theorem jRev_rev {n:ℕ} (a:FullIndex n):jRev (jRev a)=a:=by rcases a with ⟨x,i,j⟩; simp [jRev]

def jMatrix (n:ℕ) [NeZero n]:Matrix (FullIndex n) (FullIndex n) ℂ:=
  fun a b=>if jRev a=b then jSign a else 0

theorem jMatrix_apply_mul {n:ℕ} [NeZero n] (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (a b:FullIndex n):(jMatrix n*A) a b=jSign a*A (jRev a) b:=by
  rw [Matrix.mul_apply,Finset.sum_eq_single (jRev a)]
  · simp [jMatrix]
  · intro i hi h
    simp [jMatrix,Ne.symm h]
  · simp

theorem mul_jMatrix_apply {n:ℕ} [NeZero n] (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (a b:FullIndex n):(A*jMatrix n) a b=A a (jRev b)*jSign (jRev b):=by
  rw [Matrix.mul_apply,Finset.sum_eq_single (jRev b)]
  · simp [jMatrix,jRev_rev]
  · intro i hi h
    have hh:jRev i≠b:=by intro he;apply h;rw [←he,jRev_rev]
    simp [jMatrix,hh]
  · simp

theorem colorBasis_J (a:CIndex):colorJ (colorBasis a) =
  (spinSign (Fin.rev a.2):ℂ) • colorBasis (a.1,Fin.rev a.2):=by
  apply PiLp.ext
  intro i
  rw [colorJ_apply,colorBasis_apply,PiLp.smul_apply,colorBasis_apply]
  by_cases h:i=a.1
  · rw [if_pos h,if_pos h,spinJ_basis]
  · rw [if_neg h,if_neg h,smul_zero]
    have hz:=congrArg (fun v:SC=>v i) (show colorJ 0=0 by rw [←colorJReal_apply,map_zero])
    change colorJ (0:SC) i=(0:SC) i at hz
    simpa only [colorJ_apply,PiLp.zero_apply] using hz

theorem colorEntry_reality (B:COp) (hB:∀ u, colorJ (B u)=B (colorJ u)) (a b:CIndex):
    (spinSign a.2:ℂ)*star (colorEntry B (a.1,Fin.rev a.2) b)=
      colorEntry B a (b.1,Fin.rev b.2)*(spinSign (Fin.rev b.2):ℂ):=by
  have h:=congrArg (fun u:SC=>u a.1 a.2) (hB (colorBasis b))
  rw [colorBasis_J,map_smul] at h
  change colorJ (B (colorBasis b)) a.1 a.2 = ((spinSign (Fin.rev b.2):ℂ) • B (colorBasis (b.1,Fin.rev b.2))) a.1 a.2 at h
  rw [colorJ_apply,PiLp.smul_apply,PiLp.smul_apply] at h
  change spinJ (B (colorBasis b) a.1) a.2 =
    (spinSign (Fin.rev b.2):ℂ)*B (colorBasis (b.1,Fin.rev b.2)) a.1 a.2 at h
  rw [spinJ_entry] at h
  simp only [colorEntry,colorBasis_inner]
  rw [h,mul_comm]

theorem actualSignMatrix_J (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat)
    (hU:∀ x a i j,star (U x a i j)=U x a i j)
    (hN:∀ x a,‖(colorLift (U x a):COp)‖≤1):
    actualSignMatrix n k U*jMatrix n=jMatrix n*(actualSignMatrix n k U).map star:=by
  ext a b
  rw [mul_jMatrix_apply,jMatrix_apply_mul]
  exact (colorEntry_reality _ (physicalSignKernel_spinJ n k U hU hN a.1 b.1) a.2 b.2).symm

end
end XuGap.ActualNativePhysicalSignJ
#print axioms XuGap.ActualNativePhysicalSignJ.jRev_rev
#print axioms XuGap.ActualNativePhysicalSignJ.jMatrix_apply_mul
#print axioms XuGap.ActualNativePhysicalSignJ.mul_jMatrix_apply
#print axioms XuGap.ActualNativePhysicalSignJ.colorBasis_J
#print axioms XuGap.ActualNativePhysicalSignJ.colorEntry_reality
#print axioms XuGap.ActualNativePhysicalSignJ.actualSignMatrix_J
