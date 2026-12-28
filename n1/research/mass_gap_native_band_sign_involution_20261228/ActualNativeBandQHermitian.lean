import XuGap.ActualNativeBandSignHaar
namespace XuGap.ActualNativeBandQHermitian
noncomputable section
open scoped InnerProductSpace
open XuGap.MagneticSpin947 XuGap.ActualNativeBandInvolution
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandHaar
open XuGap.ActualNativeHaarReality XuGap.ActualNativeTorusLift
open UnitAddTorus

theorem realBandSign_entry_hermitian (k:ℕ) (p:Fin 4→ℝ) (i j:Fin 4):
    realBandSign k p (basisSpin j) i=star (realBandSign k p (basisSpin i) j):=by
  have h:=realBandSign_hermitian k p (basisSpin i) (basisSpin j)
  simpa [basisSpin,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h.symm

theorem signHaar_hermitian (k:ℕ) (i j:Fin 4) (x:HTorus):
    signHaar k i j x=star (signHaar k j i x):=by
  obtain ⟨p,hp,rfl⟩:=centered_torus_surjective x
  rw [signHaar_real k i j p hp,signHaar_real k j i p hp]
  exact realBandSign_entry_hermitian k p i j

theorem signHaar_coeff_hermitian (k:ℕ) (i j:Fin 4) (n:HIndex):
    mFourierCoeff (signHaar k i j) n=star (mFourierCoeff (signHaar k j i) (-n)):=by
  have h:(⇑(signHaar k i j):HTorus→ℂ)=fun x=>star (signHaar k j i x):=
    funext (signHaar_hermitian k i j)
  rw [h,coeff_conj]

end
end XuGap.ActualNativeBandQHermitian
#print axioms XuGap.ActualNativeBandQHermitian.realBandSign_entry_hermitian
#print axioms XuGap.ActualNativeBandQHermitian.signHaar_hermitian
#print axioms XuGap.ActualNativeBandQHermitian.signHaar_coeff_hermitian
