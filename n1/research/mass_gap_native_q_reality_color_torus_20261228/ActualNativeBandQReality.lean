import XuGap.ActualNativeBandSpinReality
import XuGap.ActualNativeHaarReality
namespace XuGap.ActualNativeBandQReality
noncomputable section
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandSpinReality
open XuGap.ActualNativeTorusLift XuGap.ActualNativeHaarReality
open UnitAddTorus

theorem circleMap_real_neg (p:Fin 4→ℝ):
    circleMap (fun i=>(-p) i/(2*Real.pi))=-(circleMap (fun i=>p i/(2*Real.pi))):=by
  funext i
  simp [ActualNativeTorusLift.circleMap,Pi.neg_apply,neg_div]

theorem signHaar_reality (k:ℕ) (i j:Fin 4) (x:HTorus):
    signHaar k i j x=
      ((spinSign (Fin.rev i)*spinSign (Fin.rev j):ℝ):ℂ)*
        star (signHaar k (Fin.rev i) (Fin.rev j) (-x)):=by
  obtain ⟨p,hp,rfl⟩:=centered_torus_surjective x
  have hn:∀ l,|(-p) l|≤Real.pi:=by intro l; simpa [Pi.neg_apply] using hp l
  rw [←circleMap_real_neg p,signHaar_real k i j p hp,
    signHaar_real k (Fin.rev i) (Fin.rev j) (-p) hn]
  exact realBandSign_entry_reality k p i j

theorem signHaar_coeff_reality (k:ℕ) (i j:Fin 4) (n:HIndex):
    mFourierCoeff (signHaar k i j) n=
      ((spinSign (Fin.rev i)*spinSign (Fin.rev j):ℝ):ℂ)*
        star (mFourierCoeff (signHaar k (Fin.rev i) (Fin.rev j)) n):=
  coeff_reality _ _ _ (signHaar_reality k i j) n

end
end XuGap.ActualNativeBandQReality
#print axioms XuGap.ActualNativeBandQReality.circleMap_real_neg
#print axioms XuGap.ActualNativeBandQReality.signHaar_reality
#print axioms XuGap.ActualNativeBandQReality.signHaar_coeff_reality
