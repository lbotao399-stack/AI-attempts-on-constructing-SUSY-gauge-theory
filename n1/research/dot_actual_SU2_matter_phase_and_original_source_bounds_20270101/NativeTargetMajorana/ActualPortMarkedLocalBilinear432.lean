import ActualPortNativeChiralCharge432
import ActualPortMajoranaFieldBerezin432
import ActualPortGrassmannCongruence432

/-! The same physical constant field basis transports a one-site
marked chiral bilinear, including its literal contact subtraction.
No unmarked normalization is used in this identity. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def actualPortLocalBilinearBlock432 (N:Side)(x:Site N)(C:Op SpinIdx)(K:Op (Fin 3)):
    Op (Tx N (Fin 3)) :=
  jump (Equiv.refl (Site N)) (fun y=>if y=x then C ⊗ₖ K else 0)

theorem actualPortLocalBilinearCongruence432 (N:Side)(x:Site N)(C:Op SpinIdx):
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ *
      actualPortLocalBilinearBlock432 N x C 1 *
      (actualPortColorChange432 N actualPortMajoranaColorUnit432).val =
        actualPortLocalBilinearBlock432 N x C YM.CF.SU.Pair.pairing := by
  change (actualPortMajoranaFieldRaw432 N)ᵀ * _ * actualPortMajoranaFieldRaw432 N=_
  unfold actualPortMajoranaFieldRaw432 actualPortLocalBilinearBlock432
  have ht : (jump (Equiv.refl (Site N)) (fun _=>
    (1:Op SpinIdx) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432))ᵀ =
      jump (Equiv.refl (Site N)) (fun _=>
        ((1:Op SpinIdx) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432)ᵀ) := by
    ext ⟨a,s,i⟩ ⟨b,t,j⟩
    by_cases h:a=b
    · subst b; simp [jump_apply]
    · simp [jump_apply,h,Ne.symm h]
  rw [ht,jump_mul,jump_mul]
  simp only [Equiv.refl_apply,Equiv.refl_trans]
  congr 1
  funext y
  by_cases h:y=x
  · simp only [h,if_true,actualPortMajoranaSpinColorCongruence432]
  · simp [h]

def actualPortMarkedBilinearLight432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(C:Op SpinIdx)(K:Op (Fin 3)) : actualPortGrass432 (Tx N (Fin 3)) :=
  (2:ℂ) • actualPortGrassForm432 (actualPortLocalBilinearBlock432 N x C K) - 6 • 1

theorem actualPortMarkedBilinearTransport432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(C:Op SpinIdx):
    ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
      (actualPortMarkedBilinearLight432 N x C 1) =
        actualPortMarkedBilinearLight432 N x C YM.CF.SU.Pair.pairing := by
  unfold actualPortMarkedBilinearLight432
  rw [map_sub,map_smul,map_nsmul,map_one]
  have hg:=actualPortGrassMapForm432
    ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ)
    (actualPortLocalBilinearBlock432 N x C 1)
  rw [transpose_transpose,actualPortLocalBilinearCongruence432] at hg
  congr 2
end
end Paper
#print axioms Paper.actualPortLocalBilinearCongruence432
#print axioms Paper.actualPortMarkedBilinearTransport432
