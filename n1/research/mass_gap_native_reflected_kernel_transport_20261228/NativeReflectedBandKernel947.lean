import XuGap.NativeReflectedBandSpin947
import XuGap.NativeReflectedHaar947
import XuGap.ActualNativeBandSignHaar
import XuGap.ActualNativeBandOperatorMoments
namespace XuGap.NativeReflectedBandKernel947
noncomputable section
open scoped BigOperators
open MeasureTheory UnitAddTorus
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedDirac947
open XuGap.NativeReflectedBandSpin947 XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedHaar947
open XuGap.NativeDonorBandBridge947 XuGap.NativeActualSmoothBand947
open XuGap.ActualNativeBandHaar XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeBandKernel XuGap.ActualNativeBandOperatorMoments
open XuGap.ActualNativeTorusLift XuGap.ActualNativeBandCoefficient
open XuGap.ActualNativeHaarWeights

/-- Signed permutation underlying the true Pin lift S. -/
def slotSwap : Fin 4→Fin 4 := ![1,0,3,2]
def slotSign (i:Fin 4):ℂ:=if i=0 ∨ i=2 then -1 else 1

theorem slotSwap_involution (i:Fin 4):slotSwap (slotSwap i)=i:=by
  fin_cases i <;> rfl

theorem slotSign_square (i:Fin 4):slotSign i*slotSign i=1:=by
  fin_cases i <;> simp [slotSign]

theorem reflectSpin_entry (v:Spin) (i:Fin 4):reflectSpin v i=slotSign i*v (slotSwap i):=by
  fin_cases i <;> simp [reflectSpin,slotSign,slotSwap]

theorem reflectSpin_basis (j:Fin 4):
    reflectSpin (basisSpin (slotSwap j))=slotSign j • basisSpin j:=by
  apply PiLp.ext
  intro i
  rw [reflectSpin_entry]
  simp only [basisSpin,EuclideanSpace.single_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [slotSign,slotSwap]

theorem reflected_band_original (k:ℕ) (p:Fin 4→ℝ) (u:Spin):
    smoothBandOperator k (reflMom p) (reflectSpin u)=reflectSpin (smoothBandOperator k p u):=by
  apply_fun bridge
  · rw [bridge_smoothBand,reflected_donorBand]
  · intro x y h
    have hh:=congrArg unbridge h
    rwa [(bridge_inverse x).2,(bridge_inverse y).2] at hh

theorem reflected_band_entry (k:ℕ) (p:Fin 4→ℝ) (i j:Fin 4):
    smoothBandOperator k (reflMom p) (basisSpin j) i=
      slotSign i*slotSign j*smoothBandOperator k p (basisSpin (slotSwap j)) (slotSwap i):=by
  have h:=congrArg (fun v:Spin=>v i) (reflected_band_original k p (basisSpin (slotSwap j)))
  change smoothBandOperator k (reflMom p) (reflectSpin (basisSpin (slotSwap j))) i=
    reflectSpin (smoothBandOperator k p (basisSpin (slotSwap j))) i at h
  rw [reflectSpin_basis,reflectSpin_entry,map_smul,PiLp.smul_apply,smul_eq_mul] at h
  have hh:=congrArg (fun z:ℂ=>slotSign j*z) h
  simp only [←mul_assoc,slotSign_square,one_mul] at hh
  rw [hh]
  ring

theorem torR_circleMap (p:Fin 4→ℝ):
    torR (ActualNativeTorusLift.circleMap (fun i=>p i/(2*Real.pi)))=
      ActualNativeTorusLift.circleMap (fun i=>reflMom p i/(2*Real.pi)):=by
  funext i
  by_cases h:i=2 <;> simp [torR,ActualNativeTorusLift.circleMap,reflMom,h,neg_div]

theorem haarEntry_reflect (k:ℕ) (i j:Fin 4) (x:HTorus):
    haarEntry k i j (torR x)=slotSign i*slotSign j*haarEntry k (slotSwap i) (slotSwap j) x:=by
  obtain ⟨p,hp,rfl⟩:=centered_torus_surjective x
  have hpR:∀ l,|reflMom p l|≤Real.pi:=by intro l;by_cases h:l=2 <;> simpa [reflMom,h] using hp l
  rw [torR_circleMap,haarEntry_real k i j _ hpR,haarEntry_real k (slotSwap i) (slotSwap j) _ hp]
  exact reflected_band_entry k p i j

theorem K_reflect_entry (k:ℕ) (r:Index) (i j:Fin 4):
    K k i j (reflAlias r)=slotSign i*slotSign j*K k (slotSwap i) (slotSwap j) r:=by
  have h:=coeff_reflect (haarEntry k i j) r
  have he:(fun x:HTorus=>haarEntry k i j (torR x))=
      fun x=>slotSign i*slotSign j*haarEntry k (slotSwap i) (slotSwap j) x:=
    funext (haarEntry_reflect k i j)
  rw [he] at h
  unfold mFourierCoeff at h
  have hh:(fun x:HTorus=>mFourier (-r) x • (slotSign i*slotSign j*haarEntry k (slotSwap i) (slotSwap j) x))=
      fun x=>(slotSign i*slotSign j)*(mFourier (-r) x • haarEntry k (slotSwap i) (slotSwap j) x):=by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [hh,integral_const_mul] at h
  exact h.symm

end
end XuGap.NativeReflectedBandKernel947
#print axioms XuGap.NativeReflectedBandKernel947.slotSwap_involution
#print axioms XuGap.NativeReflectedBandKernel947.slotSign_square
#print axioms XuGap.NativeReflectedBandKernel947.reflectSpin_entry
#print axioms XuGap.NativeReflectedBandKernel947.reflectSpin_basis
#print axioms XuGap.NativeReflectedBandKernel947.reflected_band_original
#print axioms XuGap.NativeReflectedBandKernel947.reflected_band_entry
#print axioms XuGap.NativeReflectedBandKernel947.torR_circleMap
#print axioms XuGap.NativeReflectedBandKernel947.haarEntry_reflect
#print axioms XuGap.NativeReflectedBandKernel947.K_reflect_entry
