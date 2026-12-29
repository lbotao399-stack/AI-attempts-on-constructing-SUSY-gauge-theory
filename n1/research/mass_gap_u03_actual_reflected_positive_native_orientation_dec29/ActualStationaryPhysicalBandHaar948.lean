import NativeSlots
import XuGap.ActualStationaryReflectedSpinSign948
import XuGap.ActualStationaryReflectedFourier948

/-! Actual physical ORIGINAL smooth positive-band sign component
in the literal reflected SpinRead and NativeSlots chart. Define
the Haar representative by the exact reflected native coefficient
and prove it is the original physical real symbol. -/
noncomputable section
namespace XuGap.ActualStationaryPhysicalBandHaar948
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Matrix UnitAddTorus
open XuGap.MagneticGrid
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeTorusLift XuGap.ActualNativeBandInvolution
open XuGap.ActualStationaryReflectedSpinSign948
open XuGap.ActualStationaryReflectedFourier948 XuGap.ActualStationaryReflectedBandWidth948

def physicalBasis (j:Fin 4):Fin 4→ℂ:=fun i=>if i=j then 1 else 0

theorem S_entry (v:Spin) (i:Fin 4):
    S v i=spinPhase i*v (spinLabel i) := by
  fin_cases i <;> simp [S,toPhysical,spinPhase,spinLabel]

theorem S_basis (j:Fin 4):
    S (basisSpin (spinLabel j))=spinPhase j • physicalBasis j:=by
  funext i
  rw [S_entry]
  have h: (basisSpin (spinLabel j)) (spinLabel i)=if i=j then 1 else 0:=by
    simp [basisSpin,EuclideanSpace.single_apply,Equiv.apply_eq_iff_eq]
  rw [h]
  by_cases hij:i=j <;> simp [physicalBasis,hij]

theorem physicalSlash_smul (r:Fin 4→ℝ) (c:ℂ) (w:Fin 4→ℂ):
    ActualStationaryReflectedSpinSign948.physicalSlash r (c•w)=c•ActualStationaryReflectedSpinSign948.physicalSlash r w:=by
  unfold ActualStationaryReflectedSpinSign948.physicalSlash
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_smul,smul_comm]

theorem physicalBandSign_smul (k:ℕ) (p:Fin 4→ℝ) (c:ℂ) (w:Fin 4→ℂ):
    physicalBandSign k p (c•w)=c•physicalBandSign k p w:=by
  unfold physicalBandSign
  split
  · rw [Matrix.mulVec_smul,smul_neg]
  · unfold physicalSignGraph
    rw [physicalSlash_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,smul_add,smul_comm _ c,smul_comm _ c]

theorem circleMap_turn (p:Fin 4→ℝ):
    turnTorus (circleMap (fun i=>p i/(2*Real.pi)))=circleMap (fun i=>turnP p i/(2*Real.pi)):=by
  funext i
  rw [turnTorus_apply]
  by_cases hi:i=2 <;> simp [ActualNativeTorusLift.circleMap,turnP,hi,neg_div]

def physicalHaar (k:ℕ) (i j:Fin 4) (x:HTorus):ℂ:=
  (-spinPhase i*star (spinPhase j))*signHaar k (spinLabel i) (spinLabel j) (turnTorus x)

theorem actual_physicalHaar_real (k:ℕ) (i j:Fin 4) (p:Fin 4→ℝ) (hp:∀ l,|p l|≤Real.pi):
    physicalHaar k i j (circleMap (fun l=>p l/(2*Real.pi)))=
      physicalBandSign k p (physicalBasis j) i:=by
  have hturn:∀ l,|turnP p l|≤Real.pi:=fun l=>by
    by_cases h:l=2 <;> simpa [turnP,h] using hp l
  unfold physicalHaar
  rw [circleMap_turn,signHaar_real k _ _ _ hturn]
  have h:=congrArg (fun w:Fin 4→ℂ=>w i)
    (reflected_literal_band k (turnP p) (basisSpin (spinLabel j)))
  rw [turnP_twice] at h
  change S (realBandSign k (turnP p) (basisSpin (spinLabel j))) i=
    (-physicalBandSign k p (S (basisSpin (spinLabel j)))) i at h
  rw [S_entry,S_basis,physicalBandSign_smul] at h
  change spinPhase i*realBandSign k (turnP p) (basisSpin (spinLabel j)) (spinLabel i)=
    -(spinPhase j*physicalBandSign k p (physicalBasis j) i) at h
  calc
    _=star (spinPhase j)*(-(spinPhase i*realBandSign k (turnP p) (basisSpin (spinLabel j)) (spinLabel i))):=by ring
    _=star (spinPhase j)*(spinPhase j*physicalBandSign k p (physicalBasis j) i):=by rw [h,neg_neg]
    _=_:=by rw [←mul_assoc,phase_star,one_mul]

theorem actual_physical_coeff (k:ℕ) (i j:Fin 4) (r:HIndex):
    mFourierCoeff (physicalHaar k i j) r=
      (-spinPhase i*star (spinPhase j))*mFourierCoeff (signHaar k (spinLabel i) (spinLabel j)) (turnA r) := by
  unfold physicalHaar
  rw [←coeff_turn]
  unfold mFourierCoeff
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  ring

end XuGap.ActualStationaryPhysicalBandHaar948
end
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.S_entry
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.S_basis
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.physicalBandSign_smul
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.circleMap_turn
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.actual_physicalHaar_real
#print axioms XuGap.ActualStationaryPhysicalBandHaar948.actual_physical_coeff
