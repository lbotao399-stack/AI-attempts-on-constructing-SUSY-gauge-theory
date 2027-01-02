import Colour
import PhysicalReading
import FockTransport

/-! # Matching the spectral and reference seas at a common cut -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM.CF YM.CF.Lat YM.CF.Fock YM.CF.SU YM.CF.Cube
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N : ℕ+}

def slotEquiv (N : ℕ+) : Component N ≃ Model N where
  toFun x := (x.1,x.2.1,0,x.2.2)
  invFun x := (x.1,x.2.1,x.2.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,s,i,j⟩
    fin_cases i
    rfl

theorem transport_reference (N : ℕ+) :
    transport (slotEquiv N) (colour N) (colour_co N) (filled (physicalQ N) (physicalJ N)) =
      linearB N := by
  rw [transport_filled _ _ _ (physicalQ_projection N) (physicalJ_skew N),
    physicalQ,physicalJ,colour_reference,colour_pair,filled,cutLine,cut_oneAct]
  rfl

theorem transport_spectral (cut : Lattice N) (U : GaugeField (N*2))
    (hm : PlaqBound matter (links (fun e => toE (U e))) (1/60))
    (ha : PlaqBound adE (links (fun e => toE (U e))) (1/60)) :
    transport (slotEquiv N) (colour N) (colour_co N)
      (filled (physicalP cut (fermionLinks U)) (physicalJ N)) =
    filled (occP cut (links (fun e => toE (U e)))) (Cfield (uniqueR N)) := by
  have h := regular_of _ ha
  rw [links_is] at h
  have eq : physicalP cut (fermionLinks U) = positivePart cut (fermionLinks U) := by
    rw [positivePart,hermitian_is,physicalP]
  rw [transport_filled _ _ _ (physicalP_projection _ _ h) (physicalJ_skew N),
    eq,physicalJ,colour_pair,← colour_doubled cut U hm ha,
    Matrix.mul_assoc,colour_co,Matrix.mul_one]
  rfl

theorem common_vacuum (cut : Lattice N) (U : GaugeField (N*2))
    (hm : PlaqBound matter (links (fun e => toE (U e))) (1/60))
    (ha : PlaqBound adE (links (fun e => toE (U e))) (1/60)) :
    inner ℂ (linearB N)
      (filled (occP cut (links (fun e => toE (U e)))) (Cfield (uniqueR N))) =
      gluinoIntegral cut (fermionLinks U) 0 0 := by
  have h := regular_of _ ha
  rw [links_is] at h
  rw [← transport_reference,← transport_spectral cut U hm ha,
    transport_inner,physical_vacuum _ _ h]

end
end Paper.Occupied
