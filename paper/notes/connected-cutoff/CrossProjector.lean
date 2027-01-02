import CrossBlock
import CrossSpin

/-! # Boundary spin projections and one-link half factors on the two planes -/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

def lowerSpin : Op (Fin 4) := (1/2:ℝ) • (1 - gamma 3)

theorem lowerSpin_project : lowerSpin * star lowerSpin = lowerSpin := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [lowerSpin,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_four,
      gamma,Matrix.one_apply] <;> norm_num [Complex.real_smul,Fin.ext_iff]

theorem lowerSpin_sign (s t : Fin 4) :
    -timeSign s * lowerSpin (timeSpin s) t = (gammaFive * lowerSpin) s t * 1 := by
  fin_cases s <;> fin_cases t <;>
    simp [lowerSpin,Matrix.mul_apply,Fin.sum_univ_four,
      gamma,gammaFive,timeSign,timeSpin,Matrix.one_apply]

theorem lowerSpin_on (N : ℕ+) :
    onSpin (N:=N) lowerSpin = (1/2:ℝ) • (1 - onSpin (gamma 3)) := by
  rw [← spin_one (N:=N)]
  ext p q
  by_cases h : p.1 = q.1 <;>
    simp [onSpin,lowerSpin,h,Complex.real_smul,sub_mul,mul_assoc]

def lowerBlock (X : GaugeField (N*2)) : FieldOp N :=
  planeBlock 0 lowerSpin (fun x => (X (fineSite x - unitStep 3,3))⁻¹)

theorem lowerBlock_continuous : Continuous (lowerBlock (N:=N)) :=
  planeBlock_continuous _ _ (fun (X : GaugeField (N*2)) x => (X (fineSite x - unitStep 3,3))⁻¹)
    (fun _ => (continuous_apply _).inv)

theorem lowerBlock_support (hN : Even N.val) (X : GaugeField (N*2)) :
    cutM (timeSide N) * lowerBlock X = lowerBlock X := by
  have hn : 0 < N.val := N.property
  obtain ⟨k,hk⟩ := hN
  exact planeBlock_support 0 (by omega) _ _

def upperSpin : Op (Fin 4) := (1/2:ℝ) • (1 + gamma 3)

theorem upperSpin_project : upperSpin * star upperSpin = upperSpin := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [upperSpin,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_four,
      gamma,Matrix.one_apply] <;> norm_num [Complex.real_smul,Fin.ext_iff] <;> norm_num [show (starRingEnd ℂ) 2 = 2 by rw [map_ofNat]]

theorem upperSpin_sign (s t : Fin 4) :
    -timeSign s * upperSpin (timeSpin s) t = (gammaFive * upperSpin) s t * (-1) := by
  fin_cases s <;> fin_cases t <;>
    simp [upperSpin,Matrix.mul_apply,Fin.sum_univ_four,
      gamma,gammaFive,timeSign,timeSpin,Matrix.one_apply]

theorem upperSpin_on (N : ℕ+) :
    onSpin (N:=N) upperSpin = (1/2:ℝ) • (1 + onSpin (gamma 3)) := by
  rw [← spin_one (N:=N)]
  ext p q
  by_cases h : p.1 = q.1 <;>
    simp [onSpin,upperSpin,h,Complex.real_smul,add_mul,mul_assoc]

def upperBlock (X : GaugeField (N*2)) : FieldOp N :=
  planeBlock (N.val/2-1) upperSpin (fun x => X (fineSite x,3))

theorem upperBlock_continuous : Continuous (upperBlock (N:=N)) :=
  planeBlock_continuous _ _ (fun (X : GaugeField (N*2)) x => X (fineSite x,3))
    (fun _ => continuous_apply _)

theorem upperBlock_support (hN : Even N.val) (X : GaugeField (N*2)) :
    cutM (timeSide N) * upperBlock X = upperBlock X := by
  have hn : 0 < N.val := N.property
  obtain ⟨k,hk⟩ := hN
  exact planeBlock_support (N.val/2-1) (by omega) _ _

end
end Paper.Reflection
