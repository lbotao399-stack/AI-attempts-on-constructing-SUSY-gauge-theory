import XuGap.SlopeRules
import XuGap.LongSpin

/-!
# Upper, lower and diagonal one-parameter spin matrices
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

structure SpinPath where
  mat : ℂ → Module.End ℂ WeylPair
  vel : WeylPair → WeylPair
  start : ∀ u, mat 0 u = u
  proper : ∀ z, unitSpin (mat z)
  rate : ∀ u i, HasDerivAt (fun z => mat z u i) (vel u i) 0

def upperSpin (z : ℂ) : Module.End ℂ WeylPair where
  toFun v := ![v 0 + z * v 1,v 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring

def lowerSpin (z : ℂ) : Module.End ℂ WeylPair where
  toFun v := ![v 0,v 1 + z * v 0]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring

def raisePath : SpinPath where
  mat := upperSpin
  vel v := ![v 1,0]
  start v := by ext i; fin_cases i <;> simp [upperSpin]
  proper z := by simp [unitSpin,upperSpin,spinUnit,Pi.single_apply]
  rate v i := by
    fin_cases i
    · simpa [upperSpin] using (((hasDerivAt_id' (0:ℂ)).mul_const (v 1)).const_add (v 0))
    simpa [upperSpin] using hasDerivAt_const (x := (0:ℂ)) (v 1)

def lowerPath : SpinPath where
  mat := lowerSpin
  vel v := ![0,v 0]
  start v := by ext i; fin_cases i <;> simp [lowerSpin]
  proper z := by simp [unitSpin,lowerSpin,spinUnit,Pi.single_apply]
  rate v i := by
    fin_cases i
    · simpa [lowerSpin] using hasDerivAt_const (x := (0:ℂ)) (v 0)
    simpa [lowerSpin] using (((hasDerivAt_id' (0:ℂ)).mul_const (v 0)).const_add (v 1))

def cartanPath : SpinPath where
  mat z := longSpin (Complex.exp (-z/2))
  vel v := ![(1/2:ℂ)*v 0, -(1/2:ℂ)*v 1]
  start v := by ext i; fin_cases i <;> simp [longSpin]
  proper _ := longSpin_unit (Complex.exp_ne_zero _)
  rate v i := by
    fin_cases i
    · have h := (((hasDerivAt_id' (0:ℂ)).div_const 2).cexp.mul_const (v 0))
      simpa [longSpin,neg_div,Complex.exp_neg] using h
    have h := (((hasDerivAt_id' (0:ℂ)).neg.div_const 2).cexp.mul_const (v 1))
    simpa [longSpin,neg_div] using h

theorem SpinPath.dotted_rate (L : SpinPath) (v : WeylPair) (i : Fin 2) :
    LeftSlope (fun z => dottedMap (L.mat z) v i) 0 :=
  LeftSlope.of_conjugate (L.rate (conj v) i)

theorem SpinPath.dotted_zero (L : SpinPath) (v : WeylPair) :
    dottedMap (L.mat 0) v = v := by
  simp [dottedMap,L.start]

#print axioms XuGap.SpinPath.dotted_rate
#print axioms XuGap.SpinPath.dotted_zero

end XuGap
