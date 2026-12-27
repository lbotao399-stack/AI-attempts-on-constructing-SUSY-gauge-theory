import XuGap.HookDual

/-!
# Axial double derivatives and the diagonal test in Appendix D.1
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def hookEval (T : Tensor3 Y) (x i b : Fin 2) (z : WeylPair) :=
  spinCube (fun j k l => T (x,j) (i,k) (b,l)) z

theorem hookRead_eval (T : Tensor3 Y) (b : Fin 2) (z : WeylPair) :
    hookRead T b z = hookEval T 0 1 b z - hookEval T 1 0 b z := by
  simp only [hookRead,hookPart,spinCube,hookEval,smul_sub,Finset.sum_sub_distrib]

theorem hookEval_mixed (U : Tensor3 Y) (h : ∀ x y z, U x y z = U y x z)
    (x i b : Fin 2) (z : WeylPair) :
    hookEval U x i b z = hookEval U i x b z := by
  unfold hookEval spinCube
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [h (x,j),mul_comm (z j) (z k)]

theorem hookEval_exterior (U : Tensor3 Y) (x i b : Fin 2) (z : WeylPair) :
    hookEval (hookExterior U) x i b z =
      hookEval U b x i z - hookEval U b i x z := by
  simp only [hookEval,spinCube,Fin.sum_univ_two,hookExterior]
  module

theorem hookExterior_read (U : Tensor3 Y) (b : Fin 2) (z : WeylPair) :
    hookRead (hookExterior U) b z =
      (2:ℂ) • (hookEval U b 0 1 z - hookEval U b 1 0 z) := by
  rw [hookRead_eval,hookEval_exterior,hookEval_exterior]
  module

theorem hookRaw_read (T U : Tensor3 Y) (c l : ℂ) (b : Fin 2) (z : WeylPair) :
    hookRead (hookRaw T U c l) b z = hookRead T b z +
      (2*c*l) • (hookEval U b 0 1 z - hookEval U b 1 0 z) := by
  have e : hookRead (hookRaw T U c l) b z = hookRead T b z +
      (c*l) • hookRead (hookExterior U) b z := by
    simp only [hookRead,hookRaw_part,spinCube,Pi.smul_apply,Pi.add_apply,smul_add,
      Finset.sum_add_distrib,Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [e,hookExterior_read]
  module

#print axioms XuGap.hookRead_eval
#print axioms XuGap.hookEval_mixed
#print axioms XuGap.hookEval_exterior
#print axioms XuGap.hookExterior_read
#print axioms XuGap.hookRaw_read

end XuGap
