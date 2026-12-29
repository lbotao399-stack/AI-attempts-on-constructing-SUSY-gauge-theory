import XuGap.VolumeDescent
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the ordered Berezin coefficient itself

The derivative is taken on the real mass axis at zero. The permutation
sum is finite and the degree test is independent of the mass.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

attribute [local instance] slot_nonzero
variable {n k : ℕ} [NeZero n] (U : Config n)

theorem massAffine (m : ℝ) :
    majoranaMatrix U m = charge * overlap U + (m:ℂ) • (charge * (1-overlap U)) := by
  unfold majoranaMatrix massive
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, mul_add, mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, mul_sub, smul_sub]
  abel

theorem realAxis : HasDerivAt (fun m : ℝ => (m:ℂ)) 1 0 := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))

theorem differentiableWord (f : Fin k → Test (Slot n)) :
    DifferentiableAt ℝ (fun m => fieldWord U m k f) 0 := by
  have hn := NeZero.ne (slotCount n)
  unfold fieldWord orderedWord
  simp only [dif_neg hn]
  split_ifs
  · simp only [orderedMatrix, massAffine, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hm := realAxis.differentiableAt
    fun_prop
  · exact differentiableAt_const _

omit [NeZero n] in
theorem prependBlade {I : Type} (u : Test I) (f : Fin k → Test I) :
    gen u * blade f = blade (Fin.cons u f) := by
  simp only [blade, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, Function.comp_def,
    Fin.cons_zero, Fin.cons_succ, List.prod_cons, gen]

theorem differentiableKet (a : Bra (Slot n)) :
    DifferentiableAt ℝ (fun m => fieldKet U m a) 0 := by
  suffices h : ∀ k (f : Fin k → Test (Slot n)),
      DifferentiableAt ℝ (fun m => fieldKet U m (a * blade f)) 0 by
    simpa only [blade_nil, mul_one] using h 0 (fun j => j.elim0)
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    intro k f
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      smul_eq_mul, field_read]
    exact (differentiableWord U f).const_mul _
  | add a b ha hb =>
    intro k f
    simp only [add_mul, map_add]
    exact (ha k f).add (hb k f)
  | mul_ι u a ha =>
    intro k f
    change DifferentiableAt ℝ (fun m => fieldKet U m (a * gen u * blade f)) 0
    rw [show a * gen u * blade f = a * blade (Fin.cons u f) by rw [mul_assoc, prependBlade]]
    exact ha _ _

def dotKet : Ket (Slot n) where
  toFun a := deriv (fun m => fieldKet U m a) 0
  map_add' a b := by
    simp only [map_add]
    exact ((differentiableKet U a).hasDerivAt.add (differentiableKet U b).hasDerivAt).deriv
  map_smul' c a := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact ((differentiableKet U a).hasDerivAt.const_mul c).deriv

theorem ketDerivative (a : Bra (Slot n)) :
    HasDerivAt (fun m => fieldKet U m a) (dotKet U a) 0 :=
  (differentiableKet U a).hasDerivAt

theorem topDerivative (e : Even n) : dotKet U (volumeBra n) = 0 := by
  have top (m : ℝ) : fieldKet U m (volumeBra n) = 1 := by
    rw [volumeBra, field_read]
    change orderedWord _ _ (orderedMatrix (majoranaMatrix U m))
      (orderRows (packedRows n (slotCount n))) = 1
    rw [ordered_packed]
    have d : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
      funext i
      rw [initialRows, posAt_index]
    rw [d, top_word, packed_sign e]
  have h := ketDerivative U (volumeBra n)
  simp_rw [top] at h
  exact h.unique (hasDerivAt_const _ _)

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.massAffine
#print axioms XuGap.Sprint01.realAxis
#print axioms XuGap.Sprint01.differentiableWord
#print axioms XuGap.Sprint01.prependBlade
#print axioms XuGap.Sprint01.differentiableKet
#print axioms XuGap.Sprint01.dotKet
#print axioms XuGap.Sprint01.ketDerivative
#print axioms XuGap.Sprint01.topDerivative
