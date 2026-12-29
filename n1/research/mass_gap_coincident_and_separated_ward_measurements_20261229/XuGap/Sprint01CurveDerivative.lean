import XuGap.Sprint01BerezinDerivative

/-!
# Real link curves and the ordered coefficient, at arbitrary fixed mass

The matrix direction is read entry by entry. Only a neighborhood of
the base point needs to lie in the nonzero density set.
-/
noncomputable section
namespace XuGap.Sprint01
open Filter Topology Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

attribute [local instance] slot_nonzero
variable {n k : ℕ} [NeZero n] {γ : ℝ → Config n} {A : Op n} {m : ℝ}

def Along (γ : ℝ → Config n) (m : ℝ) (A : Op n) :=
  ∀ i j, HasDerivAt (fun t => majoranaMatrix (γ t) m i j) (A i j) 0

namespace Along
variable (d : Along γ m A)
include d

theorem wordDiff (f : Fin k → Test (Slot n)) :
    DifferentiableAt ℝ (fun t => fieldWord (γ t) m k f) 0 := by
  have hn := NeZero.ne (slotCount n)
  have dh (i j : Slot n) := (d i j).differentiableAt
  unfold fieldWord orderedWord
  simp only [dif_neg hn]
  split_ifs
  · simp only [orderedMatrix]
    fun_prop
  · exact differentiableAt_const _

theorem ketDiff (a : Bra (Slot n)) :
    DifferentiableAt ℝ (fun t => fieldKet (γ t) m a) 0 := by
  suffices h : ∀ k (f : Fin k → Test (Slot n)),
      DifferentiableAt ℝ (fun t => fieldKet (γ t) m (a * blade f)) 0 by
    simpa only [blade_nil, mul_one] using h 0 (fun j => j.elim0)
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    intro k f
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      smul_eq_mul, field_read]
    exact (d.wordDiff f).const_mul _
  | add a b ha hb =>
    intro k f
    simp only [add_mul, map_add]
    exact (ha k f).add (hb k f)
  | mul_ι u a ha =>
    intro k f
    change DifferentiableAt ℝ (fun t => fieldKet (γ t) m (a * gen u * blade f)) 0
    rw [show a * gen u * blade f = a * blade (Fin.cons u f) by rw [mul_assoc, prependBlade]]
    exact ha _ _

def velocity (d : Along γ m A) : Ket (Slot n) where
  toFun a := deriv (fun t => fieldKet (γ t) m a) 0
  map_add' a b := by
    simp only [map_add]
    exact ((d.ketDiff a).hasDerivAt.add (d.ketDiff b).hasDerivAt).deriv
  map_smul' c a := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact ((d.ketDiff a).hasDerivAt.const_mul c).deriv

theorem derivative (a : Bra (Slot n)) :
    HasDerivAt (fun t => fieldKet (γ t) m a) (d.velocity a) 0 :=
  (d.ketDiff a).hasDerivAt

theorem velocityTop (e : Even n) : d.velocity (volumeBra n) = 0 := by
  have top (t : ℝ) : fieldKet (γ t) m (volumeBra n) = 1 := by
    rw [volumeBra, field_read]
    change orderedWord _ _ (orderedMatrix (majoranaMatrix (γ t) m))
      (orderRows (packedRows n (slotCount n))) = 1
    rw [ordered_packed]
    have h : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
      funext i
      rw [initialRows, posAt_index]
    rw [h, top_word, packed_sign e]
  have h := d.derivative (volumeBra n)
  simp_rw [top] at h
  exact h.unique (hasDerivAt_const _ _)

theorem skew {β : ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity β (γ t) ≠ 0)
    (i j : Slot n) : A i j = -A j i := by
  apply (d i j).unique
  apply (d j i).neg.congr_of_eventuallyEq
  filter_upwards [h] with t ht
  have hs := skew_majorana β (γ t) m ht (slotOrder n j) (slotOrder n i)
  simpa only [orderedMatrix, Equiv.symm_apply_apply] using hs

end Along
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Along
#print axioms XuGap.Sprint01.Along.wordDiff
#print axioms XuGap.Sprint01.Along.ketDiff
#print axioms XuGap.Sprint01.Along.velocity
#print axioms XuGap.Sprint01.Along.derivative
#print axioms XuGap.Sprint01.Along.velocityTop
#print axioms XuGap.Sprint01.Along.skew
