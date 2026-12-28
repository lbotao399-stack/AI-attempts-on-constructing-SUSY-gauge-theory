import XuGap.MagneticWilson

/-!
# A negative monodromy for every adjoint colour

At the twisted flat field each colour sees at least one negative
circle. This computes the full period of the actual shifts at every
starting site, including when the circle has just one point.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem seamCircle_period (f : ZMod n → ℕ → ℂ)
    (h : ∀ t k, f t (k + 1) = (if t + 1 = 0 then -1 else 1) * f (t + 1) k)
    (t : ZMod n) : f t n = -f t 0 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have shift (s : ℕ) (hs : s < n) (l : ℕ) : f 0 (l+s) = f s l := by
    induction s generalizing l with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ s ih =>
      have hs' : (s : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hz
        have hv := ZMod.val_natCast_of_lt hs
        rw [hz, ZMod.val_zero] at hv
        exact (Nat.succ_ne_zero _ hv.symm).elim
      rw [show l + s.succ = l+1+s by omega, ih (Nat.lt_of_succ_lt hs), h, if_neg hs',
        one_mul, Nat.cast_succ]
  have last (l : ℕ) : f 0 (l+n) = -f 0 l := by
    have he : ((n-1 : ℕ) : ZMod n) + 1 = 0 := by
      rw [← Nat.cast_succ, show (n - 1).succ = n by omega, ZMod.natCast_self]
    rw [show l + n = l+1+(n-1) by omega, shift _ (by omega), h, if_pos he, he, neg_one_mul]
  have ht (l : ℕ) : f 0 (l+t.val) = f t l := by
    simpa only [ZMod.natCast_zmod_val] using shift t.val (ZMod.val_lt _) l
  rw [← ht, ← ht, Nat.add_comm n, last, zero_add]

def negativeAxis (a : Fin 3) : Fin 4 := if a = 0 then 1 else 0

omit [NeZero n] in
theorem magneticLink_negative (x : BoxSite n) (a : Fin 3) (v : Fin 3 → ℂ) :
    (adjColor (magneticBox n (x,negativeAxis a)) *ᵥ v) a =
      spinSeam x (negativeAxis a) * v a := by
  unfold magneticBox spinSeam
  split
  · fin_cases a <;> simp [negativeAxis, colourTurn_matrix, secondTurn_matrix, mulVec,
      dotProduct, Fin.sum_univ_three]
  · rw [adjColor_one, one_mulVec, one_mul]

theorem magneticStep_negative (v : FullSlot n → ℂ) (s : ChiralPair) (x : BoxSite n) (a : Fin 3) :
    (magneticShift (magneticBox n) (negativeAxis a) *ᵥ v) (s,x,a) =
      spinSeam x (negativeAxis a) * v (s,nextSite x (negativeAxis a),a) := by
  rw [magneticShift, identity_kronecker_edge]
  simp only [plainShift, edgeMatrix_mulVec, id_eq, magneticLink_negative]

theorem magneticPeriod_negative (v : FullSlot n → ℂ) (s : ChiralPair) (x : BoxSite n) (a : Fin 3) :
    (magneticShift (magneticBox n) (negativeAxis a) ^ n *ᵥ v) (s,x,a) = -v (s,x,a) := by
  let i := negativeAxis a
  let T := magneticShift (magneticBox n) i
  let f : ZMod n → ℕ → ℂ := fun t k => (T ^ k *ᵥ v) (s,Function.update x i t,a)
  have h (t : ZMod n) (k : ℕ) :
      f t (k+1) = (if t + 1 = 0 then -1 else 1) * f (t+1) k := by
    rw [show f t (k+1) = (T *ᵥ (T^k *ᵥ v)) (s,Function.update x i t,a) by
      rw [mulVec_mulVec, ← pow_succ']]
    simp only [T, i, magneticStep_negative, spinSeam, Function.update_self, nextSite_update, f]
  simpa only [f, T, i, Function.update_eq_self, pow_zero, one_mulVec] using
    seamCircle_period f h (x i)

end XuGap

#print axioms XuGap.seamCircle_period
#print axioms XuGap.magneticLink_negative
#print axioms XuGap.magneticStep_negative
#print axioms XuGap.magneticPeriod_negative
