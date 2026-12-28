import XuGap.SourceTangent
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact rank-two change at any source degree

The quadratic form can be singular on the entire complex line.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {N k r : ℕ}

theorem slotPair_tensor (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    slotPair o A B (vecMulVec u v) = slotWord o A (appendedRows B u v) := by
  unfold slotPair
  simp only [vecMulVec_apply,mul_assoc,← Finset.mul_sum,appendedRows_expand o hn]
  simp_rw [slotWord_flip o hn A B v,mul_neg,Finset.sum_neg_distrib,
    appendedRows_expand o hn]

theorem slotPair_exterior (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    (1/2:ℂ) * slotPair o A B (exteriorPair u v) = slotWord o A (appendedRows B u v) := by
  rw [exteriorPair,slotPair_sub,slotPair_tensor o hn,slotPair_tensor o hn,slotWord_flip o hn A B u v]
  ring

theorem exterior_derivative (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => slotWord o (A + z • exteriorPair u v) B)
      (slotWord o (A + s • exteriorPair u v) (appendedRows B u v)) s := by
  have he (i j : I) : HasDerivAt (fun z : ℂ => (A + z • exteriorPair u v) i j)
      (exteriorPair u v i j) s := by
    simpa only [one_mul] using
      (((hasDerivAt_id' s).mul_const (exteriorPair u v i j)).const_add (A i j))
  have hd := moving_slot o hn (A := fun z => A + z • exteriorPair u v)
    (D := exteriorPair u v) (V := 0) (B := fun _ => B) he
    (fun i j => hasDerivAt_const s (B i j))
  have hz (i : Fin k) (M : CBlock I) : slotWord o M (B.updateRow i ((0 : Matrix (Fin k) I ℂ) i)) = 0 :=
    map_zero (inSlot o hn M B i)
  simpa only [slotPair_exterior o hn,Matrix.zero_apply,Pi.zero_apply,hz,
    Finset.sum_const_zero,zero_add] using hd

omit [Fintype I] [DecidableEq I] in
theorem appendedRows_repeat (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    slotWord o A (appendedRows (appendedRows B u v) u v) = 0 := by
  let i := (Fin.natAdd k (0 : Fin 2)).castAdd 2
  let j := Fin.natAdd (k+2) (0 : Fin 2)
  apply slotWord_repeat o hn A _ (i := i) (j := j)
  · intro he
    have := congrArg Fin.val he
    simp [i,j] at this
  · simp [i,j,appendedRows]

theorem exterior_affine (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) (s : ℂ) :
    slotWord o (A + s • exteriorPair u v) B =
      slotWord o A B + s * slotWord o A (appendedRows B u v) := by
  let f (z : ℂ) := slotWord o (A + z • exteriorPair u v) B
  let g (z : ℂ) := slotWord o (A + z • exteriorPair u v) (appendedRows B u v)
  have dg (z : ℂ) : HasDerivAt g 0 z := by
    simpa only [appendedRows_repeat o hn] using
      exterior_derivative o hn A (appendedRows B u v) u v z
  have hg (z : ℂ) : g z = g 0 := is_const_of_deriv_eq_zero
    (fun x => (dg x).differentiableAt) (fun x => (dg x).deriv) z 0
  have df (z : ℂ) : HasDerivAt f (g 0) z := by
    rw [← hg z]
    exact exterior_derivative o hn A B u v z
  have dh (z : ℂ) : HasDerivAt (fun t => f t - t * g 0) 0 z := by
    simpa only [one_mul,sub_self] using (df z).sub ((hasDerivAt_id' z).mul_const (g 0))
  have he := is_const_of_deriv_eq_zero (fun z => (dh z).differentiableAt)
    (fun z => (dh z).deriv) s 0
  simpa [f,g,sub_eq_iff_eq_add] using he

end XuGap

#print axioms XuGap.slotPair_tensor
#print axioms XuGap.slotPair_exterior
#print axioms XuGap.exterior_derivative
#print axioms XuGap.appendedRows_repeat
#print axioms XuGap.exterior_affine
