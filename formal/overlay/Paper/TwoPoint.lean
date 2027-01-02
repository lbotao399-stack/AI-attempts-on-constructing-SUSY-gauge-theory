import Paper.Opposite
import Paper.ChiralBound

/-! # The two-point function is a positive sum of squared norms

The identity here is on the invertible locus. Nonnegativity at a
singular gauge field follows separately from the reflection of pairs. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

lemma off_det {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    (fromBlocks 0 B (-Bᴴ) 0).det = B.det * star B.det := by
  let A := (1 : Matrix n n ℂ)
  let L := fromBlocks A 0 (-A) A
  let R := fromBlocks A A 0 A
  have p : det L=1 := by simp [L,A]
  have q : det R=1 := by simp [R,A]
  have h : fromBlocks (0 : Matrix n n ℂ) B (-Bᴴ) 0 =
      fromBlocks B 0 0 Bᴴ * (R * L * R) := by
    simp [R,L,A,fromBlocks_multiply]
  rw [h,det_mul,det_fromBlocks_zero₁₂,det_conjTranspose,det_mul,det_mul,p,q,one_mul,one_mul,mul_one]

variable (x y : Lattice N) (a b : Fin 3) (cut : Lattice N) (V : GaugeField N)
    (r : Regular V) (n : (overlap cut V).det ≠ 0)
include r n

/-- The color-resolved Wick contribution. The orientation of the
two-point function follows from nonnegativity, not a square-root choice. -/
theorem two_color :
    coefficient cut V {(x,a,true),(y,b,false)} =
    gluinoIntegral cut V 0 0 * (row x y a b (propagator (overlap cut V)) : ℂ) := by
  let D := overlap cut V
  let K := propagator D
  let f := both x y a b
  let w := row x y a b K
  have p : 0 ≤ w := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have m := gluino_nonneg cut V r
  have c := positive_term cut V r {(x,a,true),(y,b,false)}
  have sq : coefficient cut V {(x,a,true),(y,b,false)} ^ 2 =
      (gluinoIntegral cut V 0 0 * (w:ℂ)) ^ 2 := by
    rw [coefficient_square cut V r,selected_mask,selected _ n _ (injective x y a b),
      mul_pow,gluino_sq cut V r,massless]
    have d : (1-D⁻¹).submatrix f f = -(K.submatrix f f) := by
      unfold K propagator
      rw [← neg_sub,Matrix.submatrix_neg,Pi.neg_apply,Pi.neg_apply]
    change D.det * ((1-D⁻¹).submatrix f f).det = _
    rw [d,det_neg,off x y a b K (anti cut V r n) (skew cut V r n),
      off_det,block_det _ _ _ _ K (reality cut V r n)]
    norm_num [w,pow_two,D]
  have z : 0 ≤ gluinoIntegral cut V 0 0 * (w:ℂ) := mul_nonneg m (by exact_mod_cast p)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e|e
  · exact e
  · exact le_antisymm (e.le.trans ((neg_nonpos.mpr z).trans z))
      (le_trans (by rwa [e,le_neg_iff_add_nonpos_right,zero_add] at c) c)

omit r n in
def positions : Fin 2 → Lattice N × Bool := ![(x,true),(y,false)]

omit r n in
lemma separate : Function.Injective (positions x y) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [positions]

omit r n in
lemma pair_pick (f : Fin 2 → Fin 3) :
    pick (positions x y) f = {(x,f 0,true),(y,f 1,false)} := by
  ext i
  simp [pick,positions,Fin.exists_fin_two,eq_comm]

theorem two :
    reading cut V (positions x y) (trivialField (N*2)) =
    4 * (gluinoIntegral cut V 0 0 *
      ∑ f : Fin 2 → Fin 3, (row x y (f 0) (f 1) (propagator (overlap cut V)) : ℂ)) := by
  rw [reading_eq _ _ _ (separate x y),Finset.mul_sum (a:=gluinoIntegral _ _ _ _)]
  simp only [pair_pick,two_color _ _ _ _ cut V r n]
  norm_num

end
end Paper.PairFlip
