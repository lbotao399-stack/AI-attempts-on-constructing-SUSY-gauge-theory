import XuGap.IntervalCharge

/-!
# The odd Leibniz rule before summing over intermediate bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (a : BandFamily S Q) {b d : ℝ}

def chargedSlice (e : GapScale) (Q : ℝ → H →L[ℂ] H) (p : Bool)
    (D : ℝ → H →L[ℂ] H) (b : ℝ) :=
  bandAct (Q (b*e)) p (D b)

theorem bandAct_sides {X Y U V : H →L[ℂ] H} (hu : X*U = U*Y) (hv : V*X = Y*V)
    (p : Bool) (A : H →L[ℂ] H) :
    bandAct X p (U*A*V) = U*bandAct Y p A*V := by
  have hl : X * (U*A*V) = U * (Y*A) * V := by simp only [← mul_assoc,hu]
  have hr : U*A*V*X = U * (A*Y) * V := by simp only [mul_assoc,hv]
  change rotatedAction X p (U*A*V) = U * rotatedAction Y p A * V
  cases p <;> simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,
    gradedAction_odd,hl,hr,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,sub_mul]

include a in
theorem BandFamily.matrix [CompleteSpace H] (e : GapScale) (p : Bool) (f : TimeTest) (j k : ℕ)
    (h : (1+↑(j+k:ℕ))*e ≤ d) :
    bandAct (Q d) p (lowMatrix S e D f j k) =
    lowMatrix S e (chargedSlice e Q p D) f j k := by
  rw [lowMatrix,lowMatrix,
    ← (bandAct (Q d) p).integral_comp_comm (lowMatrix_integrable S e f j k)]
  apply integral_congr_ae
  filter_upwards with t
  have hj : (1+(j:ℝ))*e ≤ (1+↑(j+k:ℕ))*e :=
    mul_le_mul_of_nonneg_right (by simp) e.property.1.le
  have hk : (1+(k:ℝ))*e ≤ (1+↑(j+k:ℕ))*e :=
    mul_le_mul_of_nonneg_right (by simp) e.property.1.le
  rw [map_smul,polynomialTable,polynomialTable,
    bandAct_sides (a.through e j t hj h).1 (a.through e k (-t) hk h).2]
  rfl

theorem bandAct_product (X A B : H →L[ℂ] H) (p q : Bool) :
    bandAct X (p ^^ q) (A*B) =
      bandAct X p A * B + (if p then -A else A) * bandAct X q B :=
  rotatedAction_product X A B p q

theorem bandAct_right {X V : H →L[ℂ] H} (hv : Commute X V)
    (p : Bool) (A : H →L[ℂ] H) :
    bandAct X p (A*V) = bandAct X p A * V := by
  simpa only [one_mul] using
    bandAct_sides (U := 1) (Commute.one_right X).eq hv.symm.eq p A

#print axioms XuGap.bandAct_sides
#print axioms XuGap.BandFamily.matrix
#print axioms XuGap.bandAct_product
#print axioms XuGap.bandAct_right

end XuGap
