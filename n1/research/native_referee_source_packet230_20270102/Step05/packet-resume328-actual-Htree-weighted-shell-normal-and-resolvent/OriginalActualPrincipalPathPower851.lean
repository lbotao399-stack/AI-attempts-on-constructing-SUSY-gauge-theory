import OriginalActualPrincipalGramSpectral851
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Positive path prices of the literal signed principal matrix powers.
Spectral and absolute-path estimates both concern the SAME signed
entry; only the proof-only inverse series may use both. -/
namespace XuGap.ActualPrincipalPathPower851
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

def weightAbs (d:I→I→ℝ)(ρ:ℝ)(A:Matrix I I ℝ):Matrix I I ℝ:=
  fun i j=>|A i j| *Real.exp (ρ*d i j)

omit [Fintype I] [DecidableEq I] in
theorem weightAbsNonneg (d:I→I→ℝ)(ρ:ℝ)(A:Matrix I I ℝ)(i j:I):0≤weightAbs d ρ A i j:=
  mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)

omit [DecidableEq I] in
theorem actualWeightedMultiply (d:I→I→ℝ)(ρ:ℝ)(hρ:0≤ρ)
    (htri:∀ i j k,d i j≤d i k+d k j)(A B:Matrix I I ℝ)(i j:I):
    weightAbs d ρ (A*B) i j≤(weightAbs d ρ A*weightAbs d ρ B) i j:=by
  unfold weightAbs
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _≤(∑ k:I,|A i k*B k j|)*Real.exp (ρ*d i j):=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _=∑ k:I,|A i k*B k j| *Real.exp (ρ*d i j):=by rw [Finset.sum_mul]
    _≤∑ k:I,((|A i k| *Real.exp (ρ*d i k))*(|B k j| *Real.exp (ρ*d k j))):=by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have hx:Real.exp (ρ*d i j)≤Real.exp (ρ*d i k)*Real.exp (ρ*d k j):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (htri i j k) hρ]
      calc
        _≤(|A i k| *|B k j|)*(Real.exp (ρ*d i k)*Real.exp (ρ*d k j)):=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _=_:=by ring

theorem actualPositivePower (T:Matrix I I ℝ)(hT:∀ i j,0≤T i j)(n:ℕ)(i j:I):0≤(T^n) i j:=by
  induction n generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (ih i k) (hT k j))

theorem actualWeightedPowers (d:I→I→ℝ)(ρ:ℝ)(hρ:0≤ρ)
    (hzero:∀ i,d i i=0)(htri:∀ i j k,d i j≤d i k+d k j)
    (T:Matrix I I ℝ)(n:ℕ)(i j:I):
    weightAbs d ρ (T^n) i j≤((weightAbs d ρ T)^n) i j:=by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,weightAbs,Matrix.one_apply]
    split
    · rename_i h
      subst j
      simp [hzero]
    · simp
  | succ n ih =>
    calc
      _≤(weightAbs d ρ (T^n)*weightAbs d ρ T) i j:=by
        rw [pow_succ]
        exact actualWeightedMultiply d ρ hρ htri _ _ i j
      _≤((weightAbs d ρ T)^n*weightAbs d ρ T) i j:=by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (ih i k) (weightAbsNonneg d ρ T k j))
      _=_:=by rw [pow_succ]

theorem actualPositiveRowPowers (T:Matrix I I ℝ)(B:ℝ)(hB:0≤B)
    (hT:∀ i j,0≤T i j)(hrow:∀ i,∑ j:I,T i j≤B)
    (n:ℕ)(i:I):∑ j:I,(T^n) i j≤B^n:=by
  induction n generalizing i with
  | zero => simp [pow_zero,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      _=∑ k:I,(T^n) i k*(∑ j:I,T k j):=by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _≤∑ k:I,(T^n) i k*B:=Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hrow k) (actualPositivePower T hT n i k))
      _=(∑ k:I,(T^n) i k)*B:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (ih i) hB

theorem actualEntryWeightedPower (d:I→I→ℝ)(ρ B:ℝ)(hρ:0≤ρ)(hB:0≤B)
    (hzero:∀ i,d i i=0)(htri:∀ i j k,d i j≤d i k+d k j)
    (T:Matrix I I ℝ)(hrow:∀ i,∑ j:I,weightAbs d ρ T i j≤B)
    (n:ℕ)(i j:I): |(T^n) i j|≤B^n*Real.exp (-ρ*d i j):=by
  have hw:=actualWeightedPowers d ρ hρ hzero htri T n i j
  have hnon:=weightAbsNonneg d ρ T
  have hentry:((weightAbs d ρ T)^n) i j≤∑ k:I,((weightAbs d ρ T)^n) i k:=
    Finset.single_le_sum (fun k _=>actualPositivePower _ hnon n i k) (Finset.mem_univ j)
  have hpow:=actualPositiveRowPowers _ B hB hnon hrow n i
  have hh:=hw.trans (hentry.trans hpow)
  change |(T^n) i j| * Real.exp (ρ*d i j)≤B^n at hh
  have hp:=mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-ρ*d i j))
  rw [mul_assoc,←Real.exp_add,show ρ*d i j + -ρ*d i j=0 by ring,Real.exp_zero,mul_one] at hp
  exact hp

theorem actualOpEntry (A:Matrix I I ℝ)(i j:I):|(A i j)|≤‖A‖:=by
  let v:EuclideanSpace ℝ I:=EuclideanSpace.single j 1
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.single,PiLp.norm_single]
  have h:=A.l2_opNorm_mulVec v
  let w:EuclideanSpace ℝ I:=(EuclideanSpace.equiv I ℝ).symm (A *ᵥ v)
  have hw:‖w‖≤‖A‖:=by
    change ‖w‖≤_ at h
    simpa only [hv,mul_one] using h
  have hwi:w i=A i j:=by
    dsimp [w,v,EuclideanSpace.single]
    simp
  have hi:=PiLp.norm_apply_le w i
  rw [hwi,Real.norm_eq_abs] at hi
  exact hi.trans hw

theorem actualSameSignedPowerBoth (d:I→I→ℝ)(ρ B q:ℝ)(hρ:0≤ρ)(hB:0≤B)
    (hzero:∀ i,d i i=0)(htri:∀ i j k,d i j≤d i k+d k j)
    (T:Matrix I I ℝ)(hrow:∀ i,∑ j:I,weightAbs d ρ T i j≤B)
    (n:ℕ)(hSpectral:‖T^n‖≤q^n)(i j:I):
    |(T^n) i j|≤min (q^n) (B^n*Real.exp (-ρ*d i j)):=
  le_min ((actualOpEntry (T^n) i j).trans hSpectral)
    (actualEntryWeightedPower d ρ B hρ hB hzero htri T hrow n i j)

end
end XuGap.ActualPrincipalPathPower851
#print axioms XuGap.ActualPrincipalPathPower851.actualWeightedMultiply
#print axioms XuGap.ActualPrincipalPathPower851.actualPositivePower
#print axioms XuGap.ActualPrincipalPathPower851.actualWeightedPowers
#print axioms XuGap.ActualPrincipalPathPower851.actualPositiveRowPowers
#print axioms XuGap.ActualPrincipalPathPower851.actualEntryWeightedPower
#print axioms XuGap.ActualPrincipalPathPower851.actualOpEntry
#print axioms XuGap.ActualPrincipalPathPower851.actualSameSignedPowerBoth
