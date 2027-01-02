import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact moments of the ACTUAL centered native Site digit of the
original observer. This is a finite geometric coefficient identity,
not an independent random gauge field. -/
noncomputable section
open scoped BigOperators
namespace U07ActualObserverDigitMoments
open XuGap.ActualFiniteSU2OverlapU01

theorem fin_value_sum (L:ℕ):
    (∑ i:Fin L,(i.val:ℝ))=(L:ℝ)*((L:ℝ)-1)/2:=by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem fin_value_square_sum (L:ℕ):
    (∑ i:Fin L,(i.val:ℝ)^2)=(L:ℝ)*((L:ℝ)-1)*(2*(L:ℝ)-1)/6:=by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

/-- Same exact centered offset as original signedBoxDisplacement,
not a continuous uniform variable nor a recentered endpoint. -/
def realDigit (L:ℕ)(i:Fin L):ℝ := (i.val:ℝ)-((L/2:ℕ):ℝ)

theorem half_odd (L:ℕ)(hOdd:L%2=1):
    ((L/2:ℕ):ℝ)=((L:ℝ)-1)/2:=by
  have h:2*(L/2)+1=L:=by omega
  have hh:2*((L/2:ℕ):ℝ)+1=(L:ℝ):=by exact_mod_cast h
  linarith

theorem fin_digit_centered (L:ℕ)(hOdd:L%2=1):
    ∑ i:Fin L,realDigit L i=0:=by
  unfold realDigit
  rw [Finset.sum_sub_distrib,fin_value_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,half_odd L hOdd]
  ring

theorem fin_digit_variance_sum (L:ℕ)(hOdd:L%2=1):
    ∑ i:Fin L,(realDigit L i)^2=(L:ℝ)*((L:ℝ)^2-1)/12:=by
  unfold realDigit
  simp_rw [half_odd L hOdd,sub_sq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,fin_value_square_sum]
  have hc:(∑ i:Fin L,2*(i.val:ℝ)*(((L:ℝ)-1)/2))=
      (∑ i:Fin L,(i.val:ℝ)) * (2*(((L:ℝ)-1)/2)):=by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc,fin_value_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Coordinate projection of the literal 4D Site box. This exact
multiplicity L³ retains the three other independent physical
coordinates; no omission of repeated numerical coordinate values. -/
theorem site_coordinate_sum (L:ℕ)(a:Fin 4)(f:Fin L→ℝ):
    ∑ d:Site L,f (coord d a)=(L:ℝ)^3*(∑ i:Fin L,f i):=by
  fin_cases a
  · change (∑ d:Site L,f d.1)=_
    simp [Fintype.sum_prod_type,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    ring
  · change (∑ d:Site L,f d.2.1)=_
    simp [Fintype.sum_prod_type,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    ring
  · change (∑ d:Site L,f d.2.2.1)=_
    simp [Fintype.sum_prod_type,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    ring
  · change (∑ d:Site L,f d.2.2.2)=_
    simp [Fintype.sum_prod_type,nsmul_eq_mul]
    ring

theorem site_digit_centered (L:ℕ)(hOdd:L%2=1)(a:Fin 4):
    ∑ d:Site L,realDigit L (coord d a)=0:=by
  rw [site_coordinate_sum L a (realDigit L),fin_digit_centered L hOdd,mul_zero]

theorem site_digit_variance (L:ℕ)(hOdd:L%2=1)(a:Fin 4):
    ((L:ℝ)^4)⁻¹*(∑ d:Site L,(realDigit L (coord d a))^2)=((L:ℝ)^2-1)/12:=by
  rw [site_coordinate_sum L a (fun i=>(realDigit L i)^2),fin_digit_variance_sum L hOdd]
  have hL:(L:ℝ)≠0:=by
    have hn:L≠0:=by omega
    exact_mod_cast hn
  field_simp [hL]

#print axioms fin_value_sum
#print axioms fin_value_square_sum
#print axioms fin_digit_centered
#print axioms fin_digit_variance_sum
#print axioms site_coordinate_sum
#print axioms site_digit_centered
#print axioms site_digit_variance
end U07ActualObserverDigitMoments
