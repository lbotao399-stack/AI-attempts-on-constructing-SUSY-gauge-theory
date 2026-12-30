import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! Native path registration for original Bands §1,4 and MovingObserver
Angle (2). Distinct choices are kept in the path labels. The first
uniform centered digit represents the actual fine children; subsequent
box displacements shift this bijection. Each actual order choice is
normalized separately. This is not a new observer or guard row. -/
namespace XuGap.ActualMovingPathComposition851
open scoped BigOperators
noncomputable section
variable {I J K D O P R : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype D]
  [Fintype O] [Fintype P] [Fintype R]

section Digit
variable [Nonempty D]
variable (q:R→ℝ)(order:I→D→R→O→ℝ)
def actualDigitWeight (i:I)(d:D)(r:R)(o:O):ℝ :=
  (Fintype.card D:ℝ)⁻¹*q r*order i d r o

theorem actualDigitRow
    (hq:∑ r,q r=1)(ho:∀ i d r,∑ o,order i d r o=1)(i:I):
    ∑ d:D,∑ r:R,∑ o:O,actualDigitWeight q order i d r o=1:=by
  have hd:(Fintype.card D:ℝ)≠0:=by positivity
  have hloc (d:D)(r:R) : (∑ o:O,actualDigitWeight q order i d r o)=(Fintype.card D:ℝ)⁻¹*q r:=by
    simp only [actualDigitWeight]
    rw [←Finset.mul_sum,ho,mul_one]
  simp_rw [hloc]
  have hrem:(∑ r:R,(Fintype.card D:ℝ)⁻¹*q r)=(Fintype.card D:ℝ)⁻¹:=by
    rw [←Finset.mul_sum,hq,mul_one]
  rw [hrem]
  simp [hd,nsmul_eq_mul]

/-- At any fixed later displacement, the literal translated
root/first-digit map is a bijection onto native fine sites. -/
theorem actualDigitColumn
    [DecidableEq K](e:R→(I×D ≃ K))
    (hq:∑ r,q r=1)(ho:∀ i d r,∑ o,order i d r o=1)(z:K):
    (∑ r:R,∑ i:I,∑ d:D,∑ o:O,
      if e r (i,d)=z then actualDigitWeight q order i d r o else 0)=
      (Fintype.card D:ℝ)⁻¹:=by
  classical
  have hlocal(i:I)(d:D)(r:R):
      (∑ o:O,if e r (i,d)=z then actualDigitWeight q order i d r o else 0)=
      if e r (i,d)=z then (Fintype.card D:ℝ)⁻¹*q r else 0:=by
    by_cases hz:e r (i,d)=z
    · simp only [hz,if_true,actualDigitWeight]
      rw [←Finset.mul_sum,ho,mul_one]
    · simp [hz]
  simp_rw [hlocal]
  have ht(r:R):
      (∑ i:I,∑ d:D,if e r (i,d)=z then (Fintype.card D:ℝ)⁻¹*q r else 0)=
      (Fintype.card D:ℝ)⁻¹*q r:=by
    let v: I×D:=(e r).symm z
    have hv:e r v=z:=(e r).apply_symm_apply z
    rw [Finset.sum_eq_single v.1]
    · rw [Finset.sum_eq_single v.2]
      · simp [hv]
      · intro d _ hd
        have hn:e r (v.1,d)≠z:=by
          intro he
          have heq:(v.1,d)=v:=(e r).injective (he.trans hv.symm)
          exact hd (congrArg Prod.snd heq)
        simp [hn]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro d _
      have hn:e r (i,d)≠z:=by
        intro he
        have heq:(i,d)=v:=(e r).injective (he.trans hv.symm)
        exact hi (congrArg Prod.fst heq)
      simp [hn]
    · simp
  simp_rw [ht,←Finset.mul_sum,hq,mul_one]
end Digit

section Compose
variable (p:I→J→O→ℝ)(q:J→K→P→ℝ)
def actualPathWeight (i:I)(j:J)(o:O)(k:K)(r:P):ℝ :=
  p i j o*q j k r

theorem actualJoinedRow
    (hp:∀ i,∑ j:J,∑ o:O,p i j o=1)
    (hq:∀ j,∑ k:K,∑ r:P,q j k r=1)(i:I):
    ∑ j:J,∑ o:O,∑ k:K,∑ r:P,actualPathWeight p q i j o k r=1:=by
  simp_rw [actualPathWeight,←Finset.mul_sum,hq,mul_one,hp]

theorem actualJoinedColumn (b c:ℝ)
    (hp:∀ j,b^4*(∑ i:I,∑ o:O,p i j o)=1)
    (hq:∀ k,c^4*(∑ j:J,∑ r:P,q j k r)=1)(k:K):
    (b*c)^4*(∑ j:J,∑ r:P,∑ i:I,∑ o:O,actualPathWeight p q i j o k r)=1:=by
  simp_rw [actualPathWeight,←Finset.sum_mul]
  calc
    _=∑ j:J,∑ r:P,(b*c)^4*((∑ i:I,∑ o:O,p i j o)*q j k r):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _=∑ j:J,∑ r:P,c^4*q j k r:=by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      calc
        _=c^4*((b^4*(∑ i:I,∑ o:O,p i j o))*q j k r):=by ring
        _=_:=by rw [hp,one_mul]
    _=_:=by simp_rw [←Finset.mul_sum]; exact hq k

variable {V:Type}[AddCommMonoid V][Module ℂ V]
variable (T:I→J→O→V→ₗ[ℂ]V)(U:J→K→P→V→ₗ[ℂ]V)
def actualPathAction {A B H:Type}[Fintype B][Fintype H]
    (p:A→B→H→ℝ)(T:A→B→H→V→ₗ[ℂ]V)(x:B→V)(i:A):V:=
  ∑ j:B,∑ o:H,(p i j o:ℂ) • T i j o (x j)

/-- Exact actual product: transports compose in physical order BEFORE
taking norm or coefficient absolute. Wave factors multiply once. -/
theorem actualJoinedAction (x:K→V)(i:I):
    actualPathAction p T (actualPathAction q U x) i =
    ∑ j:J,∑ o:O,∑ k:K,∑ r:P,
      (actualPathWeight p q i j o k r:ℂ) • T i j o (U j k r (x k)):=by
  simp only [actualPathAction,actualPathWeight,map_sum,map_smul,Finset.smul_sum,smul_smul,Complex.ofReal_mul]

theorem actualWaveProduct (b c σ τ:ℝ):
    (σ*b^2)*(τ*c^2)=(σ*τ)*(b*c)^2:=by ring
end Compose
end
end XuGap.ActualMovingPathComposition851
#print axioms XuGap.ActualMovingPathComposition851.actualDigitRow
#print axioms XuGap.ActualMovingPathComposition851.actualDigitColumn
#print axioms XuGap.ActualMovingPathComposition851.actualJoinedRow
#print axioms XuGap.ActualMovingPathComposition851.actualJoinedColumn
#print axioms XuGap.ActualMovingPathComposition851.actualJoinedAction
#print axioms XuGap.ActualMovingPathComposition851.actualWaveProduct
