import XuGap.Sprint01LegCount
import XuGap.Sprint01KetIdentification

/-!
# Uniform derivative of the actual W-first pair and triple

The coefficient r=1-m on the four-field term is external to the
ordered Berezin sum. It comes from differentiating D_m in a gauge
direction at fixed m. No replacement of the physical fields by
independent row variables is assumed.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ} [NeZero n] {β : ℝ} {U : Config n}

omit [NeZero n] in
def twoBlade (w i : Slot n) := blade ![unitRow w, unitRow i]
omit [NeZero n] in
def fourBlade (w i j k : Slot n) := blade ![unitRow w, unitRow i, unitRow j, unitRow k]

omit [NeZero n] in
def fourRead (V : Ket (Slot n)) (A : Slot n → Slot n → ℂ) (w i : Slot n) : ℂ :=
  contract A (fun j k => V (fourBlade w i j k))

theorem pairRead (e : Even n) (V : Ket (Slot n)) (w i : Slot n)
    (h : (measured e).N w i = 0) :
    V (twoBlade w i) = -(measured e).pair V w i := by
  rw [twoBlade, raw_ordered e, Complex.I_sq, neg_one_mul]
  have hv := (measured e).orderedTwo w i V
  rw [h, zero_mul, add_zero] at hv
  exact congrArg Neg.neg hv

theorem contractionRead (e : Even n) (V : Ket (Slot n)) (A B : Slot n → Slot n → ℂ)
    (w i : Slot n) (h : (measured e).N w i = 0) (hk : Kernel (measured e).N A B) :
    let d := measured e
    fourRead V A w i = contract A (d.four V w i) - singleRow B (d.pair V) w i -
      2 * dotRow B w (d.pair V i) - 2 * dotRow B w (d.N i) * d.L V := by
  let d := measured e
  have h₄ (j k : Slot n) : V (fourBlade w i j k) =
      d.four V w i j k + Readout.singles d.N (d.pair V) w i j k +
        Readout.pf4 d.N w i j k * d.L V := by
    rw [fourBlade, raw_ordered e, show Complex.I ^ 4 = 1 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, one_mul,
      fourList, actWord_cons, actWord_cons, actWord_cons, actWord_cons, emptyWord,
      ← measuredColumn e, ← measuredColumn e, ← measuredColumn e, ← measuredColumn e]
    exact d.orderedFour w i j k V
  have hc := hk.reduceFour (d.pair V) (d.four V w i) (d.L V) 1 w i h
  simp only [one_pow, one_mul, mul_one] at hc
  unfold fourRead
  simp_rw [h₄]
  exact hc

theorem contactRead (e : Even n) (V : Ket (Slot n)) (A B : Slot n → Slot n → ℂ)
    (w i : Slot n) (h : (measured e).N w i = 0) (hk : Kernel (measured e).N A B)
    (E q : ℂ) :
    E * V (twoBlade w i) + q * fourRead V A w i = (pack (measured e) V A B w i E q).field 1 := by
  rw [pairRead e V w i h, contractionRead e V A B w i h hk]
  simp only [pack, Rows.field]
  ring

def orderedInsertion (U : Config n) (A : Slot n → Slot n → ℂ) (w i : Slot n)
    (E q : ℂ) (m : ℝ) :=
  E * fieldWord U m 2 ![unitRow w,unitRow i] + (1-(m:ℂ)) *
    (q * contract A (fun j k => fieldWord U m 4 ![unitRow w,unitRow i,unitRow j,unitRow k]))

theorem fourDerivative (U : Config n) (A : Slot n → Slot n → ℂ) (w i : Slot n) :
    HasDerivAt (fun m => fourRead (fieldKet U m) A w i) (fourRead (dotKet U) A w i) 0 := by
  unfold fourRead contract
  exact HasDerivAt.sum fun k _ => HasDerivAt.sum fun j _ =>
    (ketDerivative U (fourBlade w i j k)).const_mul (A j k)

theorem orderedAtZero (e : Even n) (U : Config n) (A B : Slot n → Slot n → ℂ)
    (w i : Slot n) (h : (measured e).N w i = 0) (hk : Kernel (measured e).N A B)
    (E q : ℂ) :
    orderedInsertion U A w i E q 0 = (pack (measured e) (original U) A B w i E q).field 1 := by
  rw [← contactRead e _ _ _ _ _ h hk]
  simp only [orderedInsertion, twoBlade, fourRead, fourBlade, original, masslessTuning,
    field_read, Complex.ofReal_zero, sub_zero, one_mul]

theorem orderedTangent (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (A B : Slot n → Slot n → ℂ) (w i : Slot n) (h : (measured e).N w i = 0)
    (hk : Kernel (measured e).N A B) (E q : ℂ) :
    let x := pack (measured e) (original U) A B w i E q
    let dx := pack (measured e) (uniformMark n (original U)) A B w i E q
    HasDerivAt (orderedInsertion U A w i E q)
      (-x.field 1 - dx.active + x.opposite + x.farPrime dx) 0 := by
  have hd := ((ketDerivative U (twoBlade w i)).const_mul E).add
    ((realAxis.const_sub 1).mul ((fourDerivative U A w i).const_mul q))
  rw [ketIdentification e ha] at hd
  simp only [Complex.ofReal_zero, sub_zero, one_mul, neg_one_mul, ← add_sub_assoc,
    add_comm (-(_ * _))] at hd
  have hi : orderedInsertion U A w i E q = fun m : ℝ =>
      E * fieldKet U m (twoBlade w i) + (1-(m:ℂ)) * (q * fourRead (fieldKet U m) A w i) := by
    funext m
    simp only [orderedInsertion, twoBlade, fourRead, fourBlade, field_read]
  dsimp only
  rw [hi]
  convert hd using 1
  have hv := contactRead e (massGenerator n (original U)) A B w i h hk E q
  rw [countPacked] at hv
  have hu := contactRead e (original U) A B w i h hk E q
  rw [pairRead e _ _ _ h] at hu
  change E * (-(measured e).pair (original U) w i) +
    q * fourRead (fieldKet U 0) A w i = _ at hu
  unfold liveLoss Rows.field at hv
  unfold Rows.field at hu
  simp only [Rows.field, Rows.active, Rows.opposite, Rows.farPrime, pack] at hu hv ⊢
  linear_combination hu - hv

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.twoBlade
#print axioms XuGap.Sprint01.fourBlade
#print axioms XuGap.Sprint01.fourRead
#print axioms XuGap.Sprint01.pairRead
#print axioms XuGap.Sprint01.contractionRead
#print axioms XuGap.Sprint01.contactRead
#print axioms XuGap.Sprint01.orderedInsertion
#print axioms XuGap.Sprint01.fourDerivative
#print axioms XuGap.Sprint01.orderedAtZero
#print axioms XuGap.Sprint01.orderedTangent
