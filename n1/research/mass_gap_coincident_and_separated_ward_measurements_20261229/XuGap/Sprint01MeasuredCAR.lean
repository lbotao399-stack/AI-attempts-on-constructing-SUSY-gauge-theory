import XuGap.FockWords
import XuGap.EquationUnits

/-!
# The physical column and the ordered two- and four-source coefficients

The contact column T is already signed: T = -C⁻¹ X†. The mixed bracket
with X on the left has coefficient N_ab = (C⁻¹)_ab. The field value
has one further minus sign for two slots, and a plus sign for four.
-/
noncomputable section
namespace XuGap.Sprint01
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

structure Readout (I V : Type) [AddCommGroup V] [Module ℂ V] where
  X : I → Module.End ℂ V
  T : I → Module.End ℂ V
  L : V →ₗ[ℂ] ℂ
  N : I → I → ℂ
  kill : ∀ a v, L (T a v) = 0
  move : ∀ a b v, X a (T b v) = N a b • v - T b (X a v)

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

namespace Readout
variable (d : Readout I V)

def col (a : I) : Module.End ℂ V := d.X a + d.T a

def pair (v : V) (a b : I) : ℂ := d.L (d.X a (d.X b v))

def four (v : V) (a b c e : I) : ℂ := d.L (d.X a (d.X b (d.X c (d.X e v))))

theorem front (a : I) (v : V) : d.L (d.col a v) = d.L (d.X a v) := by
  rw [col, LinearMap.add_apply, map_add, d.kill, add_zero]

theorem afterOne (a b : I) (v : V) :
    d.L (d.X a (d.col b v)) = d.L (d.X a (d.X b v)) + d.N a b * d.L v := by
  rw [col, LinearMap.add_apply, map_add, map_add, d.move, map_sub, d.kill, sub_zero,
    map_smul, smul_eq_mul]

theorem afterTwo (a b c : I) (v : V) :
    d.L (d.X a (d.X b (d.col c v))) =
    d.L (d.X a (d.X b (d.X c v))) + d.N b c * d.L (d.X a v) -
    d.N a c * d.L (d.X b v) := by
  simp only [col, LinearMap.add_apply, map_add, d.move, map_sub, map_smul,
    d.kill, smul_eq_mul]
  ring

theorem afterThree (a b c e : I) (v : V) :
    d.L (d.X a (d.X b (d.X c (d.col e v)))) =
    d.four v a b c e + d.N c e * d.pair v a b - d.N b e * d.pair v a c +
    d.N a e * d.pair v b c := by
  simp only [col, LinearMap.add_apply, map_add, d.move, map_sub, map_smul,
    d.kill, smul_eq_mul, pair, four]
  ring

theorem orderedTwo (a b : I) (v : V) :
    d.L (d.col a (d.col b v)) = d.pair v a b + d.N a b * d.L v := by
  rw [d.front, d.afterOne, pair]

/-- All three pairings of two contacts, including the crossing sign. -/
def pf4 (N : I → I → ℂ) (a b c e : I) : ℂ :=
  N a b * N c e - N a c * N b e + N a e * N b c

def singles (N P : I → I → ℂ) (a b c e : I) : ℂ :=
  N a b * P c e - N a c * P b e + N a e * P b c +
  N b c * P a e - N b e * P a c + N c e * P a b

theorem orderedFour (a b c e : I) (v : V) :
    d.L (d.col a (d.col b (d.col c (d.col e v)))) =
    d.four v a b c e + singles d.N (d.pair v) a b c e +
      pf4 d.N a b c e * d.L v := by
  rw [d.front, d.afterOne, d.afterTwo, d.afterThree, d.orderedTwo,
    d.afterOne, d.afterOne]
  unfold singles pf4 pair
  ring

/-- Moving each left source past the preceding fields gives i² and i⁴.
The scaling preserves every mixed bracket while rescaling the live slots. -/
def scale (t : ℂ) (ht : t ≠ 0) : Readout I V where
  X a := t • d.X a
  T a := t⁻¹ • d.T a
  L := d.L
  N := d.N
  kill a v := by simp [d.kill]
  move a b v := by
    simp only [LinearMap.smul_apply, map_smul, d.move, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_smul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

theorem rootsTwo (t : ℂ) (ht : t ≠ 0) (a b : I) (v : V) :
    Complex.I ^ 2 * d.L ((d.scale t ht).col a ((d.scale t ht).col b v)) =
      -(t^2 * d.pair v a b + d.N a b * d.L v) := by
  rw [Complex.I_sq, neg_one_mul, show d.L = (d.scale t ht).L from rfl,
    (d.scale t ht).orderedTwo]
  simp only [scale, pair, LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

theorem rootsFour (t : ℂ) (ht : t ≠ 0) (a b c e : I) (v : V) :
    let u := d.scale t ht
    Complex.I ^ 4 * d.L (u.col a (u.col b (u.col c (u.col e v)))) =
      (t^2)^2 * d.four v a b c e + t^2 * singles d.N (d.pair v) a b c e +
        pf4 d.N a b c e * d.L v := by
  dsimp only
  rw [show Complex.I ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num,
    one_mul, show d.L = (d.scale t ht).L from rfl, (d.scale t ht).orderedFour]
  simp only [scale, singles, pair, four, LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

end Readout

variable {n : ℕ} [NeZero n]

def measured (e : Even n) : Readout (Slot n) (Ket (Slot n)) where
  X a := slotX n (unitRow a)
  T a := slotY n (unitRow a ᵥ* charge)
  L := fockForm (reference n)
  N a b := -charge a b
  kill _ v := reference_creation e _ v
  move a b v := by
    have h := DFunLike.congr_fun (slotXY (unitRow a) (unitRow b ᵥ* charge)) v
    have hN : (unitRow b ᵥ* charge) ⬝ᵥ unitRow a = -charge a b := by
      have hs := congrArg (fun M : Op n => M a b) charge_transpose
      change charge b a = -charge a b at hs
      simpa [unitRow, Matrix.vecMul, dotProduct, Pi.single_apply] using hs
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hN,
      LinearMap.smul_apply, Module.End.one_apply] at h
    exact eq_sub_of_add_eq h

theorem measuredColumn (e : Even n) (a : Slot n) :
    (measured e).col a = originalColumn n (unitRow a) := rfl

theorem originalTwo (e : Even n) (U : Config n) (a b : Slot n) :
    fieldWord U masslessTuning 2 ![unitRow a, unitRow b] =
    -((measured e).pair (original U) a b + (measured e).N a b * (measured e).L (original U)) := by
  rw [original_matrix_element e, Complex.I_sq, neg_one_mul]
  exact congrArg Neg.neg ((measured e).orderedTwo a b (original U))

theorem fourList {α : Type} (a b c d : α) : List.ofFn ![a,b,c,d] = [a,b,c,d] := rfl

theorem emptyWord {α : Type} (F : Column α) (v : Ket α) : actWord F [] v = v := rfl

theorem originalFour (e : Even n) (U : Config n) (w a b c : Slot n) :
    let d := measured e
    let v := original U
    fieldWord U masslessTuning 4 ![unitRow w, unitRow a, unitRow b, unitRow c] =
      d.four v w a b c + Readout.singles d.N (d.pair v) w a b c +
      Readout.pf4 d.N w a b c * d.L v := by
  dsimp only
  rw [original_matrix_element e, show Complex.I ^ 4 = 1 by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, one_mul]
  rw [fourList, actWord_cons, actWord_cons, actWord_cons, actWord_cons, emptyWord,
    ← measuredColumn e, ← measuredColumn e, ← measuredColumn e, ← measuredColumn e]
  exact (measured e).orderedFour w a b c (original U)

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Readout
#print axioms XuGap.Sprint01.Readout.col
#print axioms XuGap.Sprint01.Readout.pair
#print axioms XuGap.Sprint01.Readout.four
#print axioms XuGap.Sprint01.Readout.front
#print axioms XuGap.Sprint01.Readout.afterOne
#print axioms XuGap.Sprint01.Readout.afterTwo
#print axioms XuGap.Sprint01.Readout.afterThree
#print axioms XuGap.Sprint01.Readout.orderedTwo
#print axioms XuGap.Sprint01.Readout.pf4
#print axioms XuGap.Sprint01.Readout.singles
#print axioms XuGap.Sprint01.Readout.orderedFour
#print axioms XuGap.Sprint01.Readout.scale
#print axioms XuGap.Sprint01.Readout.rootsTwo
#print axioms XuGap.Sprint01.Readout.rootsFour
#print axioms XuGap.Sprint01.measured
#print axioms XuGap.Sprint01.measuredColumn
#print axioms XuGap.Sprint01.originalTwo
#print axioms XuGap.Sprint01.fourList
#print axioms XuGap.Sprint01.emptyWord
#print axioms XuGap.Sprint01.originalFour
