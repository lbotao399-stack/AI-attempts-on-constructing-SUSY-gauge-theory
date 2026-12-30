import LossPlacement
import TurnColor

/-!
# Two-sided comparison of nonnegative quadratic readings at the three masses
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
variable {p b c r : ℝ}
omit [Fintype κ] [Fintype ι] in
theorem turn_gram (p b : ℝ) (U D : Matrix τ ι ℂ) :
    ((p+2*b:ℝ):ℂ) • ((p:ℂ) • (Uᴴ*U) + ((2*b:ℝ):ℂ) • ((U+D)ᴴ*(U+D))) =
    (((p:ℂ) • U + ((2*b:ℝ):ℂ) • (U+D))ᴴ * ((p:ℂ) • U + ((2*b:ℝ):ℂ) • (U+D))) +
      ((2*p*b:ℝ):ℂ) • (Dᴴ*D) := by
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  push_cast
  module

theorem turn_bound (x : pairCone a) (h : plusFamily f) (q : plusFamily g)
    (hp : 0 < p) (hb : 0 ≤ b) (U D : Matrix τ ι ℂ) :
    p*b/(p+2*b) * sumProbe (mixColumns D f) g a ≤
      p/2 * sumProbe (mixColumns U f) g a + b * sumProbe (mixColumns (U+D) f) g a := by
  have v := congrArg (traceRead a f g) (turn_gram p b U D)
  simp only [traceRead.scale,map_add,traceRead.gram] at v
  have e := sumProbe.nonneg x (h.mix ((p:ℂ) • U + ((2*b:ℝ):ℂ) • (U+D))) q
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < p+2*b)]
  linarith only [v,e]

theorem turn_price (hp : 0 < p) (hb : 0 ≤ b) (hc : 0 ≤ c) (t : p^2 ≤ 4*b*c) :
    p/2 ≤ p*b/(p+2*b) + p*c/(p+2*c) := by
  rw [div_add_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t hp.le]

theorem turn_both (x : pairCone a) (h : plusFamily f) (q : plusFamily g)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (t : p^2 ≤ 4*b*c)
    (U D E : Matrix τ ι ℂ) (same : Dᴴ*D = Eᴴ*E) :
    p/2 * sumProbe (mixColumns D f) g a ≤
      p * sumProbe (mixColumns U f) g a + b * sumProbe (mixColumns (U+D) f) g a +
        c * sumProbe (mixColumns (U+E) f) g a := by
  rcases hp.eq_or_lt with h₀|h₀
  · rw [←h₀,zero_div,zero_mul,zero_mul,zero_add]
    exact add_nonneg (mul_nonneg hb (sumProbe.nonneg x (h.mix _) q))
      (mul_nonneg hc (sumProbe.nonneg x (h.mix _) q))
  have e := turn_bound x h q h₀ hc U E
  rw [←traceRead.gram,←same,traceRead.gram] at e
  have v := mul_le_mul_of_nonneg_right (turn_price h₀ hb hc t) (sumProbe.nonneg x (h.mix D) q)
  linarith only [e,v,turn_bound x h q h₀ hb U D]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.turn_gram
#print axioms XuGap.MagneticGrid.Centered.turn_bound
#print axioms XuGap.MagneticGrid.Centered.turn_price
#print axioms XuGap.MagneticGrid.Centered.turn_both

/-!
# Changing the left triplet basis and computing the three exact increments
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
variable {p b c r : ℝ}
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualU1AdjointAlgebraU01 (Mat3 adMatrix adjoint_unitaryL)
variable {s : ℝ}

theorem sumProbe.unitary (a : State n) (f : ι → Fields n) (g : κ → Fields n)
    [DecidableEq τ] (W : Matrix τ τ ℂ) (hw : Wᴴ*W = 1) (U : Matrix τ ι ℂ) :
    sumProbe (mixColumns (W*U) f) g a = sumProbe (mixColumns U f) g a := by
  rw [←traceRead.gram,conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ Wᴴ,
    hw,Matrix.mul_one,traceRead.gram]

def turnDiff (d : ℝ) (U : Matrix (Fin 3) ι ℂ) (v : SU2) :=
  (d:ℂ) • (colorDelta v * U)

omit [Fintype ι] in
theorem turnDiff.gram (d : ℝ) (U : Matrix (Fin 3) ι ℂ) (v : SU2) :
    (turnDiff d U v)ᴴ * turnDiff d U v =
      ((d^2:ℝ):ℂ) • (Uᴴ * ((colorDelta v)ᴴ * colorDelta v) * U) := by
  simp only [turnDiff,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,Complex.ofReal_pow,Complex.ofReal_mul,sq]

omit [Fintype ι] in
theorem turnDiff.symm (d : ℝ) (U : Matrix (Fin 3) ι ℂ) (v : SU2) :
    (turnDiff d U v⁻¹)ᴴ * turnDiff d U v⁻¹ = (turnDiff d U v)ᴴ * turnDiff d U v := by
  rw [gram,gram,colorDelta.symm]

theorem turnDiff.total (d : ℝ) (e : c^2+s^2=1) (U : Matrix (Fin 3) ι ℂ)
    (f : ι → Fields n) (g : κ → Fields n) (a : State n) :
    (∑ i : Fin 3, sumProbe (mixColumns (turnDiff d U (pauliTurn e i)) f) g a) =
      d^2 * (8*s^2) * sumProbe (mixColumns U f) g a := by
  simp_rw [←traceRead.gram,turnDiff.gram]
  rw [←map_sum,←Finset.smul_sum,←Matrix.sum_mul,←Matrix.mul_sum,pauliTurn.square,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,traceRead.scale,traceRead.scale]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.sumProbe.unitary
#print axioms XuGap.MagneticGrid.Centered.turnDiff.gram
#print axioms XuGap.MagneticGrid.Centered.turnDiff.symm
#print axioms XuGap.MagneticGrid.Centered.turnDiff.total
