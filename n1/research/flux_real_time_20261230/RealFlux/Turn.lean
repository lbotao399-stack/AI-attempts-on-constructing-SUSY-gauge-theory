import GoT.Defs
import RealFlux.Core

/-! # The quarter turn

The Euclidean rotation by 90° in the plane of the time and the direction `n` maps the point `(s, x)` to a point with the time `n·x`. It maps
each complex time `z` with `|Re z| < n·x` into the tube. -/

noncomputable section

open scoped Topology ComplexConjugate
open MeasureTheory Filter Set Function Complex Matrix GoT

namespace RealFlux

/-- The point of `ℝ⁴` with the time `p.1` and the space part `p.2`. -/
def e4 (p : Pt) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons p.1 p.2)

@[simp] theorem e4_zero (p : Pt) : e4 p 0 = p.1 := rfl
@[simp] theorem e4_succ (p : Pt) (k : Fin 3) : e4 p k.succ = p.2 k := rfl

theorem e4_add (p q : Pt) : e4 (p + q) = e4 p + e4 q := by
  ext μ; refine Fin.cases ?_ (fun k => ?_) μ <;> rfl

theorem e4_origin : e4 0 = 0 := by ext μ; refine Fin.cases ?_ (fun k => ?_) μ <;> rfl

theorem e4_neg (p : Pt) : e4 (-p) = -e4 p := by
  ext μ; refine Fin.cases ?_ (fun k => ?_) μ <;> rfl

theorem e4_ne {p : Pt} (h : p ≠ 0) : e4 p ≠ 0 := fun e => h <| by
  have a : ∀ μ, e4 p μ = 0 := fun μ => by rw [e]; rfl
  exact Prod.ext (a 0) (funext fun k => a k.succ)

/-- The product in space. -/
def dot (n x : X3) : ℝ := ∑ k, n k * x k

theorem dot_le (n x : X3) (hn : ∑ k, n k ^ 2 = 1) : dot n x ≤ r3 x := by
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n x
  rwa [hn, one_mul] at this

/-- The quarter turn. -/
def turn (n : X3) (p : Pt) : Pt := (dot n p.2, fun k => p.2 k - (dot n p.2 + p.1) * n k)

/-- `1 + i n·σ`. -/
def spin (n : X3) : M2 := !![1 + I * n 2, I * n 0 + n 1; I * n 0 - n 1, 1 - I * n 2]

theorem euc_e4 (p : Pt) : euc (e4 p) = !![(p.1 : ℂ) - I * p.2 2, -I * p.2 0 - p.2 1; -I * p.2 0 + p.2 1, (p.1 : ℂ) + I * p.2 2] := by
  have e0 : (e4 p 1 : ℝ) = p.2 0 := rfl
  have e1 : (e4 p 2 : ℝ) = p.2 1 := rfl
  have e2 : (e4 p 3 : ℝ) = p.2 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [euc, Fin.sum_univ_four, tm, pauli, e0, e1, e2] <;> ring

theorem turn_euc {n : X3} (hn : ∑ k, n k ^ 2 = 1) (p : Pt) : (2 : ℂ) • euc (e4 (turn n p)) = spin n * euc (e4 p) * spin n := by
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at hn; exact_mod_cast hn
  have i2 : I ^ 2 = -1 := I_sq
  have i3 : I ^ 3 = -I := by rw [pow_succ, i2]; ring
  rw [euc_e4, euc_e4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, turn, dot, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [i2, i3] <;> ring_nf
  · linear_combination (p.1 + I * p.2 2 : ℂ) * h
  · linear_combination (I * p.2 0 + p.2 1 : ℂ) * h
  · linear_combination (I * p.2 0 - p.2 1 : ℂ) * h
  · linear_combination (p.1 - I * p.2 2 : ℂ) * h

theorem spin_det {n : X3} (hn : ∑ k, n k ^ 2 = 1) : (spin n).det = 2 := by
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at hn; exact_mod_cast hn
  rw [spin, Matrix.det_fin_two_of]
  linear_combination h - ((n 0 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) * I_sq

theorem spin_star {n : X3} (hn : ∑ k, n k ^ 2 = 1) : spin n * (spin n)ᴴ = (2 : ℂ) • 1 := by
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at hn; exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h - ((n 0 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) * I_sq
  · ring
  · ring
  · linear_combination h - ((n 0 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) * I_sq

/-- `1/√2`. -/
def half : ℂ := ((√2)⁻¹ : ℝ)

theorem half_sq : half * half = 1 / 2 := by
  unfold half
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem half_star : (starRingEnd ℂ) half = half := conj_ofReal _

/-- The two spinor matrices of the quarter turn. -/
def gate (n : X3) : SL2 := if h : ∑ k, n k ^ 2 = 1 then ⟨half • spin n, by
  rw [Matrix.det_smul, Fintype.card_fin, spin_det h, pow_two, half_sq]; norm_num⟩ else 1

theorem gate_val {n : X3} (hn : ∑ k, n k ^ 2 = 1) : (gate n).1 = half • spin n := by simp [gate, hn]

/-- The transposed matrix. -/
def gateT (n : X3) : SL2 := (gate n).transpose

theorem gateT_val (n : X3) : (gateT n).1 = (gate n).1ᵀ := rfl

theorem gate_unitary {n : X3} (hn : ∑ k, n k ^ 2 = 1) : (gate n).1 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, gate_val hn, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    spin_star hn, smul_smul, smul_smul]
  have : half * (star half) * 2 = 1 := by rw [show star half = half from half_star, half_sq]; norm_num
  rw [this, one_smul]

theorem gateT_unitary {n : X3} (hn : ∑ k, n k ^ 2 = 1) : (gateT n).1 ∈ unitaryGroup (Fin 2) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.1 (gate_unitary hn)
  rw [Matrix.mem_unitaryGroup_iff, gateT_val, Matrix.star_eq_conjTranspose]
  have := congrArg Matrix.transpose h
  rw [Matrix.star_eq_conjTranspose, Matrix.transpose_mul, Matrix.transpose_one] at this
  rw [← this]; rfl

theorem gate_euc {n : X3} (hn : ∑ k, n k ^ 2 = 1) (p : Pt) :
    euc (e4 (turn n p)) = (gate n).1 * euc (e4 p) * (gateT n).1ᵀ := by
  rw [gateT_val, Matrix.transpose_transpose, gate_val hn, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← turn_euc hn, smul_smul, half_sq]
  norm_num

end RealFlux
