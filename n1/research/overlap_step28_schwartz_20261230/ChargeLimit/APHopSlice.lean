import ChargeLimit.APFree
import ChargeLimit.APWilson

/-! Wilson vertex in blocks for a real color potential. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}

lemma skew (f : Sites N) : star (first f) = -first f := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  have hh : star (L b a) = -(L a b) := congrFun (congrFun L_star a) b
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  simp only [first,dye,paint,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,
    apply_ite star,star_zero,star_mul,hh,Complex.star_def,Complex.conj_ofReal]
  by_cases he : x = y
  · subst y
    by_cases hj : s = t <;> simp [hj,Ne.symm,mul_comm]
  simp [he,Ne.symm he]

def strike (i : Fin 4) (z w : Phase) : Block :=
  stepB i (w i • prod 1 L) (-(star (z i) • prod 1 L))
where
  stepB (i : Fin 4) (P Q : Block) :=
    -((1/2:ℝ) • (P+Q)) + spin (gamma i) * ((1/2:ℝ) • (P-Q))

lemma hit_slice (cut : Lattice N) (i : Fin 4) (f : Sites N) (p q : Lattice N)
    {a : ℂ} (h : slice cut (first f) p q = a • prod 1 L) :
    slice cut (hit cut i (first f)) p q =
      a • strike i (frequency p) (frequency q) := by
  have ht : Diagonal cut (star (T cut i)) (fun k => star (frequency k i) • (1:Block)) := by
    intro x y
    rw [s_star,hop cut i y x]
    by_cases e : x = y
    · simp [e,star_smul]
    simp [e,Ne.symm e]
  simp only [hit,step,star_mul,skew,s_add,s_neg,s_scale,s_sub,(on_spin cut _).left_mul,
    (hop cut i).right_mul,ht.left_mul,h,smul_mul_assoc,mul_smul_comm,Matrix.mul_one,
    Matrix.one_mul,mul_neg]
  unfold strike strike.stepB
  simp only [smul_add,smul_sub,smul_neg,Matrix.mul_sub,mul_neg,
    mul_smul_comm,smul_comm (1/2:ℝ) a,smul_comm (frequency q i) a]

end ChargeLimit.Screening
