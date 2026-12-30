import Paper.SelectedMinor
import Paper.ChiralBound
import Paper.Block

/-! # The index is visible in the support of the positive coefficients

The Ginsparg–Wilson equation makes D-P an intertwiner. If the
coefficient of a chosen set of pairs is nonzero, that intertwiner is
invertible and forces the two chiral charges to agree. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

lemma trace_eq {n : Type} [Fintype n] [DecidableEq n] (D G P : Matrix n n ℂ)
    (h : G*D+D*G=2 • (D*G*D)) (g : G*P=P*G) (p : P*P=P)
    (t : G.trace=0) (u : (D-P).det≠0) :
    (G*(1-D)).trace=(G*P).trace := by
  have q : P*G*P=P*G := by rw [mul_assoc,g,← mul_assoc,p]
  let A := G*D+G*D-G
  let B := G-P*G-P*G
  have e : (D-P)*A=B*(D-P) := by
    rw [two_smul] at h
    unfold A B
    linear_combination (norm:=noncomm_ring) -h + g - 2*q
  have v := isUnit_iff_ne_zero.mpr u
  have d : trace A=trace B := by
    have r := congrArg (fun M => trace (M*(D-P)⁻¹)) e
    rwa [trace_mul_cycle,nonsing_inv_mul _ v,one_mul,mul_assoc,mul_nonsing_inv _ v,
      mul_one] at r
  simp only [A,B,trace_add,trace_sub,t,← g] at d
  rw [Matrix.mul_sub,mul_one,trace_sub,t]
  linear_combination -d/2

lemma mask_trace (s : Finset (Pair N)) :
    trace (onSpin gammaFive * mask (pairs N) s) =
    2 * ∑ j ∈ s, (if j.2.2 then (1:ℂ) else -1) := by
  rw [Matrix.trace,← Equiv.sum_comp (pairs N),Fintype.sum_prod_type]
  let f (j : Pair N) := if j.2.2 then (1:ℂ) else -1
  have e (j : Pair N) : (∑ b : Bool, (onSpin gammaFive * mask (pairs N) s : FieldOp N)
      ((pairs N) (j,b)) ((pairs N) (j,b))) = if j ∈ s then 2*f j else 0 := by
    simp only [Fintype.sum_bool,mask,Matrix.mul_diagonal,Equiv.symm_apply_apply]
    obtain ⟨x,a,u⟩ := j
    cases u <;> split <;> simp [*,pairs,onSpin,gammaFive,f] <;> norm_num
  simp only [Matrix.diag_apply,e,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
  rfl

theorem support (cut : Lattice N) (V : GaugeField N) (r : Regular V)
    (s : Finset (Pair N)) (h : coefficient cut V s ≠ 0) :
    latticeIndex cut V = 2 * ∑ j ∈ s, (if j.2.2 then (1:ℂ) else -1) := by
  have n : (overlap cut V-mask (pairs N) s).det≠0 := by
    rw [← coefficient_square cut V r]
    exact pow_ne_zero _ h
  have p : mask (pairs N) s * mask (pairs N) s = mask (pairs N) s := by
    rw [mask,diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp
  rw [latticeIndex,chiralGenerator,trace_eq _ _ _ (step02 cut V r).2.2.2.1 (grading s) p
    five_trace n,mask_trace]

theorem selection_rule (cut : Lattice N) (V : GaugeField N) (r : Regular V)
    {k : ℕ} (x : Fin k → Lattice N × Bool) (hx : Function.Injective x)
    (U : GaugeField (N*2)) (h : reading cut V x U ≠ 0) :
    latticeIndex cut V = 2 * ∑ j, (if (x j).2 then (1:ℂ) else -1) := by
  rw [reading_eq cut V x hx] at h
  obtain ⟨a,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have e := support cut V r (pick x a) m
  have f : Function.Injective (fun j => ((x j).1,a j,(x j).2)) := by
    intro i j q
    exact hx (congrArg (fun w : Pair N => (w.1,w.2.2)) q)
  rwa [pick,Finset.sum_image f.injOn] at e

end
end Paper.PairFlip
