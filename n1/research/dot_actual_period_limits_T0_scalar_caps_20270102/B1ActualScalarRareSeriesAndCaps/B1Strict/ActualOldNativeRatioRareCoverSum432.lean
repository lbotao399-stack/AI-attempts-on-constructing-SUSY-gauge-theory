import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
/-! Original ordered ratio quadratic labels always contain at least one
defect factor. Preserve this mandatory rare factor in the all-depth
vertex-hit cover sum instead of hiding it in a bare summability claim. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioRareCoverSum432(δ B α C:ℝ)
    (hδ:0≤δ)(hB:0≤B)(hsmall:δ*Real.exp (α*C)≤1/4):
    Summable (fun n:ℕ=>((n:ℝ)+3)*δ^(n+1)*B*Real.exp (α*C*((n:ℝ)+2)))∧
      (∑'n:ℕ,((n:ℝ)+3)*δ^(n+1)*B*Real.exp (α*C*((n:ℝ)+2)))≤
        6*δ*B*Real.exp (2*α*C):=by
  let q:=δ*Real.exp (α*C)
  let a:=δ*B*Real.exp (2*α*C)
  have hq:0≤q:=by unfold q;positivity
  have ha:0≤a:=by unfold a;positivity
  have hpow(n:ℕ):(n:ℝ)+3≤3*2^n:=by
    induction n with
    | zero=>norm_num
    | succ n ih=>
      rw [pow_succ,Nat.cast_succ]
      have hN:0≤(n:ℝ):=by positivity
      linarith
  have he(n:ℕ):((n:ℝ)+3)*δ^(n+1)*B*Real.exp (α*C*((n:ℝ)+2))=
      a*(((n:ℝ)+3)*q^n):=by
    unfold a q
    rw [pow_succ,mul_pow,show α*C*((n:ℝ)+2)=(n:ℝ)*(α*C)+2*α*C by ring,
      Real.exp_add,Real.exp_nat_mul]
    ring
  have hdom(n:ℕ):((n:ℝ)+3)*δ^(n+1)*B*Real.exp (α*C*((n:ℝ)+2))≤
      (3*a)*(1/2:ℝ)^n:=by
    rw [he]
    calc
      _≤a*(3*2^n*q^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow n) (pow_nonneg hq _)) ha
      _=(3*a)*(2*q)^n:=by rw [mul_pow];ring
      _≤_:=mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by dsimp [q];linarith) _) (by positivity)
  have hs:Summable (fun n:ℕ=>(3*a)*(1/2:ℝ)^n):=
    (summable_geometric_of_norm_lt_one (by norm_num:‖(1/2:ℝ)‖<1)).mul_left _
  have hf:Summable (fun n:ℕ=>((n:ℝ)+3)*δ^(n+1)*B*Real.exp (α*C*((n:ℝ)+2))):=
    Summable.of_nonneg_of_le (fun _=>by positivity) hdom hs
  refine ⟨hf,(hf.tsum_le_tsum hdom hs).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num:‖(1/2:ℝ)‖<1)]
  unfold a
  ring_nf <;> exact le_rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioRareCoverSum432
