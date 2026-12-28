import XuGap.ProbeWard

/-!
# Cancellation of the two mixed terms on a separated product
-/
noncomputable section
open Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {q r p D : Module.End ℂ V}

variable (Q : ProbeTransfer P₀ L q p) (R : ProbeTransfer P₀ L r p)
    (oddQ : ∀ v, p (q v) = -q (p v)) (oddR : ∀ v, p (r v) = -r (p v))
    (inv : ∀ v, p (p v) = v)
    (br : ∀ v, r (q v) + q (r v) = (2:ℂ) • D v)

include oddQ oddR inv br in
theorem ProbeTransfer.bracket (i : I) :
    ∀ᶠ t in atTop, ∀ v w,
      L (Q.move (R.move i)) t v w + L (R.move (Q.move i)) t v w =
        (2:ℂ) • (L i t (D v) w + L i t v (D w)) := by
  filter_upwards [Q.pair (R.move i), R.pair (Q.move i), Q.pair i, R.pair i] with t h₁ h₂ h₃ h₄
  intro v w
  have e := congrArg (fun y => L i t y w) (br v)
  have b := congrArg (L i t v) (br w)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at e b
  simp only [h₁,h₂,h₃,h₄,oddQ,oddR,inv,map_neg,LinearMap.neg_apply,smul_add]
  apply ContinuousMap.ext
  intro ω
  have j := DFunLike.congr_fun e ω
  have k := DFunLike.congr_fun b ω
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.neg_apply,
    smul_eq_mul] at j k ⊢
  linear_combination j+k

include br in
theorem ProbeTransfer.bracket_one (i : I) (v : V) :
    P₀.eval (Q.move (R.move i)) v + P₀.eval (R.move (Q.move i)) v =
      (2:ℂ) • P₀.eval i (D v) := by
  rw [← Q.one,← R.one,← R.one,← Q.one,← map_add,br,map_smul]

#print axioms XuGap.ProbeTransfer.bracket
#print axioms XuGap.ProbeTransfer.bracket_one

end XuGap
