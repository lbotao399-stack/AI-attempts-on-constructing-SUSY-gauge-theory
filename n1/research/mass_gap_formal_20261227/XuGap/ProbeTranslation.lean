import XuGap.ProbeBracket
import XuGap.ProbeSum

/-!
# Translate the two insertion points using only odd Ward variations
-/
noncomputable section
open Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {q r p D : Module.End ℂ V}

variable (N : ProbeSum P₀ L)
    (Q : ProbeTransfer P₀ L q p) (R : ProbeTransfer P₀ L r p)
    (oddQ : ∀ v, p (q v) = -q (p v)) (oddR : ∀ v, p (r v) = -r (p v))
    (inv : ∀ v, p (p v) = v)
    (br : ∀ v, r (q v) + q (r v) = (2:ℂ) • D v)

theorem probe_half {X : Type} [AddCommGroup X] [Module ℂ X] {x y z : X}
    (h : x+y = (2:ℂ) • z) : (1/2:ℂ) • x + (1/2:ℂ) • y = z := by
  rw [← smul_add,h,smul_smul]
  norm_num

def ProbeSum.translation : ProbeTransfer P₀ L D 1 where
  move i := N.mix (1/2) (1/2) (Q.move (R.move i)) (R.move (Q.move i))
  one i v := by
    rw [N.one]
    exact (probe_half (Q.bracket_one R br i v)).symm
  pair i := by
    filter_upwards [N.pair (1/2) (1/2) (Q.move (R.move i)) (R.move (Q.move i)),
      Q.bracket R oddQ oddR inv br i] with t h e
    intro v w
    rw [h]
    exact probe_half (e v w)

#print axioms XuGap.probe_half

end XuGap
