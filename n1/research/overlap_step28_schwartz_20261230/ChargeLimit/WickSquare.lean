import ChargeLimit.WickLinear
import ChargeLimit.VacuumFunctional

/-! The four connected expressions obtained by symmetrizing
both pairs give a positive square whenever the vacuum expectation
of the anticommutator vanishes. The scalar identity has no positivity
hypothesis. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Wick
open Cells
variable {T : QuantumTheory} {A A' B B' : Op T}

def excess (M : Op T →ₗ[ℂ] ℂ) (A A' B B' : Op T) : ℂ :=
  fourth M B' A' A B + fourth M B' A' B A + fourth M A' B' A B + fourth M A' B' B A

lemma expand (M : Op T →ₗ[ℂ] ℂ) (A A' B B' : Op T) :
    excess M A A' B B' =
      M ((B'*A'+A'*B') * (A*B+B*A)) - M (B'*A'+A'*B') * M (A*B+B*A) := by
  simp only [excess,fourth,add_mul,mul_add,map_add,mul_assoc]
  ring

lemma square (V : Kinematics T) (ha : Adj A A') (hb : Adj B B')
    (hz : expectation V (A*B+B*A) = 0) :
    (excess (expectation V) A A' B B').re =
      ‖((A*B+B*A) (vacuum V) : T.H)‖^2 := by
  have he := (ha.mul hb).add (hb.mul ha)
  rw [expand,hz,mul_zero,sub_zero]
  exact (congrArg Complex.re (he.symm (vacuum V) ((A*B+B*A) (vacuum V))).symm).trans
    (inner_self_eq_norm_sq (𝕜:=ℂ) _)

structure PairedFree (M : Op T →ₗ[ℂ] ℂ) (f g : Test) : Prop where
  outer : Free M g f f g
  cross : Free M g f g f
  reverse : Free M f g f g
  inner : Free M f g g f

lemma PairedFree.zero {M : Op T →ₗ[ℂ] ℂ} {f g : Test}
    (h : PairedFree M f g) (hf : mirror f = f) (hg : mirror g = g)
    {J K L R : Test → Op T} (hj : OddForm T J) (hk : OddForm T K)
    (hl : OddForm T L) (hr : OddForm T R) :
    excess M (J f) (K f) (L g) (R g) = 0 := by
  rw [excess,h.outer.extend_four hg hf hf hg hr hk hj hl,
    h.cross.extend_four hg hf hg hf hr hk hl hj,h.reverse.extend_four hf hg hf hg hk hr hj hl,
    h.inner.extend_four hf hg hg hf hk hr hl hj,add_zero,add_zero,add_zero]

end ChargeLimit.Physical.Wick
