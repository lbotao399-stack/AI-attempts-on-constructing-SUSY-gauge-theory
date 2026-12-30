import OddFlat

/-!
# The anticommutator is unchanged along a spacelike translation segment
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance GoT.Deriv Set

def pair (T : Theory) (V W : T.L) (f g : Test) : Module.End ℂ T.U.smooth :=
  T.field V f * T.field W g + T.field W g * T.field V f

theorem exchange (T : Theory) (V W : T.L) (f g : Test) :
    pair T V W f g = pair T W V g f := add_comm _ _

theorem slide_right (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (p : T.par V = -V) (q : T.par W = -W) (e : E4)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, Spacelike f (tr (r • e) g)) :
    pair T V W f (tr e g) = pair T V W f g := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  have a := flat_interval (fun r hr => defect_slope s d V W f g p q v w e r (h r hr))
  simp only [one_smul, zero_smul, tr_zero] at a
  simp only [pair, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_right,
    d.field_star V f _ (Deriv.cj_apply f)]
  exact a

#print axioms OddLocal.pair
#print axioms OddLocal.exchange
#print axioms OddLocal.slide_right
end OddLocal
