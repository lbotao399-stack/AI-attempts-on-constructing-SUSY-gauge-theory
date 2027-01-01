import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exact cancellation of orbital terms in the actual local angular
shell calculation. The separated word pairing keeps arbitrary fixed
spectators; scalar constants have already been removed by the actual
centered quotient (the number on the stress insertion was separately
proved zero by ActualStressLocalLie432). -/
namespace ActualPreRotation
noncomputable section
variable {V Test W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Test] [Module ℂ Test]

abbrev Pairing (V Test : Type*) [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Test] [Module ℂ Test] :=
  V→ₗ[ℂ] (Test→ₗ[ℂ] ℂ)

def shellAction (B : Pairing V Test) (S : Module.End ℂ V)
    (L : Module.End ℂ Test) (v : V) (g : Test) : ℂ :=
  B (S v) g-B v (L g)

def nestedShellAction (B : Pairing V Test)
    (SX SY : Module.End ℂ V) (LX LY : Module.End ℂ Test)
    (v : V) (g : Test) : ℂ :=
  shellAction B SX LX (SY v) g-shellAction B SX LX v (LY g)

/-- Mixed spin/test terms cancel exactly. No field product at coincident
points and no continuum covariance assumption. -/
theorem nested_shell_difference (B : Pairing V Test)
    (SX SY : Module.End ℂ V) (LX LY : Module.End ℂ Test)
    (v : V) (g : Test) :
    nestedShellAction B SX SY LX LY v g-
      nestedShellAction B SY SX LY LX v g =
      B (SX (SY v)-SY (SX v)) g+
      B v (LX (LY g)-LY (LX g)) := by
  simp only [nestedShellAction,shellAction,map_sub,LinearMap.sub_apply]
  ring

/-- The exact orbital sign for pullback vector fields is minus.
If the actual nested angular shell bracket equals the bracket shell,
the surviving separated label equality is precisely the Lie bracket. -/
theorem separated_label_bracket (B : Pairing V Test)
    (SX SY SZ : Module.End ℂ V) (LX LY LZ : Module.End ℂ Test)
    (hOrb : ∀ g,LX (LY g)-LY (LX g)= -LZ g)
    (hShell : ∀ v g,
      nestedShellAction B SX SY LX LY v g-
        nestedShellAction B SY SX LY LX v g=shellAction B SZ LZ v g) :
    ∀ v g,B (SX (SY v)-SY (SX v)-SZ v) g=0 := by
  intro v g
  have h := hShell v g
  rw [nested_shell_difference,hOrb g] at h
  have h' : B (SX (SY v)-SY (SX v)) g + (-B v (LZ g)) =
      B (SZ v) g + (-B v (LZ g)) := by
    simpa only [shellAction,map_neg,sub_eq_add_neg] using h
  have he : B (SX (SY v)-SY (SX v)) g=B (SZ v) g :=
    add_right_cancel h' 
  calc
    _ = B (SX (SY v)-SY (SX v)) g-B (SZ v) g := by
      simp [map_sub]
    _ = 0 := by rw [he,sub_self]

/-- On the actual all-separated-null quotient, all spectator pairings
separate labels. Thus the exact local shell relation yields an equality
of the finite-dimensional label endomorphisms, not merely a matrix
element or a relation up to unknown vacuum numbers. -/
theorem label_lie_from_all_separated (B : W→Pairing V Test)
    (SX SY SZ : Module.End ℂ V) (LX LY LZ : Module.End ℂ Test)
    (hOrb : ∀ g,LX (LY g)-LY (LX g)= -LZ g)
    (hShell : ∀ w v g,
      nestedShellAction (B w) SX SY LX LY v g-
        nestedShellAction (B w) SY SX LY LX v g=shellAction (B w) SZ LZ v g)
    (hSep : ∀ v,(∀ w g,B w v g=0)→v=0) :
    SX*SY-SY*SX=SZ := by
  ext v
  change SX (SY v)-SY (SX v)=SZ v
  have h := hSep (SX (SY v)-SY (SX v)-SZ v) fun w g =>
    separated_label_bracket (B w) SX SY SZ LX LY LZ hOrb (hShell w) v g
  exact sub_eq_zero.mp h

end
end ActualPreRotation
#print axioms ActualPreRotation.nested_shell_difference
#print axioms ActualPreRotation.separated_label_bracket
#print axioms ActualPreRotation.label_lie_from_all_separated
