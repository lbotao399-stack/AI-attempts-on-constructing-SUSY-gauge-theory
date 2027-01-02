import ExactContacts.StableWindow

/-!
# Identification of the centered holomorphic partition on the original two vacua
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

theorem centered_vacuum (b : Geometry) (P : Bool) (β : ℝ) (z : ℂ) :
    (vacuumLaw b P).reading β z 1 =
      Complex.exp (z * ((mean P b.n β:ℂ) - 6*(b.n:ℂ)^4)) * partition P b.n (β+z) := by
  rw [show z * ((mean P b.n β:ℂ) - 6*(b.n:ℂ)^4) =
    z * (mean P b.n β:ℂ) + -z*(6*(b.n:ℂ)^4) by ring,
    Complex.exp_add,mul_assoc,centered b,←integral_const_mul,reading]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only [Pi.one_apply,multiplier,deviation,one_mul]
  rw [←mul_assoc,←Complex.exp_add,Complex.ofReal_sub,vacuum_average]
  rw [show -z * ((deficit P U:ℂ) - (mean P b.n β:ℂ)) =
    z * (mean P b.n β:ℂ) + -z * (deficit P U:ℂ) by ring]
  rw [one_mul]
  rfl

def Physical (b : Geometry) (P : Bool) (β h ε : ℝ) : Prop :=
  (vacuumLaw b P).Stable β h ε ∧
  ∀ z : ℂ, ‖z‖ ≤ h/2 →
    ‖Complex.exp (z * ((mean P b.n β:ℂ) - 6*(b.n:ℂ)^4)) * partition P b.n (β+z) -
        (mass P b.n β:ℂ)‖ ≤ ε * mass P b.n β ∧
    partition P b.n (β+z) ≠ 0

theorem physical (b : Geometry) (P : Bool)
    (g : (vacuumLaw b P).Stable β h ε) : Physical b P β h ε := by
  refine ⟨g,fun z u => ?_⟩
  obtain ⟨_,a,_,e,_⟩ := g.2 z u
  rw [centered_vacuum,vacuum_Z] at a
  rw [centered_vacuum] at e
  exact ⟨a,right_ne_zero_of_mul e⟩

end TiltLaw

end ExactContacts.Curvature
