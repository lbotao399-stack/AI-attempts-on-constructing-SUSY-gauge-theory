import HeatOPE
import LocalBounds.LineLocal
import LocalBounds.LineCharge
import LocalBounds.ActualLocal
import LocalBounds.WordStrong

/-!
# Testing the same smooth operator against every compact generator and the grading
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

def heatTest (P : PointFamily m Λ) (q : Charges g P.grade) (O : Set Spacetime)
    (i : Bool) (U : Ops D) : Prop :=
  ∀ a (f : hookTests.compact), tsupport (hookTests.val f) ⊆ O →
    P.read g q.positive hookTests a f * U =
      gradePhase (P.parity a) i • (U * P.read g q.positive hookTests a f)

def heatAt (P : PointFamily m Λ) (q : Charges g P.grade) (O : Set Spacetime)
    (p : Bool) (A : Ops D) : Prop :=
  ∀ i U, heatTest P q O i U → heatTest P q O i U.dagger →
    A * U = gradePhase p i • (U * A)

theorem heatAt_add (h : heatAt P q O p A) (k : heatAt P q O p B) :
    heatAt P q O p (A+B) := by
  intro i U a b
  rw [add_mul,mul_add,h i U a b,k i U a b,smul_add]

theorem heatAt_neg (h : heatAt P q O p A) : heatAt P q O p (-A) := by
  intro i U a b
  rw [← neg_one_smul ℂ A,smul_mul_assoc,mul_smul_comm,h i U a b,smul_comm]

theorem heatAt_scaled (h : heatAt P q O p A) (z : ℂ) : heatAt P q O p (z • A) := by
  intro i U a b
  rw [smul_mul_assoc,mul_smul_comm,h i U a b,smul_comm]

theorem heatAt_dagger (h : heatAt P q O p A) : heatAt P q O p A.dagger := by
  intro i U a b
  have e := congrArg Ops.dagger (h i U.dagger b (by rwa [Ops.involution]))
  rw [Ops.reverse,ops_dagger_smul,Ops.reverse,Ops.involution] at e
  have h' : conj (gradePhase p i) = gradePhase i p := by
    cases p <;> cases i <;> simp [gradePhase]
  rw [h'] at e
  exact phase_reverse e

theorem heatAt_lines (ho : IsOpen O) (h : LinePoly P g q.positive O p A) :
    heatAt P q O p A := by
  intro i U k _
  apply phase_reverse
  apply poly_cross g q.positive h
  intro a x f hf
  apply phase_reverse
  apply Subtype.ext
  exact to_time_line g q.positive (P.point a) f hookTests ho
    ⟨_,U.pair⟩ (gradePhase (P.parity a) i)
    (fun w hw => congrArg Ops.act (k a w hw)) x hf

theorem heatAt_limit {Y : ℕ → Ops D} (h : ∀ᶠ j in atTop, heatAt P q O p (Y j))
    (hy : ∀ u v : D, Tendsto (fun j => ⟪u,(Y j).act v⟫_ℂ) atTop (𝓝 ⟪u,A.act v⟫_ℂ)) :
    heatAt P q O p A := by
  intro i U k k'
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,A.act (U.act v)⟫_ℂ = ⟪u,gradePhase p i • U.act (A.act v)⟫_ℂ
  have e (w : D) : ⟪u,U.act w⟫_ℂ = ⟪U.dagger.act u,w⟫_ℂ := by
    rw [U.dagger.pair,Ops.involution]
  rw [inner_smul_right,e]
  refine tendsto_nhds_unique (hy u (U.act v)) (((hy (U.dagger.act u) v).const_mul
    (gradePhase p i)).congr' ?_)
  filter_upwards [h] with j hj
  have eq := congrArg (fun W : Ops D => ⟪u,W.act v⟫_ℂ) (hj i U k k')
  change ⟪u,(Y j).act (U.act v)⟫_ℂ = ⟪u,gradePhase p i • U.act ((Y j).act v)⟫_ℂ at eq
  rw [inner_smul_right,e] at eq
  exact eq.symm

#print axioms XuGap.EnergyUnits.heatAt_add
#print axioms XuGap.EnergyUnits.heatAt_neg
#print axioms XuGap.EnergyUnits.heatAt_scaled
#print axioms XuGap.EnergyUnits.heatAt_dagger
#print axioms XuGap.EnergyUnits.heatAt_lines
#print axioms XuGap.EnergyUnits.heatAt_limit

end EnergyUnits
end XuGap
