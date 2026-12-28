import LocalBounds.RealDual
/-! The dual normalization is performed after regularization.
It does not alter any compactly smeared operator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

theorem Compose.regular_identity (reg : regularOnCore F) : regularFamily F = F := by
  have extP (a b : Point s) (f : a.form = b.form)
      (c : a.cost = b.cost) (n : a.order = b.order) : a = b := by
    cases a
    cases b
    cases f
    cases c
    cases n
    rfl
  have extF (A B : PointFamily m Λ) (g : A.grade = B.grade)
      (p : A.parity = B.parity) (d : A.dual = B.dual) (x : A.point = B.point) : A = B := by
    cases A
    cases B
    cases g
    cases p
    cases d
    cases x
    rfl
  refine extF (regularFamily F) F rfl rfl rfl ?_
  funext i
  refine extP (F.point i).regular (F.point i) ?_ rfl rfl
  exact LinearMap.ext fun u => LinearMap.ext fun v => (reg i u v).symm

theorem Compose.real_regular (reg : regularOnCore F) :
    regularFamily (realFamily F) = realFamily F :=
  regular_identity (F:=realFamily F) reg

theorem Compose.real_read (q : Charges g F.grade) (i : Λ) (f : hookTests.compact) :
    (realFamily F).read g q.positive hookTests i f = F.read g q.positive hookTests i f := rfl

theorem Compose.real_local (loc : F.Local g q.positive hookTests) :
    (realFamily F).Local g q.positive hookTests := loc

theorem Compose.real_cyclic (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic) :
    ((realFamily F).build g q.positive hookTests (real_local (q:=q) loc)).HilbertCyclic := cyclic

#print axioms XuGap.Compose.regular_identity
#print axioms XuGap.Compose.real_regular
#print axioms XuGap.Compose.real_read
#print axioms XuGap.Compose.real_local
#print axioms XuGap.Compose.real_cyclic
end XuGap
