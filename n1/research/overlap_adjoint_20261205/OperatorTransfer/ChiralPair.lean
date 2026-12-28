import ChiralProjection
import LocalBounds.CompactFields

/-!
# Exact chiral two-point identity on the common domain

The left factor has a common-domain adjoint. The right factor
needs only chirality. There is no large-distance premise.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}


local notation "EndD" => Module.End ℂ D

theorem chiral_commute {U : EndD} {i : Fin 2} (h : q.physical.dotted i false U = 0) :
    Commute (q.physical.bar i) U := by
  rw [Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,gradedAction_even] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))

theorem chiral_vectors (A : Ops D) (B : EndD)
    (ha : ∀ i, q.physical.dotted i false A.act = 0)
    (hb : ∀ i, q.physical.dotted i false B = 0) :
    B s.Ω ∈ chiralCore q ∧ ∀ i, q.physical.Q i (A.dagger.act s.Ω) = 0 := by
  have h₀ (i) : q.physical.Q i s.Ω = 0 := (q.vacuum i).1
  have h₁ (i) : q.physical.bar i s.Ω = 0 := (q.vacuum i).2
  have hx : B s.Ω ∈ chiralCore q := by
    rw [chiral_iff]
    intro i
    rw [← Module.End.mul_apply,(chiral_commute q (hb i)).eq,Module.End.mul_apply,h₁,map_zero]
  have hy (i) : q.physical.Q i (A.dagger.act s.Ω) = 0 := by
    apply ext_inner_right ℂ
    intro v
    rw [q.physical.adj,adjoint_pair,← Module.End.mul_apply,
      ← (chiral_commute q (ha i)).eq,Module.End.mul_apply,← q.physical.adj,
      h₀,inner_zero_left,inner_zero_left]
  exact ⟨hx,hy⟩

theorem chiral_two_point (A : Ops D) (B : EndD)
    (ha : ∀ i, q.physical.dotted i false A.act = 0)
    (hb : ∀ i, q.physical.dotted i false B = 0) :
    ⟪s.Ω,A.act (B s.Ω)⟫_ℂ = ⟪s.Ω,A.act s.Ω⟫_ℂ * ⟪s.Ω,B s.Ω⟫_ℂ := by
  obtain ⟨hx,hy⟩ := chiral_vectors q A B ha hb
  rw [← adjoint_pair,← adjoint_pair A s.Ω s.Ω]
  exact chiral_factor q hx hy

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}
    {l : Λ} {v : ℂ}

theorem scalar_pair (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode v f)
    (f k : hookTests.compact) :
    ⟪s.Ω,(M.fz (encode f)).scalar ((M.fz (encode k)).scalar s.Ω)⟫_ℂ =
      ⟪s.Ω,(M.fz (encode f)).scalar s.Ω⟫_ℂ * ⟪s.Ω,(M.fz (encode k)).scalar s.Ω⟫_ℂ := by
  let U : Ops D := P.read g q.positive hookTests l f +
    (v * ∫ x, (hookTests.val f x : ℂ)) • 1
  have eq : U.act = (M.fz (encode f)).scalar := by
    change (P.read g q.positive hookTests l f).act + (v * ∫ x, (hookTests.val f x : ℂ)) • (1:EndD) = _
    rw [h,scalarTest,sub_add_cancel]
  rw [← eq]
  exact chiral_two_point q U _ (fun i => by rw [eq,FZ.dotted_scalar])
    (fun i => FZ.dotted_scalar _ i)

#print axioms XuGap.EnergyUnits.chiral_commute
#print axioms XuGap.EnergyUnits.chiral_vectors
#print axioms XuGap.EnergyUnits.chiral_two_point
#print axioms XuGap.EnergyUnits.scalar_pair
end EnergyUnits
end XuGap
