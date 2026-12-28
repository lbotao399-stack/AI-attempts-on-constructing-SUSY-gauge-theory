import LocalBounds.CompactAction
import LocalBounds.MeanComparison
import LocalBounds.ScalarComparison
/-! The first and scalar observations need only compact comparisons.
The admissible sets of angles need not even be the same for the two. -/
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

attribute [local instance] mean_finite
variable {I : Type} {P : Separated I V} {fp : FinitePart} {poly : tensorOrbits A}

def Compose.firstCompact (P : Separated I V) (Y : I → ℝ → firstForm ℂ)
    (poly : tensorOrbits A) : Prop :=
  (∀ k : SU2, meanComparison P Y (A k.val).toLinearMap
    (spinorProduct (k.val : Mat2)) (dottedImage k.val)) ∧
  ∃ᶠ t in 𝓝[≠] (0 : ℝ), meanComparison P Y (complexLab poly north_direction (imagAngle t))
    (complexColumn (imagAngle t)) (complexColumn (imagAngle t))

def Compose.scalarCompact (P : Separated I V) (Y : I → ℝ → ℂ)
    (one : V) (v : ℂ) (poly : tensorOrbits A) : Prop :=
  (∀ k : SU2, scalarComparison P Y one v (A k.val).toLinearMap) ∧
  ∃ᶠ t in 𝓝[≠] (0 : ℝ), scalarComparison P Y one v
    (complexLab poly north_direction (imagAngle t))

theorem Compose.compact_measured_mean {Y : I → ℝ → firstForm ℂ}
    (fit : basisFit P (meanInput Y)) (law : firstCompact P Y poly) :
    ∃ (n : ℕ) (d : Fin n → ℝ → ℂ) (X : Fin n → firstForm V),
      meanRemainder P d X (meanSample Y) ∧ ∀ k, firstTensor A (X k) := by
  obtain ⟨W,e⟩ := mean_table fit
  refine ⟨W.n,W.c,fittedMeanColumn e,measured_mean_tail e,fun j =>
    compact_first (poly:=poly) (fun k => measured_mean_action e (law.1 k) j) ?_⟩
  exact law.2.mono fun _ h => measured_mean_action e h j

theorem Compose.compact_measured_chiral {Y : I → ℝ → ℂ} (fit : localFit P Y)
    (law : scalarCompact P Y one v poly)
    (tested : ∃ ψ, ∀ j, fp.value (Y j) - v^2 * P.eval j one = P.eval j (M.bar 1 ψ)) :
    ∃ Φ : AngularWord P Unit, Φ.test () = Y ∧
      (∀ r, A r (Φ.part fp () - v^2 • one) = Φ.part fp () - v^2 • one) ∧
      ∃ ψ, M.bar 1 ψ = Φ.part fp () - v^2 • one := by
  obtain ⟨Φ,e⟩ := fitted_scalar fit
  obtain ⟨ψ,p⟩ := tested
  refine ⟨Φ,e,compact_invariant (poly:=poly) (fun k => measured_scalar_action e (law.1 k) fp)
    (law.2.mono fun _ h => measured_scalar_action e h fp),ψ,?_⟩
  symm
  apply measured_scalar
  rw [e]
  exact p

#print axioms XuGap.Compose.compact_measured_mean
#print axioms XuGap.Compose.compact_measured_chiral
end XuGap
