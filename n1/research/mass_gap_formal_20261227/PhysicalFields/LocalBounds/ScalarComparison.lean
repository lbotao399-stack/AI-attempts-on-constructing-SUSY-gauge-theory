import LocalBounds.FittedSpin
import LocalBounds.ReferenceDescent
/-! A measured local chiral identity is kept explicit.
Only the difference between transformed scalar readings must
vanish at short distance. There is no assumed scalar limit. -/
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

variable {I : Type} {P : Separated I V} {fp : FinitePart} {Y : I → ℝ → ℂ}

def Compose.scalarComparison (P : Separated I V) (Y : I → ℝ → ℂ)
    (one : V) (v : ℂ) (C : Module.End ℂ V) : Prop :=
  ∀ j, ∃ k, (∀ b, P.eval j (C b) = P.eval k b) ∧
    Tendsto (fun t => (Y k t - v^2 * P.eval k one) - (Y j t - v^2 * P.eval j one)) atTop (𝓝 0)

def Compose.measuredInvariant (P : Separated I V) (Y : I → ℝ → ℂ)
    (one : V) (v : ℂ) (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ r, scalarComparison P Y one v (A r).toLinearMap

theorem Compose.measured_scalar_action {Φ : AngularWord P Unit}
    (e : Φ.test () = Y) {C : Module.End ℂ V} (cov : scalarComparison P Y one v C)
    (fp : FinitePart) :
    C (Φ.part fp () - v^2 • one) = Φ.part fp () - v^2 • one := by
  apply P.detects
  intro j
  obtain ⟨k,h,r⟩ := cov j
  rw [h,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← AngularWord.test_part,← AngularWord.test_part,e]
  have p := fp.limit r
  change fp.value ((Y k - fun _ => v^2 * P.eval k one) -
    (Y j - fun _ => v^2 * P.eval j one)) = 0 at p
  rw [map_sub,map_sub,map_sub,sub_eq_zero,fp.limit tendsto_const_nhds,
    fp.limit tendsto_const_nhds] at p
  exact p

theorem Compose.measured_chiral (fit : localFit P Y)
    (law : measuredInvariant P Y one v A)
    (tested : ∃ ψ, ∀ j, fp.value (Y j) - v^2 * P.eval j one = P.eval j (M.bar 1 ψ)) :
    ∃ Φ : AngularWord P Unit, Φ.test () = Y ∧
      (∀ r, A r (Φ.part fp () - v^2 • one) = Φ.part fp () - v^2 • one) ∧
      ∃ ψ, M.bar 1 ψ = Φ.part fp () - v^2 • one := by
  obtain ⟨Φ,e⟩ := fitted_scalar fit
  obtain ⟨ψ,p⟩ := tested
  refine ⟨Φ,e,fun r => measured_scalar_action e (law r) fp,ψ,?_⟩
  symm
  apply measured_scalar
  rw [e]
  exact p

#print axioms XuGap.Compose.measured_scalar_action
#print axioms XuGap.Compose.measured_chiral
end XuGap
