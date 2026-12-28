import LocalBounds.JointDense
import LocalBounds.ParitySamples
/-! Both variables can be restricted to the simultaneous domain.
The argument uses the adjoint on D, without invariance of D or
a claim about spectral projections of an unbounded extension. -/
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
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

theorem Compose.paired_zero (q : Charges g F.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (h : SL2) (W : Ops D)
    (e : ∀ u v x y : D, T h u = (x:H) → T h v = (y:H) → ⟪u,W.act v⟫_ℂ = 0) :
    W.act = 0 := by
  have detect (a : D) (zero : ∀ u x : D, T h u = (x:H) → ⟪u,a⟫_ℂ = 0) : a = 0 := by
    have eq : T h a = 0 := by
      apply two_cut_ext g q.positive T unit mul strong motion h
      intro E _ u x hx _ _
      rw [inner_zero_right]
      exact zero u x hx
    exact Subtype.ext ((T h).injective (eq.trans (map_zero (T h)).symm))
  have ket (v y : D) (hy : T h v = (y:H)) : W.act v = 0 :=
    detect _ fun u x hx => e u v x y hx hy
  have dag (z : D) : W.dagger.act z = 0 := by
    apply detect
    intro v y hy
    rw [←W.pair,ket v y hy,inner_zero_left]
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪W.act x,y⟫_ℂ = ⟪(0:D),y⟫_ℂ
  rw [W.pair,dag,inner_zero_right,inner_zero_left]

#print axioms XuGap.Compose.paired_zero
end XuGap
