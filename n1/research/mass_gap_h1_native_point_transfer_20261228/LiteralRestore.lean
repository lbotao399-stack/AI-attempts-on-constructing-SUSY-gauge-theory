import D4Bridge.LiteralBand
import XuGap.OriginalCanonicalCoefficientTable851

/-! The compact reading on every band and the restored cutoff identity describe the very same weighted operator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

theorem half_distinct (hω : ω.val 0 = 0) : halfSite ω ≠ -halfSite ω := by
  intro h
  exact split_sites hω 0 (congrArg (fun x : Spatial => Real.exp (-0) • x) h)

def originalPolynomial (out : Fin k → V) (coeff : OriginalCoeffIndex d r k → ℝ → ℂ)
    (w : V →ₗ[ℂ] SlotSpace r) (a b : V) (ω : UnitSphere₃) (t : ℝ) : V :=
  ∑ j : OriginalCoeffIndex d r k, coeff j t • indexedMonomial d j.1 ω •
    w a j.2.1 • w b j.2.2.1 • out j.2.2.2

def observedKernel (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (m : ℕ) (D : H →L[ℂ] H) : Prop :=
  ∀ c, 0 < c → ∀ u v : H,
    fullLineRead C (half_distinct hω) a b t ((J.input c).includeBand u)
      ((J.input c).includeBand v) =
    C.point p ((J.input c).includeBand u) ((J.input c).includeBand v) +
      ⟪J.powerCut m c u,D (J.powerCut m c v)⟫_ℂ

theorem observed_kernel_iff (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (p : V) (D : H →L[ℂ] H) :
    observedKernel C hω a b p t m D ↔
    ∀ c, 0 < c → J.restore m D c =
      chartPair C (Real.exp (-t) • halfSite ω) (Real.exp (-t) • -halfSite ω) a b c -
      C.full p c := by
  have he (c : ℝ) (hc : 0 < c) (u v : H) :
      ⟪u,J.restore m D c v⟫_ℂ = ⟪J.powerCut m c u,D (J.powerCut m c v)⟫_ℂ :=
    (power_symmetric J m hc u _).symm
  constructor
  · intro h c hc
    ext v
    apply ext_inner_left ℂ
    intro u
    have e := h c hc u v
    rw [literal_band C _ _ _ _ hc,← C.full_entry _ hc] at e
    rw [he _ hc,ContinuousLinearMap.sub_apply,inner_sub_right]
    exact (sub_eq_iff_eq_add'.mpr e).symm
  intro h c hc u v
  rw [literal_band C _ _ _ _ hc,← C.full_entry _ hc,← he c hc,h c hc,
    ContinuousLinearMap.sub_apply,inner_sub_right,add_sub_cancel]
  rfl

#print axioms XuGap.NativeSchwartz.half_distinct
#print axioms XuGap.NativeSchwartz.originalPolynomial
#print axioms XuGap.NativeSchwartz.observedKernel
#print axioms XuGap.NativeSchwartz.observed_kernel_iff
end XuGap.NativeSchwartz
