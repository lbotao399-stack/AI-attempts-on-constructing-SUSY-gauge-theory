import LocalBounds.AxisSample
/-! Compact angular samples suffice for all tensor components in one read.
The directions depend on the tensor degrees, and precede the tensor map. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul





theorem Compose.angular_orders (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (var : rawVariations F q) (law : dottedLaw q T) (p r : ℕ) (hj : 0 < BoostCover.weight p r) :
    ∃ S : Finset ℂ, ∀ A : BoostCover.Tensor p r →ₗ[ℂ] V,
      (∀ c ∈ S, axisSample T M encode (BoostCover.weight p r) (A (BoostCover.extreme p r c)) c) →
      ∀ y, A y ∈ Compose.powerSpace (H:=H) read (BoostCover.weight p r+1) := by
  obtain ⟨S,hS,patch⟩ := shell_axes (H:=H) p r
  refine ⟨S,fun A h y => ?_⟩
  have all := patch ((angularRead m read).comp A) (fun c hc =>
    axis_patch loc a G same test T unit mul strong motion var law (h c hc))
  have hy : y ∈ Submodule.span ℂ (BoostCover.extreme p r '' (↑S : Set ℂ)) := by
    rw [hS]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,hc,rfl⟩ := hy
    exact axis_power loc cyclic a G same test T mul motion hj (h c hc) (all _)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ h k =>
    rw [map_add]
    exact Submodule.add_mem _ h k
  | smul z x _ h =>
    rw [map_smul]
    exact Submodule.smul_mem _ z h

#print axioms XuGap.Compose.angular_orders
end XuGap
