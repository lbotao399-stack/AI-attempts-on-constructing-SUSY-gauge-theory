import LocalBounds.ScalarRequests
import LocalBounds.AxisOrders
import LocalBounds.PrimitiveVector
/-!
# Finite compact-field requests without a single-field energy estimate

Both lists use one physical multiplet, the same unrotated current and
one dotted quartic B*. Angular samples carry no estimate as data.
-/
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



def Compose.from_angular_samples (spin : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (result : Prop) : Prop :=
  ∃ L : Finset UniformGradient.Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ N : Finset UniformGradient.Chart, Covered N ∧ ∃ strict : Finset (Probe N),
    ∃ C : Finset UniformGradient.Chart, (C = L ∨ C = N) ∧
    ∃ b : Finset (Probe C), b.card ≤ 6 ∧
    ∃ Sⱼ Sᵦ : Finset ℂ,
    ∀ (R : SU2 →* (V ≃ₗ[ℂ] V)) (rot : pointRotations M R) (v ξ : ℂ)
      (_hξ : ξ ≠ 0) (_root : v^2 = ξ) (labels : Z → Momentum → Fin 4 → Λ)
      (Ω A B I Y E T W J O : Type) [MeasurableSpace Ω]
      [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
      [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
      [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
      (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
      (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
      (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E),
      ∀ B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V,
      primitiveTensor M R encode B₀ →
      (∀ c ∈ Sⱼ, axisSample spin M encode 1 (D1.mix (bar (1,c)) (D1.jz M (1,c))) c) →
      (∀ c ∈ Sᵦ, axisSample spin M encode 2 (B₀ (fourDotted (1,c))) c) →
      scalarVacuum M encode v →
      (∀ p ∈ b, nullSample spin M encode p (labels p.spinor p.w 1)) →
      (∀ p ∈ tests, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion spin T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        F.parity (l 3) = false ∧ F.parity (l 0) = false ∧
        F.parity (l 1) = true ∧ F.parity (l 2) = true ∧
        siteWeights spin F p l) →
      (∀ p ∈ strict, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion spin T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        F.parity (l 3) = false ∧ F.parity (l 0) = false ∧
        F.parity (l 1) = true ∧ F.parity (l 2) = true ∧
        siteWeights spin F p l) →
      result

theorem Compose.need_angular_samples (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, spin 1 v = v) (mul : ∀ h k v, spin (h*k) v = spin h (spin k v))
    (strong : ∀ v, Continuous (fun h => spin h v))
    (motion : ∀ h x v, m.U x (spin h v) = spin h (m.U (spinTest h x) v))
    (var : rawVariations F q) (law : dottedLaw q spin)
    {result : Prop} (requests : from_primitive_order spin M encode result) :
    from_angular_samples spin M encode result := by
  obtain ⟨L,hL,t,N,hN,r,C,hC,b,hb,finish⟩ := requests
  obtain ⟨Sⱼ,Sᵦ,orders⟩ := physical_orders loc cyclic a G same test spin unit mul strong motion var law
  refine ⟨L,hL,t,N,hN,r,C,hC,b,hb,Sⱼ,Sᵦ,?_⟩
  intro R rot v ξ hξ root labels Ω A B I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D₀ P S K fp cut X Y₁ B₀ tensor samplesJ samplesB vacuum aux coarse strict
  obtain ⟨hj,hu⟩ := orders samplesJ B₀ samplesB
  refine finish R rot v ξ hξ root labels Ω A B I Y E T W J O D₀ P S K fp cut X Y₁ vacuum aux ?_ ?_
  · intro p hp
    obtain ⟨h,hE,hb,hs,ha,he,wt⟩ := coarse p hp
    exact ⟨h,hE,primitive_power loc a G same test spin unit mul strong motion
      tensor hj hu p h ha wt,hb,hs,ha,he,wt⟩
  · intro p hp
    obtain ⟨h,hE,hb,hs,ha,he,wt⟩ := strict p hp
    exact ⟨h,hE,primitive_power loc a G same test spin unit mul strong motion
      tensor hj hu p h ha wt,hb,hs,ha,he,wt⟩

#print axioms XuGap.Compose.need_angular_samples
end XuGap
