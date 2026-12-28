import PhysicalTransfer
import LocalBounds.TensorRequests

/-!
# The two finite requests without a transfer hypothesis

Retain the order of quantifiers in PhysicalFields/TensorRequests.
Both lists use a single cut map, root, label assignment and family of
Wilson fields. The same tensor data now suffice on both lists.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 2350000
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

def from_single_fields (spin : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (result : Prop) : Prop :=
  ∃ L : Finset UniformGradient.Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ N : Finset UniformGradient.Chart, Covered N ∧ ∃ strict : Finset (Probe N),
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
      (∀ p ∈ tests, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion spin T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        F.parity (l 0) = false ∧ F.parity (l 1) = true ∧
        F.parity (l 2) = true ∧ F.parity (l 3) = false ∧
        siteWeights spin F p l ∧ sitePowers F l) →
      (∀ p ∈ strict, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion spin T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        F.parity (l 0) = false ∧ F.parity (l 1) = true ∧
        F.parity (l 2) = true ∧ F.parity (l 3) = false ∧
        siteWeights spin F p l ∧ sitePowers F l) →
      result

theorem need_single_fields (loc : F.Local g q.positive hookTests) (var : rawVariations F q)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, spin 1 v = v) (mul : ∀ h k v, spin (h*k) v = spin h (spin k v))
    (strong : ∀ v, Continuous (fun h => spin h v))
    (motion : ∀ h x v, m.U x (spin h v) = spin h (m.U (spinTest h x) v))
    (law : dottedLaw q spin) {result : Prop}
    (requests : from_tensors spin M encode result) :
    from_single_fields spin M encode result := by
  obtain ⟨L,hL,t,N,hN,r,finish⟩ := requests
  refine ⟨L,hL,t,N,hN,r,?_⟩
  intro R rot v ξ hξ root labels Ω A B I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D₀ P S K fp cut X Y₁
  dsimp only
  intro coarse strict
  refine finish R rot v ξ hξ root labels Ω A B I Y E T W J O D₀ P S K fp cut X Y₁ ?_ ?_
  · intro p hp
    obtain ⟨h,hE,p₀,p₁,p₂,p₃,wt,lo₀⟩ := coarse p hp
    exact ⟨h,tensor_transfer q spin unit mul strong motion loc var law
      (collision_root hξ root) p _ (compact_components rot h) p₀ p₁ p₂ p₃ wt lo₀ hE⟩
  · intro p hp
    obtain ⟨h,hE,p₀,p₁,p₂,p₃,wt,lo₀⟩ := strict p hp
    have hC := tensor_transfer q spin unit mul strong motion loc var law
      (collision_root hξ root) p _ (compact_components rot h) p₀ p₁ p₂ p₃ wt lo₀ hE
    exact ⟨h,hE,hC.2,p₃,p₃.trans p₀.symm,p₂.trans p₁.symm,wt⟩

#print axioms XuGap.EnergyUnits.need_single_fields
end EnergyUnits
end XuGap
