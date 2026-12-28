import LocalBounds.CollisionGap
import LocalBounds.C5Read

/-!
# Reducing the two timelike columns to field data

The boost law is imposed on the forms of the actual ordered words.
Locality, the common rotation law, the Weyl law and the primitive
variations are the only hypotheses used to pass to timelike reads.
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



def Compose.from_boosts (spin : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (result : Prop) : Prop :=
  ∃ L : Finset UniformGradient.Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ N : Finset UniformGradient.Chart, Covered N ∧ ∃ strict : Finset (Probe N),
    ∀ (R : SU2 →* (V ≃ₗ[ℂ] V)) (rot : pointRotations M R) (v ξ : ℂ)
      (hξ : ξ ≠ 0) (root : v^2 = ξ) (labels : Z → Momentum → Fin 4 → Λ)
      (Ω A B I Y E T W J O : Type) [MeasurableSpace Ω]
      [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
      [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
      [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
      (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
      (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
      (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E),
      let hv := collision_root hξ root
      let U := fun z w e => cut w e (X z w)
      let V₁ := fun z w e => cut w e (Y₁ z w)
      (∀ p ∈ tests, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        expansionAt T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        transferBounds hv p x (U p.spinor p.w) (V₁ p.spinor p.w)) →
      (∀ p ∈ strict, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        expansionAt T W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        transferBounds hv p x (U p.spinor p.w) (V₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        F.parity (l 3) = F.parity (l 0) ∧ F.parity (l 2) = F.parity (l 1) ∧
        (∀ i : Fin 8, i.val < 4 → ∀ r : ℝ, 1 ≤ r →
          wordBoost spin (rayAxis p.spinor) 2 (siteWord v x x i r)) ∧
        (∃ (Z₀ : ℕ → Ops D) (b c : ℝ) (n : ℕ), wholeBounds s Z₀ c n ∧
          (∀ j, LinePoly F g q.positive (diamond 0 b) false (Z₀ j)) ∧
          wordBoost spin (rayAxis p.spinor) 2 Z₀ ∧ U p.spinor p.w =ᶠ[lo] wordValue s Z₀) ∧
        highComponents spin F (V₁ p.spinor p.w)) →
      result

theorem Compose.need_boosts (loc : F.Local g q.positive hookTests)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, spin 1 v = v) (mul : ∀ h k v, spin (h*k) v = spin h (spin k v))
    (strong : ∀ v, Continuous (fun h => spin h v))
    (motion : ∀ h x v, m.U x (spin h v) = spin h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, turnsFamily F (spin k.val)) (var : rawVariations F q)
    (law : dottedLaw q spin)
    {result : Prop} (requests : from_expansions M encode (physicalProj m Spectral.timelike) result) :
    from_boosts spin M encode result := by
  obtain ⟨L,hL,t,N,hN,r,finish⟩ := requests
  refine ⟨L,hL,t,N,hN,r,?_⟩
  intro R rot v ξ hξ root labels Ω A B I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D₀ P S K fp cut X Y₁
  dsimp only
  intro coarse strict
  refine finish R rot v ξ hξ root labels Ω A B I Y E T W J O D₀ P S K fp cut X Y₁ coarse ?_
  intro p hp
  obtain ⟨h,hE,hC,ps,pa,wt,⟨Z₀,b,c,n,hZ,hp₀,wZ,eZ⟩,hy⟩ := strict p hp
  exact ⟨h,hE,hC,timelike_from_fields q spin unit mul strong motion loc turn var law
    (collision_root hξ root) p _ (compact_components rot h) ps pa wt hZ hp₀ wZ eZ hy⟩

#print axioms XuGap.Compose.need_boosts
end XuGap
