import D4Bridge.CirclePacket
import XuGap.NativeOriginalE1ActualPacket948

/-! Choose the compact-test coordinates once. E1 tensor samples and the normalized A2 dagger use that very same map. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (Z.fields.smear (p,w) f.val).act)
    (tag : ∀ i, Z.fields.parity i = i.1)
    (detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (q bar : Fin 2 → Module.End ℂ W)
    (hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
    (j₀ : Fin 2 → Fin 2 → W)
    (hj : ∀ i j, A.J i j = Finsupp.single (false,j₀ i j) 1)
    (je : ∀ i j f, R f true (j₀ i j) = 0)
    (U : SpinStress W)
    (M : W →ₛₗ[starRingEnd ℂ] W)
    (hM : ∀ p w, Z.fields.conjugate (p,w) = (p,M w))

local notation "LC" => ActualFreeLabelClosure.fromTagged Z.fields tag R read
local notation "CT" => actualFaithfulChart Z K A (LC)
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A

set_option maxHeartbeats 1800000 in
include detect even hq hb hj je hM in
theorem tagged_circle_source
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0))) :
    ∃ e : (VT) ≃ₗ[ℂ] W,
      (∀ f p v, (FT).smear f p v = (Z.fields.smear (p,e v) f.val).act) ∧
      ActualNormalizedChart (CT) 2 (actualCommonPullDagger Z K A e M) := by
  obtain ⟨π,hπ,_⟩ := projection_exists_unique R detect even
  have hje : ∀ i j, π false (j₀ i j) = j₀ i j :=
    fun i j => (projection_even R detect hπ _).mpr (je i j)
  have s := projection_split R detect hπ
  exact ⟨actualTaggedCommonEquiv Z K A R read tag π s hπ detect,
    actualTaggedCommonEquiv_smear Z K A R read tag π s hπ detect,
    actualTaggedCommonNormalizedChart Z K A R read tag π s hπ detect q bar
      hq hb j₀ hj hje U M hM blocks ward⟩

#print axioms XuGap.NativeSchwartz.tagged_circle_source
end XuGap.NativeSchwartz
