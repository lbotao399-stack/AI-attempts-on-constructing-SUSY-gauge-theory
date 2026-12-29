import XuGap.NativeOriginalE4ActualSourcePacket948
import D4Bridge.TestSplit

/-! One equivalence and one dagger for the original component calibration, E1 and compact Ward support. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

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

include detect even hq hb hj je hM in
theorem tagged_original_packet
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0))) :
    ∃ e : ActualFaithfulFieldSpace Z.fields K A ≃ₗ[ℂ] W,
      (∀ f p v, (actualFaithfulPointMultiplet Z.fields K A).smear f p v =
      (Z.fields.smear (p,e v) f.val).act) ∧
      ∃ Q : NativeE4SourcePacket (CT) (nativeE1TensorLabel Z K A e),
        ActualNormalizedChart (CT) 2 Q.E1.dagger := by
  obtain ⟨π,hπ,_⟩ := projection_exists_unique R detect even
  have hje : ∀ i j, π false (j₀ i j) = j₀ i j :=
    fun i j => (projection_even R detect hπ _).mpr (je i j)
  have hs := projection_split R detect hπ
  let e := actualTaggedCommonEquiv Z K A R read tag π hs hπ detect
  have hRead := actualTaggedCommonEquiv_smear Z K A R read tag π hs hπ detect
  refine ⟨e,hRead,nativeE4ActualSourcePacket Z K A (LC) e hRead M hM tag,?_⟩
  rw [nativeE4ActualSourcePacket_dagger]
  exact actualTaggedCommonNormalizedChart Z K A R read tag π hs hπ detect
    q bar hq hb j₀ hj hje U M hM blocks ward

#print axioms XuGap.NativeSchwartz.tagged_original_packet
end XuGap.NativeSchwartz
