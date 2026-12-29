import D4Bridge.SourceThreshold
import D4Bridge.ArcFrame

/-! Dotted transformations act on the same compactly detected chart used for the physical packet. The field map is unique before choosing any scale. -/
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
variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)
    (hc : B.chargeLaw) (hd : labelDiagonals Z B) (ht : labelTransforms Z A B)


variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
local notation "det₂" => tagged_detect Z K A R read tag
local notation "cover₂" => faithful_cover Z K A (LC)
local notation "orbit₂" => tagged_orbits Z K A R read tag B hc hd ht
local notation "data₂" => orbitFrame (det₂) (cover₂) (orbit₂)
local notation "basis₂" => orbitBasis (det₂) (cover₂) (orbit₂)


set_option maxHeartbeats 1600000 in
theorem tagged_dotted_frame (m : Module.End ℂ WeylPair) (hm : unitSpin m) :
    ∃! e : (VT) ≃ₗ[ℂ] (VT), dottedOnly (basis₂) m e.toLinearMap ∧
      (∀ i w, e ((FT).Q i w) = (FT).Q i (e w)) ∧
      (∀ z w, e ((FT).rightHook.q z w) = (FT).rightHook.q (m z) (e w)) ∧
      (∀ i d, e ((FT).rightHook.j i d) = (FT).rightHook.j i (m d)) ∧
      (∀ d, e ((data₂).2.2.1.table (dottedMonomial 4 d)) = (data₂).2.2.1.table (dottedMonomial 4 (m d))) ∧
      ∀ x, (∀ g, (data₂).1.act g x = x) → e x = x := by
  obtain ⟨e,he⟩ := tensor_dotted_frame (data₂).2.2.2 (data₂).2.2.1 m hm
  refine ⟨e,he,?_⟩
  intro e' he'
  exact LinearEquiv.toLinearMap_injective (he'.1.unique he.1)

#print axioms XuGap.NativeSchwartz.tagged_dotted_frame
end XuGap.NativeSchwartz
