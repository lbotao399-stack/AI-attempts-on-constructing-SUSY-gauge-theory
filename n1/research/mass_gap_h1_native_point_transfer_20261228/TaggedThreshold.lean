import D4Bridge.TaggedPacket

/-! The tagged compact reader fixes both the E1 packet and its normalization before any direction or cutoff is chosen. -/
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


set_option maxHeartbeats 2200000 in
include detect even hq hb hj je hM hc hd ht in
theorem tagged_circle_threshold
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0)))
    {v : ℂ} (hv : v ≠ 0) (a : PhysicalCircles (CT) v) :
    ∃ E : (VT) ≃ₗ[ℂ] W,
      (∀ f p x, (FT).smear f p x = (Z.fields.smear (p,E x) f.val).act) ∧
      ActualNormalizedChart (CT) 2 (actualCommonPullDagger Z K A E M) ∧
      (let i := nativeE1TensorLabel Z K A E
       (∀ p, Z.fields.conjugate (i p) = i p) ∧
       OriginalE1ComponentData Z i ∧ Z.fields.stressInputs i ∧
       OriginalD6PointDecay Z i ∧ Z.smallTensor i ∧ Z.transferSplit i (1/8)) ∧
    (∀ z : WeylPair, nativeE4CurlDecay (CT) ((FT).rightHook.currentCurl z)) ∧
      (∀ z : WeylPair, nativeE4CurlDecay (CT) ((FT).leftHook.currentCurl z)) ∧
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  obtain ⟨E,hE,N⟩ := tagged_circle_source Z K A R read tag detect even q bar hq hb
    j₀ hj je U M hM blocks ward
  let i := nativeE1TensorLabel Z K A E
  let Q := nativeE1ActualPacket Z K A (LC) E hE M hM
  have h : ActualNormalizedChart (CT) 2 Q.dagger := N
  obtain ⟨r,l⟩ := measured_odd_decay (data₂).1.current N hv a
  exact ⟨E,hE,N,⟨Q.real,circle_packet (data₂).2.1 i Q h hv a⟩,r,l,
    circle_packet_threshold (data₂).2.1 i Q h hv a⟩

#print axioms XuGap.NativeSchwartz.tagged_circle_threshold
end XuGap.NativeSchwartz
