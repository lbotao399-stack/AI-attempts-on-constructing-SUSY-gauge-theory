import D4Bridge.GramRead

/-! The periodic and physical-sector readings share the same scalar and unit labels. The spatial input is a scalar estimate on finite exterior rows, without an operator witness. -/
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
variable {d : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
attribute [local instance] mean_finite
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

local notation "det₂" => tagged_detect Z K A R read tag
local notation "cover₂" => faithful_cover Z K A (LC)
local notation "orbit₂" => tagged_orbits Z K A R read tag B hc hd ht
local notation "data₂" => orbitFrame (det₂) (cover₂) (orbit₂)
local notation "basis₂" => orbitBasis (det₂) (cover₂) (orbit₂)

open NativeOriginalSpectatorWord947 NativeOriginalFreeSpectator947 NativeOriginalSpectatorRead947
variable {Support : Type} (support : Support → Set Momentum)
local notation "ad₀" => NativeOriginalSpectatorSupports947.admitted support
local notation "rad₀" => NativeOriginalSpectatorSupports947.radius support
local notation "exWord" => ActualWord (ad₀) (data₂).2.1

set_option maxHeartbeats 1600000 in
include detect even hq hb hj je hM in
theorem gap_from_exterior_rows
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0)))
    (i j : W)
    (scalar : ∀ f, R f false i = (A.fz f).scalar)
    (one : ∀ f, R f false j = (∫ x, f.val x) • 1)
    (ev : exWord → (VT) →ₗ[ℂ] ℂ) (pairObs : exWord → SitePair → PairValue (VT))
    (detects : ∀ v w, (∀ g, ev g v = ev g w) → v = w)
    (smooth : ∀ g x, separatedAt ((wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) g) x → ∀ v w,
      DifferentiableAt ℝ (fun y => pairObs g y v w) x)
    (hOne : ∀ b j (g : exWord) v,
      ev g (originalCharge (F:=(FT)) b j v) =
      ∑ l : Fin g.length,
        (-(-1:ℂ)^(parityCount (ad₀) g+prefixCount (ad₀) g l)) *
          ev (variationWord (ad₀) (originalCharge (F:=(FT)) b j)
            (originalCharge_odd (data₂).2.1 b j) g l) v)
    (hTwo : ∀ b j (g : exWord) x,
      separatedAt ((wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) g) x → ∀ v w,
      (∑ l : Fin g.length,
        (-(-1:ℂ)^(parityCount (ad₀) g+prefixCount (ad₀) g l)) *
          pairObs (variationWord (ad₀) (originalCharge (F:=(FT)) b j)
            (originalCharge_odd (data₂).2.1 b j) g l) x v w) =
        pairObs g x (originalCharge (F:=(FT)) b j v) w+
          pairObs g x ((data₂).2.1.sign v) (originalCharge (F:=(FT)) b j w))
    (hPos : ∀ g x, separatedAt ((wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) g) x → ∀ v w j,
      fderiv ℝ (fun y => pairObs g y v w) x (euclidAxis j,0) =
        wickPhase j * pairObs g x ((FT).vectorEnd (euclidAxis j) v) w ∧
      fderiv ℝ (fun y => pairObs g y v w) x (0,euclidAxis j) =
        wickPhase j * pairObs g x v ((FT).vectorEnd (euclidAxis j) w))
    {rCount kCount : ℕ} (out : Fin kCount → (VT))
    (coeff : OriginalCoeffIndex d rCount kCount → ℝ → ℂ)
    (window : (VT) →ₗ[ℂ] SlotSpace rCount)
    (entries : ∀ e, ∀ p ∈ collisionSamples (data₂).2.2.1
        (actualFaithfulLabel Z K A (false,i)) e,
      supportRead support (data₂).2.1.sign ev pairObs out coeff window p.1 p.2 ∧
      gramMeasurements (CT) out coeff window p.1 p.2)
    {scale : ℕ → ℝ} (pos : ∀ n, 0 < scale n) (hs : Tendsto scale atTop (𝓝 0))
    (fit : partnerFit (FT) (freeProbeEval ev detects) (freeProbeSiteData (wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) (fun g : exWord => NativeOriginalSpectatorSupports947.radius_pos support g.safe) pairObs smooth) scale)
    (stress : physicalAnnularLaw (FT) 2 (basis₂) (freeProbeEval ev detects) (freeProbeSiteData (wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) (fun g : exWord => NativeOriginalSpectatorSupports947.radius_pos support g.safe) pairObs smooth) scale)
    (cov : channelTests (data₂).2.1 (basis₂) (data₂).2.2.1
      (actualFaithfulLabel Z K A (false,i)) (freeProbeEval ev detects) ((originalCoefficientTable out coeff).extend window))
    {G E T X : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup X] [Module ℂ X] (C₀' : NeutralRing G E T X)
    [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]
    (hact : ∀ x, Continuous fun g => C₀'.act g x)
    {I₁ I₂ : Type} {P₁ : Separated I₁ E} {P₂ : Separated I₂ T}
    (M₁ : MovingProbes P₁ (atTop : Filter ℝ)) (M₂ : MovingProbes P₂ (atTop : Filter ℝ))
    (move : I₂ → I₁) (a : I₁ → ℝ → ℂ) (v D : ℝ → E)
    (measurements : projectedChecks C₀' (selectedRule C₀' hact) M₁ M₂ move a v D)
    (m : E →ₗ[ℂ] ℂ)
    (shell : ∀ k, Nonempty (ClosedShell (listedMoving M₁) (chargeBasis C₀'.b k) m))
    {β : ℝ → ℂ} {ξ : ℂ}
    (periodic : Tendsto (fun t => ξ - β t - m (v t)) atTop (𝓝 0))
    (L : E →ₗ[ℂ] W)
    (image : ∀ k, L (chargeBasis C₀'.b k) ∈ LinearMap.range (bar 1))
    (test : sectorMeanTest (freeProbeEval ev detects) (freeProbeSiteData (wordRadius (ad₀) (rad₀) (sign := (data₂).2.1.sign)) (fun g : exWord => NativeOriginalSpectatorSupports947.radius_pos support g.safe) pairObs smooth) ((originalCoefficientTable out coeff).extend window)
      (actualFaithfulLabel Z K A (false,i)) (actualFaithfulLabel Z K A (false,j))
      ((wholeLabel Z K A R read tag detect even).toLinearMap.comp L) β v)
    {J₀ Period Cut : Type*} [Fintype J₀]
    (outer : Filter Period) [NeBot outer] (inner : Period → Filter Cut)
    (live : ∀ p, NeBot (inner p))
    (vac shift : Period → Cut → ℝ) (pair : J₀ → Period → Cut → ℝ)
    (b₀ C₀ : ℝ) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀)
    (raw : ∀ᶠ p in outer, ∀ᶠ k in inner p,
      0 < Real.exp (-(shift p k)) * vac p k ∧
      Real.exp (-(shift p k)) * vac p k ≤ C₀ ∧
      b₀ ≤ ∑ i, Real.exp (-(shift p k)) * pair i p k)
    (r : J₀ → Period → ℝ)
    (hin : ∀ᶠ p in outer, ∀ i, Tendsto (fun k => pair i p k / vac p k) (inner p) (𝓝 (r i p)))
    (mass : J₀ → ℝ) (nonneg : ∀ i, 0 ≤ mass i)
    (hout : ∀ i, Tendsto (fun p => (r i p : ℂ)) outer (𝓝 (ξ * (mass i : ℂ)))) :
    (Tendsto β atTop (𝓝 ξ)) ∧
    ((Z.fields.form (false,i)).read 0 Z.fields.vacuum Z.fields.vacuum)^2 = ξ ∧
    (0 < ∑ i, mass i ∧ b₀ / (C₀ * ∑ i, mass i) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0) ∧
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  have h : ∀ e, ∀ p ∈ collisionSamples (data₂).2.2.1
        (actualFaithfulLabel Z K A (false,i)) e,
      supportRead support (data₂).2.1.sign ev pairObs out coeff window p.1 p.2 ∧
      originalWeightedTest (CT) out coeff window p.1 p.2 := by
    intro e p hp
    obtain ⟨h₁,h₂⟩ := entries e p hp
    exact ⟨h₁,(gram_iff (CT) out coeff window p.1 p.2).mp h₂⟩
  exact gap_from_supported_products Z K A R read tag detect even q bar hq hb
    j₀ hj je U M hM B hc hd ht support blocks ward i j scalar one
    ev pairObs detects smooth hOne hTwo hPos out coeff window h pos hs fit stress cov
    C₀' hact M₁ M₂ move a v D measurements m shell periodic L image test
    outer inner live vac shift pair b₀ C₀ hb₀ hC₀ raw r hin mass nonneg hout

#print axioms XuGap.NativeSchwartz.gap_from_exterior_rows
end XuGap.NativeSchwartz
