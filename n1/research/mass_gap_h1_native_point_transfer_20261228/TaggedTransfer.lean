import D4Bridge.CommonLabel

/-! Identify the unshifted point expectation and every sector chiral finite part from the same periodic measurement. The scalar may be complex and can vanish at this step. -/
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

include hb in
theorem tagged_scalar_transfer
    (i j : W)
    (scalar : ∀ f, R f false i = (A.fz f).scalar)
    (one : ∀ f, R f false j = (∫ x, f.val x) • 1)
    {I : Type} {P₀ : Separated I (VT)} {A₀ : SiteData I (VT)}
    {O : WilsonTable (AngularHilbert d) (VT)}
    (cov : channelTests (data₂).2.1 (basis₂) (data₂).2.2.1
      (actualFaithfulLabel Z K A (false,i)) P₀ O)
    {G E X : Type} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup X] [Module ℂ X]
    {a : G → ℂ} {u : G → ℝ → E} {β : ℝ → ℂ} {ξ : ℂ}
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (act : G → E →ₗ[ℂ] E) (w : ∑ g, a g = 1) (neutral : Submodule ℂ E)
    (b : X →ₗ[ℂ] E) (Q : E →ₗ[ℂ] T) (m : E →ₗ[ℂ] ℂ) (D : ℝ → E)
    (hN : ∀ x, (∑ g, a g • act g x) ∈ neutral)
    (ex : ∀ x ∈ neutral, Q x = 0 → ∃ y, b y = x)
    (kill : ∀ y, m (b y) = 0)
    (hr : ∀ g, Tendsto (fun t => u g t - act g (D t)) atTop (𝓝 0))
    (hQ : ∀ g, Tendsto (fun t => Q (act g (D t))) atTop (𝓝 0))
    (periodic : ∀ g, Tendsto (fun t => ξ - β t - m (u g t)) atTop (𝓝 0))
    (L : E →ₗ[ℂ] W)
    (image : ∀ y, L (b y) ∈ LinearMap.range (bar 1))
    (test : sectorExpansion P₀ A₀ O
      (actualFaithfulLabel Z K A (false,i)) (actualFaithfulLabel Z K A (false,j))
      ((wholeLabel Z K A R read tag detect even).toLinearMap.comp L) β u)
    (angular : exteriorEstimates (data₂).2.2.1 (actualFaithfulLabel Z K A (false,i)) P₀ A₀ O)
    (products : sampledProducts (data₂).2.2.1 (cartesianModes d) O
      (actualFaithfulLabel Z K A (false,i))) :
    Tendsto β atTop (𝓝 ξ) ∧
    ((Z.fields.form (false,i)).read 0 Z.fields.vacuum Z.fields.vacuum)^2 = ξ ∧
    ∀ f : FinitePart, ringReading (FT) P₀ A₀ f
      (actualFaithfulLabel Z K A (false,i)) (actualFaithfulLabel Z K A (false,j)) ξ := by
  have err := sample_angular_observed angular
  have hLi : ∀ y, ((wholeLabel Z K A R read tag detect even).toLinearMap.comp L) (b y)
      ∈ LinearMap.range ((FT).rightHook.q (spinUnit 1)) :=
    fun y => whole_image Z K A R read tag detect even bar hb (image y)
  obtain ⟨lim,rel⟩ := transferred_ring act w neutral b Q m D hN ex kill hr hQ periodic
    _ hLi test err
  refine ⟨lim,?_,rel⟩
  let D₀ := ActualFreeScalarAnchors.fromLabels Z A (false,i) (false,j)
    (tag _) (tag _) (fun f => (read f false i).symm.trans (scalar f))
    (fun f => (read f false j).symm.trans (one f))
  have sc : PointScalar (FT) (actualFaithfulLabel Z K A (false,i)) := faithful_scalar Z K A D₀
  have un : ScalarIdentity (FT) (actualFaithfulLabel Z K A (false,j)) := faithful_one Z K A D₀
  have mass : (CT).normalizedUnit (actualFaithfulLabel Z K A (false,j)) :=
    faithful_mass Z K A (LC) D₀
  have src := source_reading (data₂).2.1 (data₂).2.2.1 (det₂) sc un mass
  obtain ⟨c⟩ := FinitePart.exists_extension
  rw [← faithful_vacuum Z K A (LC) (false,i)]
  exact (collision_mean (data₂).2.2.2 src (fixed_source (data₂).2.1 (data₂).2.2.1 (det₂) sc)
    cov products c).symm.trans (ring_mean err src (rel c))

#print axioms XuGap.NativeSchwartz.tagged_scalar_transfer
end XuGap.NativeSchwartz
