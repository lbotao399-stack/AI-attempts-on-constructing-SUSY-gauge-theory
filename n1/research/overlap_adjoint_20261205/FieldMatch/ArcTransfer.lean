import ArcExpansion
import PhysicalTransfer
import LocalBounds.BoostRequests

/-!
# Both estimates on the same measured primitives

Apply the transfer and strict vacuum estimates to the same sequence
of local words produced by the second primitive. Use the first
four physical parities throughout.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {J₀ : JointSpectrum H} {Z₀ : ContinuumSector J₀ G ι}
    {F₀ : PointMultiplet Z₀.fields.susy V τ} {C₀ : MultipletChart Z₀ F₀}
    {φ one : V} {s : Sector J₀.resolution.smooth} {m : Motion s}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {S : DottedSpin Y Z}

variable {G₁ E₁ F₁ Y₂ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul₂ G₁] [MeasurableInv G₁]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℂ F₁]
    [AddCommGroup Y₂] [Module ℂ Y₂] {P₁ : Separated I₁ E₁} {P₂ : Separated J₁ F₁}
    {M₁ : MovingProbes P₁ (atTop : Filter ℝ)} {N₁ : MovingProbes P₂ (atTop : Filter ℝ)}
    {R₁ : NeutralRing G₁ E₁ F₁ Y₂} {m₁ : E₁ →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    {D₁ : PeriodicComparison R₁ M₁ N₁ m₁ ξ ξP}
    {g : Generators m} {Ψ : PointFamily m Λ} {q : Charges g Ψ.grade}

local notation "lo" => 𝓝[>] (0:ℝ)
variable {A E T W J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {B₀ : SpinKinematics Z₀.action} {R₀ : SpinSlots 1 5 →ₗ[ℂ] V}
    {D : SphereModes A} {M : PairFields C₀ φ one S D₁}
    {fp : FinitePart} {K : Momentum → ArcGradient C₀ φ M.embed E}
    {cut : Momentum → ℝ → E →L[ℂ] Op H}
    {L₀ : Finset UniformGradient.Chart} {v : ℂ} {ℓ : Fin 4 → Λ}

variable (q : Charges g Ψ.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))

include unit mul strong motion in
theorem arc_transfer (loc : (resolved Ψ).Local g q.positive hookTests)
    (turn : ∀ k : SU2, turnsFamily (resolved Ψ) (T k.val))
    (var : rawVariations (resolved Ψ) q) (law : dottedLaw q T)
    (hv : v ≠ 0) (p : Probe L₀) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents (resolved Ψ) ℓ v x)
    (p₀ : (resolved Ψ).parity (ℓ 0) = false) (p₁ : (resolved Ψ).parity (ℓ 1) = true)
    (p₂ : (resolved Ψ).parity (ℓ 2) = true) (p₃ : (resolved Ψ).parity (ℓ 3) = false)
    (wt : siteWeights T (resolved Ψ) p ℓ) (low : sitePowers (resolved Ψ) ℓ)
    {X Y₁ : E} {read : ℝ → E →L[ℂ] Op H}
    (h : residual_spin (Ψ := Ψ) T fp read p.spinor x X Y₁) :
    transferBounds hv p x (fun e => read e X) (fun e => read e Y₁) ∧
    timelikeSites (physicalProj m Spectral.timelike) hv p x x
      (fun e => read e X) (fun e => read e Y₁) := by
  obtain ⟨hy,cost,B₁,Y₀,rfl,pt,raw⟩ := h
  have ps := p₃.trans p₀.symm
  have pa := p₂.trans p₁.symm
  obtain ⟨n,hn⟩ := primitive_local (F := resolved Ψ) q T unit mul strong motion loc p hx
    p₃ ps pa wt read cost fp B₁ Y₀ pt raw
  obtain ⟨Z₁,c,hc,hz,hw,eq⟩ := local_limits_word g q.positive T hn
  have observed : (fun e => read e (Y₀ + B₁.integrated fp)) =ᶠ[lo] wordValue s Z₁ :=
    Eventually.mono self_mem_nhdsWithin fun e he => eq e he
  have weights := site_weights (F := resolved Ψ) q T unit mul strong motion loc p ℓ hx wt
  exact ⟨transfer (P := resolved Ψ) q T unit mul strong motion loc var law hv p ℓ hx
    p₀ p₁ p₂ p₃ wt low hc hz hw observed hy,
    timelike_from_fields (F := resolved Ψ) q T unit mul strong motion loc turn var law
      hv p ℓ hx ps pa weights hc hz hw observed hy⟩

#print axioms XuGap.EnergyUnits.arc_transfer
end EnergyUnits
end XuGap
