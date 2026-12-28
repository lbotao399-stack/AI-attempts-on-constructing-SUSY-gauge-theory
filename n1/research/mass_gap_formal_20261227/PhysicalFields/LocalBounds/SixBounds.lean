import LocalBounds.EvenBox
import LocalBounds.HighOperator
import LocalBounds.TensorExpansion

/-!
# Reduction of the two single-field estimates to the actual point data

The six separated products are the only transfer inequalities left in
this lemma. The Wilson finite part and the high tensor are evaluated
on precisely the same maps cut w e as in the expansion.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient Spectral
open Continuum (Ops)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
open Continuum (Sector Motion Generators PointFamily Charges hookTests Packet)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] UniformGradient.Op H}

local notation "lo" => 𝓝[>] (0:ℝ)
variable {Ω A B I Y E T W J O : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I Y} {S : DottedSpin Y Z}
    {R₀ : RotationFields Y} {A' : RotationTests T} {φ : T →ₗ[ℂ] Y →ₗ[ℂ] W}
    {K : Momentum → UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}


variable {L₀ : Finset UniformGradient.Chart} {ξ : ℂ}
    {p : Probe L₀} {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    {cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H} {X Y₁ : E}

def Compose.sixBounds (hv : v ≠ 0) (p : Probe L₀)
    (x : ℕ → ℝ → physicalSite q p.spinor p.w) : Prop :=
  ∃ A : ℝ, ∀ ρ ∈ Ioc (0:ℝ) 1,
    (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Even ρ A ∧
    (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Odd ρ A

theorem Compose.six_and_sources (hv : v ≠ 0)
    {U V : ℝ → H →L[ℂ] H} (h : sixBounds hv p x)
    (hu : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e : ℝ in lo, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) (U e)‖ ≤ K * e^3 * Real.sqrt ρ)
    (hv₁ : ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ e : ℝ in lo, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) (V e)‖ ≤
        J * (e^2 * Real.sqrt e) * (ρ * Real.sqrt ρ)) :
    transferBounds hv p x U V := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨K,_,hK⟩ := hu
  obtain ⟨J,_,hJ⟩ := hv₁
  let C := max A (max K J)
  have ha : A ≤ C := le_max_left _ _
  have hk : K ≤ C := (le_max_left K J).trans (le_max_right _ _)
  have hj : J ≤ C := (le_max_right K J).trans (le_max_right _ _)
  refine ⟨C,fun ρ hρ => ⟨increase_even (hA ρ hρ).1 ha,
    increase_odd hρ.1 (hA ρ hρ).2 ha⟩,?_⟩
  filter_upwards [hK,hJ,Ioc_mem_nhdsGT zero_lt_one] with e u v he
  intro ρ hρ
  have ep := he.1
  have rp := hρ.1
  constructor
  · exact (u ρ rp).trans (by gcongr)
  · exact (v ρ rp).trans (by gcongr)

variable (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, spin 1 v = v) (mul : ∀ h k v, spin (h*k) v = spin h (spin k v))
    (strong : ∀ v, Continuous (fun h => spin h v))
    (motion : ∀ h x v, m.U x (spin h v) = spin h (m.U (spinTest h x) v))

include unit mul strong motion in
theorem Compose.tensor_transfer (loc : F.Local g q.positive hookTests)
    (var : rawVariations F q) (law : dottedLaw q spin) (hv : v ≠ 0) (p : Probe L₀)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights spin F p ℓ)
    (h : tensorExpansion spin T W J O K fp cut ξ p.spinor p.w x X Y₁)
    (h₆ : sixBounds hv p x) :
    expansionAt T W J O K fp cut ξ p.spinor p.w x X Y₁ ∧
    transferBounds hv p x (fun e => cut p.w e X) (fun e => cut p.w e Y₁) := by
  obtain ⟨hw,hy⟩ := tensor_expansion spin p.normalized.1 h
  obtain ⟨exp,Z₀,b,c,d,hd,hp,hz,eq⟩ :=
    weighted_expansion spin unit mul strong motion loc p hx hb ps pa wt hw
  exact ⟨exp,six_and_sources hv h₆
    (even_operator_bound q spin unit mul strong motion loc var law hv p hd hp hz eq)
    (high_operator_bound g q.positive spin unit mul strong motion loc hy hv p)⟩

#print axioms XuGap.Compose.six_and_sources
#print axioms XuGap.Compose.tensor_transfer
end XuGap
