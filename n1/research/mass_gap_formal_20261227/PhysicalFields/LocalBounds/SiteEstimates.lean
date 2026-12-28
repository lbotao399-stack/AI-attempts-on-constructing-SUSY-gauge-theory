import LocalBounds.PhysicalMotion

/-!
# Physical displacement from the unvaried initial terms and eight words

All terms are calculated on the same sector. No free second orbit,
variation estimate, primitive for a chosen direction, or bound for
a tested integral occurs in the inputs.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {v : ℂ}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {M : PointMultiplet q.physical V τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {L : Finset Chart} {p : Probe L} {E : EnergyPieces D H}
    {a b : SingleSeed D} {K : Momentum → ℝ → Z →ₗ[ℂ] Op H}
    {X Y : ℝ → Op H} {x y : ℕ → ℝ → physicalSite q p.spinor p.w}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

def Compose.inverseAt (hv : v ≠ 0) (p : Probe L) (ρ e : ℝ) : CompactTransfer :=
  undo hv p.w (atScale p.test e ρ)

theorem Compose.increase_even {P : Products (Op H)} {A C ρ : ℝ}
    (h : P.Even ρ A) (hA : A ≤ C) : P.Even ρ C := by
  intro r u hr hu
  obtain ⟨p₁,p₂,p₃,p₄⟩ := h r u hr hu
  have hx := hu.1
  have g : A/2 * u^3 * √ρ ≤ C/2 * u^3 * √ρ := by gcongr
  exact ⟨p₁.trans g,p₂.trans g,p₃.trans g,p₄.trans g⟩

theorem Compose.increase_odd {P : Products (Op H)} {A C ρ : ℝ} (hρ : 0 < ρ)
    (h : P.Odd ρ A) (hA : A ≤ C) : P.Odd ρ C := by
  intro r u hr hu
  obtain ⟨p₁,p₂⟩ := h r u hr hu
  have g : A/2 * (u^2 * √u) * (ρ * √ρ) ≤ C/2 * (u^2 * √u) * (ρ * √ρ) := by gcongr
  exact ⟨p₁.trans g,p₂.trans g⟩

def Compose.timelikeSites (R : Op H) (hv : v ≠ 0) (p : Probe L)
    (x y : ℕ → ℝ → physicalSite q p.spinor p.w) (X Y : ℝ → Op H) : Prop :=
  ∀ ρ ∈ Ioc (0:ℝ) 1,
      let d := inverseAt hv p ρ
      let P := testSix m d (limitSix (separatedSix v x y))
      both R s.Ω (Timelike.EvenRead SU2 2) (fun e => operatorTest m e (d e) (X e)) ∧
      both R s.Ω (Timelike.HighRead SU2) (fun e => operatorTest m e (d e) (Y e)) ∧
      ∀ r : ℝ, 1 ≤ r →
        both R s.Ω (Timelike.EvenRead SU2 2) (P.bs r) ∧
        both R s.Ω (Timelike.EvenRead SU2 2) (P.sb r) ∧
        both R s.Ω (Timelike.EvenRead SU2 2) (P.ea r) ∧
        both R s.Ω (Timelike.EvenRead SU2 2) (P.ae r)

theorem Compose.site_estimates (hv : v ≠ 0) {R : Op H} (hR : ‖R‖ ≤ 1)
    (comm : ∀ e (he : 0 ≤ e) i, Commute R (q.physical.cutQ q.cut he i) ∧
      Commute R (q.physical.cutBar q.cut he i))
    (move : ∀ e (he : 0 ≤ e) i, Commute R (s.right he (g.π i)))
    (align : aligned s E)
    (hx : ∀ j, weakSite B v (x j)) (hy : ∀ j, weakSite B v (y j))
    (time : timeSites E v x y) (share : sharedAxes a b v x y)
    (origin : ∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      startWord v x y e =
      partialSum g he.1.le (rayWeights p.spinor) (K p.w e p.spinor) +
      dotted q he.1.le (dottedWeights p.spinor) (X e) +
      partialSum g he.1.le (rayWeights p.spinor) (Y e) ∧
      limUnder atTop (fun j => cutAt s e (x j (1/2)).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) ((1/2:ℝ) • p.w) ∧
      limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) (-((1/2:ℝ) • p.w)))
    (sizes : (∃ A : ℝ,
      (∀ ρ ∈ Ioc (0:ℝ) 1,
        (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x y))).Even ρ A ∧
        (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x y))).Odd ρ A) ∧
      ∀ᶠ e : ℝ in lo, ∀ ρ ∈ Ioc (0:ℝ) 1,
        ‖operatorTest m e (inverseAt hv p ρ e) (X e)‖ ≤ A * e^3 * √ρ ∧
        ‖operatorTest m e (inverseAt hv p ρ e) (Y e)‖ ≤ A * (e^2 * √e) * (ρ * √ρ))) :
    Displacement M (blocks m.tr read) (operatorOrbit m) v
      (siteGradient (angularSource K) (radialSource s a b)) p ∧
    (timelikeSites R hv p x y X Y →
      StrictDisplacement M (post (pair R s.Ω) (blocks m.tr read))
        (post (pair R s.Ω) (operatorOrbit m)) v
        (siteGradient (angularSource K) (radialSource s a b)) p) := by
  obtain ⟨A,hs,hxy⟩ := sizes
  let c := dottedWeights p.spinor
  let k := rayWeights p.spinor
  let J := max (4 * ∑ i, ‖c i‖) (2 * ∑ i, ‖k i‖)
  let C := max (max 1 A) J
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left _ A).trans (le_max_left _ J))
  have hA : A ≤ C := (le_max_right _ A).trans (le_max_left _ J)
  have hc : 4 * ∑ i, ‖c i‖ ≤ C := (le_max_left _ _).trans (le_max_right _ J)
  have hk : 2 * ∑ i, ‖k i‖ ≤ C := (le_max_right _ _).trans (le_max_right _ J)
  let P := limitSix (separatedSix v x y)
  let D ρ := waveTerms q p.spinor (inverseAt hv p ρ) P X Y
  apply shared_displacement (B := B) (P := fun ρ => testSix m (inverseAt hv p ρ) P)
    (F := D) hv hR comm move hC hc hk
    (fun ρ hρ => increase_even (hs ρ hρ).1 hA)
    (fun ρ hρ => increase_odd hρ.1 (hs ρ hρ).2 hA)
  filter_upwards [origin,hxy] with e source small
  intro he ρ hρ
  obtain ⟨start,plus,minus⟩ := source he
  obtain ⟨smallX,smallY⟩ := small ρ hρ
  obtain ⟨dq,dp,_⟩ := wave_actions q p.spinor (inverseAt hv p ρ) P X Y he.1
  have he' := he.1
  have hρ' := hρ.1
  refine ⟨wave_reads q p.spinor (inverseAt hv p ρ) P X Y e,
    smallX.trans ?_,smallY.trans ?_,dq _,fun t _ => dq _,dp _,
    physical_match align hx hy time share he start plus minus (inverseAt hv p ρ) ρ⟩
  · gcongr
  · gcongr

#print axioms XuGap.Compose.increase_even
#print axioms XuGap.Compose.increase_odd
#print axioms XuGap.Compose.site_estimates
end XuGap
