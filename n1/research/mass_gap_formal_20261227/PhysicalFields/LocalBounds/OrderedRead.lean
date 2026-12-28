import LocalBounds.WeylLaw
import LocalBounds.OrderedLocal
import LocalBounds.WordBoost

/-!
The physical even-column estimate at the precise scale u/r, from
the labels of the two time-line factors and their ordered boost law.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}


include unit mul strong motion in
theorem Compose.ordered_read (loc : F.Local g q.positive t)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L) (hρ : 0 < ρ)
    (hr : 1 ≤ r) (a b : Λ) (par : F.parity a = F.parity b)
    (wt : wordBoost T (rayAxis p.spinor) j (orderedWord g q.positive F a b p.w r)) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 j)
      (fun u => operatorTest m (u/r) (inverseAt hv p ρ (u/r))
        (wordValue s (orderedWord g q.positive F a b p.w r) (u/r))) := by
  obtain ⟨d,K,h⟩ := ordered_bounds g q.positive loc p.spatial p.unit a b
  obtain ⟨R,hR⟩ := ordered_local g q.positive F a b p.w r
  rw [par,show xor (F.parity b) (F.parity b) = false by cases F.parity b <;> rfl] at hR
  have hw := h r hr
  exact both_even_radius hr (parent_word_read q T unit mul strong motion loc (probe_axis p)
    turn var hv p hρ hw hR (weyl_weights q T unit mul strong motion law p) (word_weight T m hw wt))

theorem Compose.site_ordered (ℓ : Fin 4 → Λ) {p : Probe L}
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (h : siteComponents F ℓ v x)
    (i : Fin 8) (r : ℝ) :
    siteWord v x x i r =
      orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) p.w r := by
  funext k
  rw [siteWord,first_component F ℓ h,second_component F ℓ h]
  rfl

#print axioms XuGap.Compose.ordered_read
#print axioms XuGap.Compose.site_ordered
end XuGap
