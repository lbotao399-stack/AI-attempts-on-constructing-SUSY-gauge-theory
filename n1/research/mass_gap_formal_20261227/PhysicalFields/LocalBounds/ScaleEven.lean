import LocalBounds.ScaleOdd
import LocalBounds.EvenBox
import LocalBounds.BandLaw

/-!
# The two chiral variations in physical coordinates

Apply the derivative identity at the physical energy e/r. The two
powers of the scaled charge and the energy factor cancel exactly.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1800000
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



theorem Compose.scale_derivative {r e ρ x y z : ℝ} (hr : 0 < r) (Δ : ℝ)
    (ineq : ((e/r)*ρ)*x ≤ 2 * Real.sqrt (e/r) * (y+z)) :
    (e*ρ)*(r^Δ*x) ≤ 2 * Real.sqrt e * (r^(Δ+1/2)*y+r^(Δ+1/2)*z) := by
  have hs : Real.sqrt r * Real.sqrt (e/r) = Real.sqrt e := by
    rw [← Real.sqrt_mul hr.le,mul_div_cancel₀ _ hr.ne']
  calc
    _ = (r*r^Δ)*(((e/r)*ρ)*x) := by field_simp; ring
    _ ≤ (r*r^Δ)*(2*Real.sqrt (e/r)*(y+z)) :=
      mul_le_mul_of_nonneg_left ineq (by positivity)
    _ = _ := by
      rw [← hs,Real.rpow_add hr,← Real.sqrt_eq_rpow]
      calc
        _ = ((Real.sqrt r)^2*r^Δ)*(2*Real.sqrt (e/r)*(y+z)) := by rw [Real.sq_sqrt hr.le]
        _ = _ := by ring

include unit mul strong motion in
theorem Compose.scale_even (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L)
    (j : ℝ) (N : ℕ) (M R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (hr : 0 < r) (Δ : ℝ) (P : ℕ → Ops D) {N₀ : ℕ} {M₀ : ℝ},
      wholeBounds s P M₀ N₀ → wholeBounds (unitSector s hr) (scaleWord r Δ P) M N →
      (∀ i, LinePoly F g q.positive (diamond 0 (r*R)) false (P i)) →
      wordBoost T (rayAxis p.spinor) j P → ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      r^Δ * ‖operatorTest m (e/r) (inverseAt hv p ρ (e/r)) (wordValue s P (e/r))‖ ≤
        K * (‖packetWeight j e‖ * e) * Real.sqrt ρ := by
  obtain ⟨K,hK,b⟩ := scale_odd g q.positive T unit mul strong motion loc
    (probe_axis p) (j+1/2) hv p.unit.le (reciprocalProfile p) (N+1) (4*M) R
  refine ⟨2*(K+K),by positivity,?_⟩
  intro r hr Δ P N₀ M₀ h hs hp wt e he ρ hρ
  have a := ray_bounds q (companion p) h
  have a' := scale_ray_bounds q (companion p) hr hs
  have pol := chiral_sequence g q.positive var p.spinor hp
  have vs := ray_variations q (companion p) h
  have hw := word_weight T m h wt
  have w := weyl_weights q T unit mul strong motion law p
  have b₁ := b r hr (Δ+1/2) _ a.1 a'.1 pol.1
    (spin_to_word T m a.1 (variation_weight vs.1 hw w.1 w.2)) e he ρ hρ
  have b₂ := b r hr (Δ+1/2) _ a.2 a'.2 pol.2
    (spin_to_word T m a.2 (variation_weight vs.2 hw w.2 w.1)) e he ρ hρ
  apply le_of_mul_le_mul_left _ (mul_pos he.1 hρ)
  exact (scale_derivative hr (e:=e) Δ (variation_word_bound q hv p (div_pos he.1 hr) hρ h)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add b₁ b₂)
      (by positivity : 0 ≤ 2 * Real.sqrt e)).trans_eq (even_box_cost he.1 _ _ _ _))

#print axioms XuGap.Compose.scale_derivative
#print axioms XuGap.Compose.scale_even
end XuGap
