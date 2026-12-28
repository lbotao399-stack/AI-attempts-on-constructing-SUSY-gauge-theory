import LocalBounds.BoxDerivative
import LocalBounds.WordBox
import LocalBounds.EvenSource

/-!
# An even source at any ray weight

The two odd fields come from the same actual sequence, on a common
cut and transfer profile. Both half weights are derived from the
dotted transformation law.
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


theorem Compose.even_box_cost {e : ℝ} (he : 0 < e)
    (j K L ρ : ℝ) :
    2 * Real.sqrt e *
      (K * (‖packetWeight (j+1/2) e‖ * e) * (ρ * Real.sqrt ρ) +
       L * (‖packetWeight (j+1/2) e‖ * e) * (ρ * Real.sqrt ρ)) =
      (e*ρ) * (2*(K+L) * (‖packetWeight j e‖ * e) * Real.sqrt ρ) := by
  rw [packet_add,norm_mul,packet_half he,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ = ((Real.sqrt e)^2 * ρ) * (2*(K+L) * (‖packetWeight j e‖ * e) * Real.sqrt ρ) := by ring
    _ = _ := by rw [Real.sq_sqrt he.le]

include unit mul strong motion in
theorem Compose.even_word_box (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L)
    (h : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wt : wordBoost T (rayAxis p.spinor) j P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) (wordValue s P e)‖ ≤
        K * (‖packetWeight j e‖ * e) * Real.sqrt ρ := by
  have b := ray_bounds q (companion p) h
  have pol := chiral_sequence g q.positive var p.spinor hp
  have vs := ray_variations q (companion p) h
  have hw := word_weight T m h wt
  have w := weyl_weights q T unit mul strong motion law p
  obtain ⟨K,hK,b₁⟩ := word_divided g q.positive T unit mul strong motion loc b.1 pol.1
    (probe_axis p) (variation_weight vs.1 hw w.1 w.2) hv p.unit.le (reciprocalProfile p)
  obtain ⟨J,hJ,b₂⟩ := word_divided g q.positive T unit mul strong motion loc b.2 pol.2
    (probe_axis p) (variation_weight vs.2 hw w.2 w.1) hv p.unit.le (reciprocalProfile p)
  refine ⟨2*(K+J),by positivity,?_⟩
  intro e he ρ hρ
  apply le_of_mul_le_mul_left _ (mul_pos he.1 hρ)
  exact (variation_word_bound q hv p he.1 hρ h).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (b₁ e he ρ hρ) (b₂ e he ρ hρ))
      (by positivity : 0 ≤ 2 * Real.sqrt e)).trans_eq (even_box_cost he.1 _ _ _ _))

theorem Compose.nat_packet_norm {e : ℝ} (he : 0 < e) (k : ℕ) :
    ‖packetWeight k e‖ = e^k := by
  rw [packetWeight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_inv,neg_mul,neg_neg,← Real.rpow_def_of_pos he,Real.rpow_natCast]

include unit mul strong motion in
theorem Compose.even_operator_bound (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L)
    (h : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wt : wordBoost T (rayAxis p.spinor) 2 P) {X : ℝ → H →L[ℂ] H}
    (hx : X =ᶠ[lo] wordValue s P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e : ℝ in lo, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) (X e)‖ ≤ K * e^3 * Real.sqrt ρ := by
  obtain ⟨K,hK,hb⟩ := even_word_box q T unit mul strong motion loc var law hv p h hp wt
  refine ⟨K,hK,?_⟩
  filter_upwards [hx,Ioc_mem_nhdsGT zero_lt_one] with e he he'
  intro ρ hρ
  rw [he]
  refine (hb e he' ρ hρ).trans_eq ?_
  have hw := nat_packet_norm he'.1 2
  norm_num at hw
  rw [hw]
  ring

#print axioms XuGap.Compose.even_box_cost
#print axioms XuGap.Compose.even_word_box
#print axioms XuGap.Compose.nat_packet_norm
#print axioms XuGap.Compose.even_operator_bound
end XuGap
