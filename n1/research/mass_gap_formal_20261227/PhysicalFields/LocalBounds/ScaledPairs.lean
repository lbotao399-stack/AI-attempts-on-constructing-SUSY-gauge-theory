import LocalBounds.ScaleEven
import LocalBounds.DyadicCost
import LocalBounds.BoostSites

/-!
# The two ordered pair estimates from single-field powers

The two actual infrared exponents and boost weights are added.
No exponent for a separated product is an input.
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



def Compose.singlePower (A : Point s) (Δ : ℝ) : Prop := ∃ C, pointLow A Δ C

variable {Δ Δ' j' : ℝ} {a' : Λ}

theorem Compose.scale_ordered (loc : F.Local g q.positive t)
    (p : Probe L) (ha : singlePower (F.point a) Δ) (hb : singlePower (F.point a') Δ') :
    ∃ (N : ℕ) (M : ℝ), ∀ k : ℕ, ∀ z : ℝ, 1 ≤ z →
      wholeBounds (unitSector s (by positivity : 0 < (2:ℝ)^k))
        (scaleWord (2^k) (Δ+Δ') (orderedWord g q.positive F a a' p.w (2^k*z))) M N := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨d,hd⟩ := exists_nat_ge (max Δ Δ')
  let labels : Bool → Λ := fun i => if i then a' else a
  let exponent : Bool → ℝ := fun i => if i then Δ' else Δ
  let cost : Bool → ℝ := fun i => if i then B else A
  have low : ∀ i, pointLow (F.point (labels i)) (exponent i) (cost i) := by
    rintro (_ | _)
    · exact hA
    · exact hB
  have cap : ∀ i, exponent i ≤ d := by
    rintro (_ | _)
    · exact (le_max_left _ _).trans hd
    · exact (le_max_right _ _).trans hd
  exact scale_words g q.positive loc low cap p.spatial p.unit

include unit mul strong motion in
theorem Compose.paired_even (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L)
    (ha : singlePower (F.point a) Δ) (hb : singlePower (F.point a') Δ')
    (da : spinWeight T (rayAxis p.spinor) j (F.point a))
    (db : spinWeight T (rayAxis p.spinor) j' (F.point a'))
    (hp : xor (F.parity a) (F.parity a') = false) (hd : Δ+Δ' = 5) (hj : j+j' = 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ), 0 < ρ → ∀ r u : ℝ, 1 ≤ r → u ∈ Ioc (0:ℝ) 1 →
      ‖r^5 • operatorTest m (u/r) (inverseAt hv p ρ (u/r))
        (wordValue s (orderedWord g q.positive F a a' p.w r) (u/r))‖ ≤
        K * u^3 * Real.sqrt ρ := by
  obtain ⟨N,M,h⟩ := scale_ordered q loc p ha hb
  obtain ⟨n₀,M₀,b⟩ := ordered_bounds g q.positive loc p.spatial p.unit a a'
  obtain ⟨K,hK,c⟩ := scale_even q T unit mul strong motion loc var law hv p 2 N M 2
  refine ⟨(2:ℝ)^(5:ℝ)*K,by positivity,?_⟩
  intro ρ hρ r u hr hu
  let f := fun r e => ‖operatorTest m e (inverseAt hv p ρ e)
    (wordValue s (orderedWord g q.positive F a a' p.w r) e)‖
  have l : r^(5:ℝ)*f r (u/r) ≤ (2^(5:ℝ)*K)*(‖packetWeight (2) u‖*u)*Real.sqrt ρ := by
    refine dyadic_lift (by norm_num) (by norm_num) hK (by positivity) f ?_ hr hu
    intro k z hz e he
    have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h₁ := one_le_mul_of_one_le_of_one_le h₂ hz.1
    have fixed := h k z hz.1
    rw [hd] at fixed
    have wt := ordered_boost g q.positive T unit mul strong motion loc p h₁ a a' da db
    rw [hj] at wt
    refine c _ (zero_lt_one.trans_le h₂) _ _ (b _ h₁) fixed ?_ wt e he ρ hρ
    intro i
    have a₁ := scale_inside g q.positive F a a' p.spatial p.unit ⟨hz.1,hz.2.le⟩ h₂ i
    rwa [hp] at a₁
  have h₀ := zero_lt_one.trans_le hr
  have ew : ‖packetWeight 2 u‖ = u^2 := by simpa using nat_packet_norm hu.1 2
  have ex : r^(5:ℝ) = r^5 := by simpa using Real.rpow_natCast r 5
  rw [ex,ew,← pow_succ] at l
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact l

include unit mul strong motion in
theorem Compose.paired_odd (loc : F.Local g q.positive t)
    (hv : v ≠ 0) (p : Probe L)
    (ha : singlePower (F.point a) Δ) (hb : singlePower (F.point a') Δ')
    (da : spinWeight T (rayAxis p.spinor) j (F.point a))
    (db : spinWeight T (rayAxis p.spinor) j' (F.point a'))
    (hp : xor (F.parity a) (F.parity a') = true) (hd : Δ+Δ' = 9/2) (hj : j+j' = 3/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ), 0 < ρ → ∀ r u : ℝ, 1 ≤ r → u ∈ Ioc (0:ℝ) 1 →
      ‖(r^2*Real.sqrt r*r^2) • operatorTest m (u/r) (inverseAt hv p ρ (u/r))
        (wordValue s (orderedWord g q.positive F a a' p.w r) (u/r))‖ ≤
        K * (u^2*Real.sqrt u) * (ρ*Real.sqrt ρ) := by
  obtain ⟨N,M,h⟩ := scale_ordered q loc p ha hb
  obtain ⟨n₀,M₀,b⟩ := ordered_bounds g q.positive loc p.spatial p.unit a a'
  obtain ⟨K,hK,c⟩ := scale_odd g q.positive T unit mul strong motion loc
    (probe_axis p) (3/2) hv p.unit.le p.test N M 2
  refine ⟨(2:ℝ)^(9/2:ℝ)*K,by positivity,?_⟩
  intro ρ hρ r u hr hu
  let f := fun r e => ‖operatorTest m e (inverseAt hv p ρ e)
    (wordValue s (orderedWord g q.positive F a a' p.w r) e)‖
  have l : r^(9/2:ℝ)*f r (u/r) ≤ (2^(9/2:ℝ)*K)*(‖packetWeight (3/2) u‖*u)*(ρ*Real.sqrt ρ) := by
    refine dyadic_lift (by norm_num) (by norm_num) hK (by positivity) f ?_ hr hu
    intro k z hz e he
    have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h₁ := one_le_mul_of_one_le_of_one_le h₂ hz.1
    have fixed := h k z hz.1
    rw [hd] at fixed
    have wt := ordered_boost g q.positive T unit mul strong motion loc p h₁ a a' da db
    rw [hj] at wt
    refine c _ (zero_lt_one.trans_le h₂) _ _ (b _ h₁) fixed ?_ wt e he ρ hρ
    intro i
    have a₁ := scale_inside g q.positive F a a' p.spatial p.unit ⟨hz.1,hz.2.le⟩ h₂ i
    rwa [hp] at a₁
  have h₀ := zero_lt_one.trans_le hr
  have ew : ‖packetWeight (3/2) u‖ = u * Real.sqrt u := by
    convert half_packet_norm hu.1 1 using 2 <;> norm_num
  have ex : r^((9:ℝ)/2) = r^2*Real.sqrt r*r^2 := by
    rw [show (9:ℝ)/2 = ((4:ℕ):ℝ)+1/2 by norm_num,Real.rpow_add h₀,Real.rpow_natCast,← Real.sqrt_eq_rpow]
    ring
  rw [ex,ew,show u * Real.sqrt u * u = u^2 * Real.sqrt u by ring] at l
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact l

#print axioms XuGap.Compose.scale_ordered
#print axioms XuGap.Compose.paired_even
#print axioms XuGap.Compose.paired_odd
end XuGap
