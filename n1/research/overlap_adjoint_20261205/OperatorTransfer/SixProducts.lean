import OrderedTransfer
import OddPower
import LocalBounds.SiteWeights

/-!
# The six transferred products with one common constant

Keep the site ordering of separatedSix. The third field has boost
weight 1/2 even though its energy power is 5/2.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose SpatialInsertion
attribute [local instance] spinTopology

variable {g : Generators m} {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} (q : Charges g P.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {K u ρ L : ℝ} {n : Spatial}
    {v : ℂ} {I : Finset UniformGradient.Chart} {M R : ℝ} {d : ℕ}
    {W : ℕ → Ops D}
open UniformGradient

open Asymptotics Displace.Terms
local notation "lo" => 𝓝[>] (0:ℝ)

def sitePowers (P : PointFamily m Λ) (ℓ : Fin 4 → Λ) : Prop :=
  (P.point (ℓ 0)).block =O[lo] (fun E : ℝ => E^(2:ℝ)) ∧
  (P.point (ℓ 2)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)) ∧
  (P.point (ℓ 3)).block =O[lo] (fun E : ℝ => E^(3:ℝ))

theorem five_halves (hr : 0 < r) : r^((5:ℝ)/2) = r^2 * √r := by
  rw [show (5:ℝ)/2 = ((2:ℕ):ℝ) + 1/2 by norm_num,Real.rpow_add hr,Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]

include unit mul strong cov in
theorem six (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe I) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents P ℓ v x)
    (p₀ : P.parity (ℓ 0) = false) (p₁ : P.parity (ℓ 1) = true)
    (p₂ : P.parity (ℓ 2) = true) (p₃ : P.parity (ℓ 3) = false)
    (wt : siteWeights T P p ℓ) (low : sitePowers P ℓ) :
    ∃ A : ℝ, ∀ C : ℝ, A ≤ C → ∀ ρ ∈ Ioc (0:ℝ) 1,
      (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Even ρ C ∧
      (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Odd ρ C := by
  obtain ⟨l0,l2,l3⟩ := low
  obtain ⟨w0,w1,w2,w3⟩ := wt
  have l1 : (P.point (ℓ 1)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)) := by
    have a := odd_power g q.positive T unit mul strong cov loc p₁ 1 (probe_axis p)
      (by norm_num; exact w1)
    norm_num at a
    exact a
  obtain ⟨B,hB⟩ := ordered_even q T unit mul strong cov loc var law hv p (ℓ 3) (ℓ 0)
    (α := 3) (β := 2) (by norm_num) (by norm_num) l3 l0 w3 w0
    (by rw [p₃,p₀]; rfl) (by norm_num)
  obtain ⟨S,hS⟩ := ordered_even q T unit mul strong cov loc var law hv p (ℓ 0) (ℓ 3)
    (α := 2) (β := 3) (by norm_num) (by norm_num) l0 l3 w0 w3
    (by rw [p₀,p₃]; rfl) (by norm_num)
  obtain ⟨E,hE⟩ := ordered_even q T unit mul strong cov loc var law hv p (ℓ 2) (ℓ 1)
    (α := 5/2) (β := 5/2) (by norm_num) (by norm_num) l2 l1 w2 w1
    (by rw [p₂,p₁]; rfl) (by norm_num)
  obtain ⟨A,hA⟩ := ordered_even q T unit mul strong cov loc var law hv p (ℓ 1) (ℓ 2)
    (α := 5/2) (β := 5/2) (by norm_num) (by norm_num) l1 l2 w1 w2
    (by rw [p₁,p₂]; rfl) (by norm_num)
  obtain ⟨U,hU⟩ := ordered_odd q T unit mul strong cov loc hv p (ℓ 1) (ℓ 0)
    (α := 5/2) (β := 2) (by norm_num) (by norm_num) l1 l0 w1 w0
    (by rw [p₁,p₀]; rfl) (by norm_num)
  obtain ⟨V,hV⟩ := ordered_odd q T unit mul strong cov loc hv p (ℓ 0) (ℓ 1)
    (α := 2) (β := 5/2) (by norm_num) (by norm_num) l0 l1 w0 w1
    (by rw [p₀,p₁]; rfl) (by norm_num)
  refine ⟨2*(|B|+|S|+|E|+|A|+|U|+|V|),?_⟩
  intro C hc ρ hρ
  have b := le_abs_self B
  have s₀ := le_abs_self S
  have ee := le_abs_self E
  have aa := le_abs_self A
  have uu := le_abs_self U
  have vv := le_abs_self V
  have abs0 : 0 ≤ |B| ∧ 0 ≤ |S| ∧ 0 ≤ |E| ∧ 0 ≤ |A| ∧ 0 ≤ |U| ∧ 0 ≤ |V| :=
    ⟨abs_nonneg _,abs_nonneg _,abs_nonneg _,abs_nonneg _,abs_nonneg _,abs_nonneg _⟩
  obtain ⟨nB,nS,nE,nA,nU,nV⟩ := abs0
  have h₂ (r : ℝ) : r^(2:ℝ) = r^2 := by simp
  have h₃ (r : ℝ) : r^(3:ℝ) = r^3 := by simpa using Real.rpow_natCast r 3
  constructor
  · intro r u hr hu
    have h₅ := five_halves (zero_lt_one.trans_le hr)
    have up {x : ℝ} (le : x ≤ C/2) : x * u^3 * √ρ ≤ C/2 * u^3 * √ρ := by
      have := hu.1
      gcongr
    refine ⟨?_,?_,?_,?_⟩
    · have h := hB r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 0 r = orderedWord g q.positive P (ℓ 3) (ℓ 0) p.w r
        from site_ordered q ℓ (p:=p) hx 0 r)] at h
      simp only [h₂,h₃] at h
      exact h.trans (up (show B ≤ C/2 by linarith))
    · have h := hS r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 1 r = orderedWord g q.positive P (ℓ 0) (ℓ 3) p.w r
        from site_ordered q ℓ (p:=p) hx 1 r)] at h
      simp only [h₂,h₃] at h
      exact h.trans (up (show S ≤ C/2 by linarith))
    · have h := hE r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 2 r = orderedWord g q.positive P (ℓ 2) (ℓ 1) p.w r
        from site_ordered q ℓ (p:=p) hx 2 r)] at h
      simp only [h₅] at h
      exact h.trans (up (show E ≤ C/2 by linarith))
    · have h := hA r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 3 r = orderedWord g q.positive P (ℓ 1) (ℓ 2) p.w r
        from site_ordered q ℓ (p:=p) hx 3 r)] at h
      simp only [h₅] at h
      exact h.trans (up (show A ≤ C/2 by linarith))
  · intro r u hr hu
    have h₅ := five_halves (zero_lt_one.trans_le hr)
    have upOdd {x : ℝ} (le : x ≤ C/2) :
        x * (u^2 * √u) * (ρ * √ρ) ≤ C/2 * (u^2 * √u) * (ρ * √ρ) := by
      have := hρ.1
      gcongr
    constructor
    · have h := hU r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 4 r = orderedWord g q.positive P (ℓ 1) (ℓ 0) p.w r
        from site_ordered q ℓ (p:=p) hx 4 r)] at h
      simp only [h₂,h₅] at h
      exact h.trans (upOdd (show U ≤ C/2 by linarith))
    · have h := hV r hr u hu ρ hρ.1
      rw [← (show siteWord v x x 5 r = orderedWord g q.positive P (ℓ 0) (ℓ 1) p.w r
        from site_ordered q ℓ (p:=p) hx 5 r)] at h
      simp only [h₂,h₅] at h
      exact h.trans (upOdd (show V ≤ C/2 by linarith))

#print axioms XuGap.EnergyUnits.five_halves
#print axioms XuGap.EnergyUnits.six
end EnergyUnits
end XuGap
