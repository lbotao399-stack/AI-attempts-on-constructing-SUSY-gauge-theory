import SoftRank.Test

/-! The same probability input works simultaneously at all positive filter orders. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}

def basicWeight (β m : ℝ) (U : Config n) := gaugeDensity β U * ‖vacuum U m‖

theorem from_zero (hp : 0 < p) : density (n:=n) β m p 0 = basicWeight β m := by
  funext U
  unfold density basicWeight
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  rw [zero_pressure β U m h hp]

def massOf (β m : ℝ) (V : Set (Config n)) :=
  ∫ U in V, basicWeight β m U ∂linkMeasure n

def base (β m : ℝ) (n : ℕ) [NeZero n] :=
  ∫ U : Config n, basicWeight β m U ∂linkMeasure n

theorem reference_eq (hp : 0 < p) : comparison β m p 0 n = base β m n := by
  rw [comparison,base,from_zero hp]

theorem original_base (e : Even n) (hm : 0 ≤ m) :
    (base β m n : ℂ) = denominator (n:=n) β m := by
  rw [← reference_eq (by decide : 0 < 4)]
  exact same_vacuum β m 4 e hm (by decide)

theorem limit_mass {ε : ℝ} (he : 0 < ε)
    (h : ∀ m, 0 < m → m ≤ ε → c * base β m n ≤ massOf β m V) :
    c * base β 0 n ≤ massOf β 0 V := by
  unfold massOf at *
  simp only [← from_zero (by decide : 0 < 1),← reference_eq (by decide : 0 < 1)] at *
  exact massless_event ε he h

def ready (β m t : ℝ) (n : ℕ) [NeZero n] (k : ℕ) : Prop :=
  0 ≤ m ∧ m ≤ 1 ∧ 0 < t ∧ 0 < base β m n ∧
    ∃ (keep : ℝ → Bool) (b : ℝ) (V : Set (Config n)),
      4*(m^2+b^2) ≤ t^2 ∧ (∀ d, keep d → d ≤ b^2) ∧ MeasurableSet V ∧
      (∀ U ∈ V, gaugeDensity β U ≠ 0 → included U keep k) ∧
      (1/2)*base β m n ≤ massOf β m V

def quota (k : ℕ) : ℝ := 2^k * (1/2)

theorem ready.cost (h : ready β m t n k) (hp : 0 < p) :
    quota k * base β m n ≤ comparison β m p t n := by
  obtain ⟨hm,hb,_,_,keep,b,V,ht,hd,hv,hk,hc⟩ := h
  have ht' : 2^2 * (m^2+b^2) ≤ t^2 := by linarith
  have e := probability_lower (β:=β) (p:=p) (c:=1/2) hm hb hp (by norm_num : (1:ℝ) ≤ 2)
    ht' hd hv hk (by rw [reference_eq hp,from_zero hp]; exact hc)
  rwa [reference_eq hp] at e

#print axioms SoftRank.basicWeight
#print axioms SoftRank.from_zero
#print axioms SoftRank.massOf
#print axioms SoftRank.base
#print axioms SoftRank.reference_eq
#print axioms SoftRank.original_base
#print axioms SoftRank.limit_mass
#print axioms SoftRank.ready
#print axioms SoftRank.quota
#print axioms SoftRank.ready.cost

end SoftRank
end
