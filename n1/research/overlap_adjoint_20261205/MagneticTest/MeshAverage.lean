import MeshValue

/-!
# No estimate on the diagonal is used in the finite weighted sum
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

variable {m : ℕ} (u i : FlatSite (m+3) → ℝ) (r₀ : ℂ)

def centersAgree (L : OrderedBoxes v w d A l) {m : ℕ} (u i : FlatSite (m+3) → ℝ)
    (r₀ : ℂ) : Prop :=
  ∀ x y, u x ≠ 0 → i y ≠ 0 → sameValue L m x y r₀

theorem average_value (B : centersAgree L u i r₀) :
    Tendsto (fun t => testPair (L.stage t) (interpolate u) (interpolate i)) inOrder
      (𝓝 (r₀.re * (profileMass S (interpolate u)*profileMass S (interpolate i)))) := by
  have e : 2 < m+3 := by omega
  simp_rw [test_weighted,interpolate_mass e]
  simp only [sum_mul]
  simp only [mul_sum]
  apply tendsto_finset_sum
  intro x _
  apply tendsto_finset_sum
  intro y _
  by_cases hx : u x = 0
  · simp only [hx,zero_mul,mul_zero]; exact tendsto_const_nhds
  by_cases hy : i y = 0
  · simp only [hy,zero_mul,mul_zero]; exact tendsto_const_nhds
  convert ((center_real L (B x y hx hy)).2.const_mul (u x * i y)) using 2
  ring

theorem weighted_zero_imaginary (B : centersAgree L u i r₀) :
    r₀.im * (profileMass S (interpolate u)*profileMass S (interpolate i)) = 0 := by
  have e : 2 < m+3 := by omega
  simp only [interpolate_mass e,sum_mul]
  simp only [mul_sum]
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  by_cases hx : u x = 0
  · simp [hx]
  by_cases hy : i y = 0
  · simp [hy]
  simp [(center_real L (B x y hx hy)).1]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.average_value
#print axioms XuGap.MagneticGrid.weighted_zero_imaginary
