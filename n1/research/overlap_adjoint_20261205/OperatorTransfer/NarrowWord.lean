import NarrowOdd
import LocalBounds.SiteDiamond

/-!
# The anisotropic bound for odd variations of a local limit

Use the unit separation instance to retain the same compact
time window and the original field on the smooth domain.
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

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {F K u ρ L : ℝ} {n : Spatial}

variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ}


open UniformGradient
variable {z : Z} {α : ℝ}

variable {A : Ops D} {W : ℕ → Ops D} {M R : ℝ} {d : ℕ}

theorem unit_word_box (loc : P.Local g pos t)
    (h : wholeBounds s W M d)
    (poly : ∀ i, LinePoly P g pos (diamond 0 R) true (W i))
    (Q : Spatial ≃ₗᵢ[ℝ] Spatial) (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • (m.tr 1).orbit
        ((limitPoint m h).block 1) (merge (0,Q y))‖ ≤
      localityCost (2*(R+1)) M M d d outerTime * √(b 0 * b 1 * b 2) := by
  have h₀ : wholeBounds (sector s zero_lt_one) W M d := by
    refine ⟨h.1,fun e he => ?_⟩
    simp only [cut_units s zero_lt_one he,div_one]
    exact h.2 e he
  have h₁ := word_box g pos loc zero_lt_one h₀ (R := R) (by simpa only [one_mul] using poly) Q b hb
  have h₂ : (limitPoint (motion m zero_lt_one) h₀).block 1 = (limitPoint m h).block 1 := by
    rw [← limit_point_value _ h₀ zero_lt_one,← limit_point_value _ h zero_lt_one]
    simp only [cut_units s zero_lt_one zero_lt_one,div_one]
  have h₃ (Y : OpH) (x : Spacetime) :
      ((motion m zero_lt_one).tr 1).orbit Y x = (m.tr 1).orbit Y x := by
    change (m.tr (1/1)).orbit Y ((1:ℝ) • x) = _
    rw [one_smul,div_one]
  simpa only [h₂,h₃] using h₁

include unit mul strong cov in
theorem narrow_word (loc : P.Local g pos t) (hz : direction z 0 = 1)
    (hd : det z (perp z) = 1) (l : ℕ) (h : wholeBounds s W M d)
    (poly : ∀ i, LinePoly P g pos (diamond 0 R) true (W i))
    (wt : wordBoost T (rayAxis z) ((l:ℝ)+1/2) W) :
    oddPatch m hd l (wordValue s W) := by
  intro f
  obtain ⟨C,hC,bd⟩ := narrow_odd g pos T unit mul strong cov hz hd _ l
    (word_weight T m h wt) (cost_nonneg _ _ _ _ _ _) (unit_word_box g pos loc h poly) f
  refine ⟨C,hC,fun e he u hu => ?_⟩
  rw [wordValue,limit_point_value m h he.1]
  exact bd e he u hu

#print axioms XuGap.EnergyUnits.unit_word_box
#print axioms XuGap.EnergyUnits.narrow_word
end EnergyUnits
end XuGap
