import WordBox
import LocalBounds.WindowControl
import XuGap.ScaledField

/-!
# From an eventual single-field power to all scaled compressions

Use the low-energy estimate only below its own threshold. Above this
threshold the given point energy bound applies, including the region
between the threshold and one. Compare D6.growth for the power five.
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

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {a b : Λ} {M Δ : ℝ} {d : ℕ}
    (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

open Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

theorem eventual_growth (A : Point s) (hp : 0 ≤ Δ)
    (h : A.block =O[lo] (fun E : ℝ => E^Δ)) :
    ∃ C, FieldGrowth A.block Δ C A.order := by
  obtain ⟨B,hB⟩ := isBigO_iff.mp h
  obtain ⟨a,ha,h₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hB
  let C := max (max A.cost B) (A.cost * 2^A.order / a^Δ)
  have hc : A.cost ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hn := A.nonneg.trans hc
  refine ⟨C,hp,hn,?_,?_⟩
  · intro x hx h₁
    by_cases hxa : x ≤ a
    · have h₂ : ‖A.block x‖ ≤ B * ‖x^Δ‖ := h₀ (show x ∈ Ioc 0 a from ⟨hx,hxa⟩)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ x^Δ)] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_right
        ((le_max_right A.cost B).trans (le_max_left _ _)) (by positivity))
    · have hs : A.cost * 2^A.order ≤ C * a^Δ :=
        (div_le_iff₀ (Real.rpow_pos_of_pos ha Δ)).mp (le_max_right _ _)
      exact (A.bound hx).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : 1+x ≤ 2) _) A.nonneg).trans
        (hs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha.le (le_of_not_ge hxa) hp) hn)))
  · intro x hx
    exact (A.bound (by linarith : 0 < x)).trans (mul_le_mul_of_nonneg_right hc
      (pow_nonneg (by linarith) _))

theorem site_growth (A : Point s) (h : FieldGrowth A.block Δ M d) (hp : Δ ≤ 3)
    (hr : 1 ≤ r) (j : ℕ) (x : Spacetime) :
    cutGrowth (sector s (zero_lt_one.trans_le hr))
      ((↑(r^Δ) : ℂ) • siteRead g pos A j x) M (3+d) := by
  have h₀ := zero_lt_one.trans_le hr
  refine ⟨h.constant,fun e he => ?_⟩
  have h₁ := h.scaled (p := 3) (by norm_num; exact hp) hr he
  rw [cut_units s h₀ he,map_smul,norm_smul]
  rw [norm_smul] at h₁
  exact (mul_le_mul_of_nonneg_left
    (site_single_bound g pos A (div_pos he h₀) x j) (norm_nonneg _)).trans h₁

theorem whole_rescale {W : ℕ → Ops D} {N : ℕ} {C : ℝ} (hr : 0 < r)
    (h : wholeBounds s W C N) (z : ℂ)
    (growth : ∀ j, cutGrowth (sector s hr) (z • W j) M d) :
    wholeBounds (sector s hr) (fun j => z • W j) M d := by
  refine ⟨(growth 0).1,fun e he => ⟨?_,fun j => (growth j).2 e he⟩⟩
  simp only [cut_units s hr he,map_smul]
  exact ((cauchy_lim (h.2 (e/r) (div_pos he hr)).1).const_smul z).cauchySeq

theorem value_rescale {W : ℕ → Ops D} (h : wholeBounds s W M d) (he : 0 < e) (z : ℂ) :
    wordValue s (fun j => z • W j) e = z • wordValue s W e := by
  simp only [wordValue,map_smul]
  exact ((cauchy_lim (h.2 e he).1).const_smul z).limUnder_eq

#print axioms XuGap.EnergyUnits.eventual_growth
#print axioms XuGap.EnergyUnits.site_growth
#print axioms XuGap.EnergyUnits.whole_rescale
#print axioms XuGap.EnergyUnits.value_rescale
end EnergyUnits
end XuGap
