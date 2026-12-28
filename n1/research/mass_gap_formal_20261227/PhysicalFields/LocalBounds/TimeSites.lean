import LocalBounds.TimeFamilies
import LocalBounds.TimeEndpoint

/-!
# The C2 site and endpoint inputs from the same four fields

The component identifications below contain only single smears of
the original point fields. Both signs of the spatial displacement
use the same labels and the same time test.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    (F : PointFamily m Λ) {q : Charges g F.grade} (ℓ : Fin 4 → Λ)
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
local notation "OpH" => H →L[ℂ] H

def Compose.siteComponents (v : ℂ) (x : ℕ → ℝ → physicalSite q z w) : Prop :=
  ∀ j r, ((x j r).center v).s = siteRead g q.positive (F.point (ℓ 0)) j (coordinates (r • w)) ∧
    (x j r).a = siteRead g q.positive (F.point (ℓ 1)) j (coordinates (r • w)) ∧
    (x j r).e = siteRead g q.positive (F.point (ℓ 2)) j (coordinates (r • w)) ∧
    (x j r).b = siteRead g q.positive (F.point (ℓ 3)) j (coordinates (r • w))

theorem Compose.first_component (h : siteComponents F ℓ v x) (i : Fin 8) (j : ℕ) (r : ℝ) :
    firstSite v (x j (r/2)) i =
      siteRead g q.positive (F.point (ℓ (siteTag i false))) j (sitePosition w r false) := by
  obtain ⟨hs,ha,he,hb⟩ := h j (r/2)
  fin_cases i
  · exact hb
  · exact hs
  · exact he
  · exact ha
  · exact ha
  · exact hs
  · exact he
  · exact hs

theorem Compose.second_component (h : siteComponents F ℓ v x) (i : Fin 8) (j : ℕ) (r : ℝ) :
    secondSite v (x j (-(r/2))) i =
      siteRead g q.positive (F.point (ℓ (siteTag i true))) j (sitePosition w r true) := by
  obtain ⟨hs,ha,he,hb⟩ := h j (-(r/2))
  rw [neg_smul] at hs ha he hb
  fin_cases i
  · exact hs
  · exact hb
  · exact ha
  · exact he
  · exact hs
  · exact ha
  · exact hs
  · exact he

theorem Compose.time_sites (loc : F.Local g q.positive t) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F ℓ v x) (hy : siteComponents F ℓ v y) :
    timeSites s.pieces v x y := by
  refine ⟨siteOrder F ℓ,siteCost F ℓ,outerTime,timeFamily g q.positive F loc ℓ hw hu,
    fun _ => innerTime,averagedFamily g q.positive F loc ℓ hw hu,
    (Chart.cost_nonneg _).trans (site_cost F ℓ 0),family_average g q.positive F loc ℓ hw hu,?_,?_⟩
  · intro a j
    rw [first_component F ℓ hx]
    rfl
  · intro a j
    rw [second_component F ℓ hy]
    rfl

open UniformGradient

theorem Compose.component_endpoints {V : Type*} [AddCommGroup V] [Module ℂ V]
    {read : ℝ → V →ₗ[ℂ] OpH} {a : V} (he : 0 < e)
    (matchA : (F.point (ℓ 1)).block e = read e a)
    (hx : siteComponents F ℓ v x) (hy : siteComponents F ℓ v y) :
    limUnder atTop (fun j => cutAt s e (x j (1/2)).a) =
      (blocks m.tr (positive read)).raw e a ((1/2:ℝ) • w) ∧
    limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a) =
      (blocks m.tr (positive read)).raw e a (-((1/2:ℝ) • w)) := by
  have match' : (F.point (ℓ 1)).block e = positive read e a := by
    rw [positive,if_pos he,matchA]
  constructor
  · simp_rw [fun j => (hx j (1/2)).2.1]
    rw [site_cut_value g q.positive _ he,match']
    rfl
  · simp_rw [fun j => (hy j (-(1/2))).2.1]
    rw [neg_smul,site_cut_value g q.positive _ he,match']
    rfl

#print axioms XuGap.Compose.first_component
#print axioms XuGap.Compose.second_component
#print axioms XuGap.Compose.time_sites
#print axioms XuGap.Compose.component_endpoints
end XuGap
