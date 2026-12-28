import RadialProduct

/-! # Vacuum restoration on each of the eight original ordered words -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

open Continuum (hookTests Point space)
open UniformGradient
variable {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade) {v : ℂ} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

def radialVacuum (v : ℂ) (i : Fin 4) : ℂ := if i = 0 then v else 0

theorem radial_sites (hx : siteComponents P₀ ℓ v x) (j : ℕ) (r : ℝ) :
    let a := x j r
    let V := fun i : Fin 4 => edgeSite g₀ q.positive (P₀.point (ℓ i))
      (radialVacuum v i) (coordinates (r • w)) j
    V 0 = (a.center 0).s ∧ V 1 = a.a ∧ V 2 = a.e ∧ V 3 = a.b := by
  dsimp only
  obtain ⟨hs,ha,he,hb⟩ := hx j r
  have h : edgeSite g₀ q.positive (P₀.point (ℓ 0)) v (coordinates (r • w)) j =
      ((x j r).center 0).s := by
    rw [edgeSite,← hs]
    simp [SeparatedSite.center]
    exact (sub_zero ((x j r).s : Ops J.resolution.smooth)).symm
  refine ⟨by simpa [radialVacuum] using h,?_,?_,?_⟩ <;>
    simp [radialVacuum,edgeSite,ha,he,hb]

theorem radial_word (hx : siteComponents P₀ ℓ v x) (h₀ : w 0 = 0) (i : Fin 8) (d t : ℝ) :
    let a := edgePlace (ordered_coordinates t w)
    edgeSpatial g₀ q.positive (P₀.point (ℓ (siteTag i false))) (P₀.point (ℓ (siteTag i true)))
      (radialVacuum v (siteTag i false)) (radialVacuum v (siteTag i true)) a (-a) d =
        inwardWord x d i t := by
  dsimp only
  rw [edgePlace_equator h₀,← map_neg,← neg_smul]
  unfold edgeSpatial inwardWord siteBlock siteWord
  apply congrArg (limUnder atTop)
  funext j
  obtain ⟨s₁,a₁,e₁,b₁⟩ := radial_sites q hx j (Real.exp (-t)/2)
  obtain ⟨s₂,a₂,e₂,b₂⟩ := radial_sites q hx j (-(Real.exp (-t)/2))
  have h₁ : edgeSite g₀ q.positive (P₀.point (ℓ (siteTag i false)))
      (radialVacuum v (siteTag i false)) (coordinates ((Real.exp (-t)/2) • w)) j =
      firstSite 0 (x j (Real.exp (-t)/2)) i := by
    fin_cases i
    · exact b₁
    · exact s₁
    · exact e₁
    · exact a₁
    · exact a₁
    · exact s₁
    · exact e₁
    · exact s₁
  have h₂ : edgeSite g₀ q.positive (P₀.point (ℓ (siteTag i true)))
      (radialVacuum v (siteTag i true)) (coordinates (-(Real.exp (-t)/2) • w)) j =
      secondSite 0 (x j (-(Real.exp (-t)/2))) i := by
    fin_cases i
    · exact s₂
    · exact b₂
    · exact a₂
    · exact e₂
    · exact s₂
    · exact a₂
    · exact s₂
    · exact e₂
  rw [h₁,h₂]

#print axioms XuGap.EnergyUnits.radial_sites
#print axioms XuGap.EnergyUnits.radial_word

end EnergyUnits
end XuGap
