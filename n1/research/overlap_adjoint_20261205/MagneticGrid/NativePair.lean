import BandCount

/-!
# The original occupied graph, finite neutral lift and ordered pair
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}

theorem native_pair (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    let F := d.F
    occupied F = LinearMap.range (onFields (d.H+d.C₀)) ∧
    finrank ℂ (occupied F) + 4 = 6*n^4 ∧ finrank ℂ (missing F) = 4 ∧
    Function.Injective (plusRead (physicalPlus n) (occupied F)) ∧
    LinearMap.range (plusRead (physicalPlus n) (occupied F)) = (missing F)ᗮ ⊓ physicalPlus n ∧
    (∀ u ∈ (missing F)ᗮ ⊓ physicalPlus n, s.ε/(192*n) * ‖u‖ ≤ ‖onFields F u‖) ∧
    measuredPair (missing F) physicalJ K ∧
    (∀ v : occupied F, s.ε/(192*n) * ‖(v:Fields n)‖ ≤
      ‖plusRead (physicalPlus n) (occupied F) v‖) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have e := s.shift.1
  have hd : 0 < s.ε/(96*(n:ℝ)) := by positivity
  have hd' : s.ε/(96*(n:ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hn,s.shift.2.1]
  obtain ⟨proj,ran,_,_⟩ := band_graph d
  obtain ⟨rank,cap,lift⟩ := band_estimates s g d q
  have b (w) (hw : w ∈ (physicalPlus n)ᗮ) :
      s.ε/(96*(n:ℝ)) * ‖w‖ ≤ ‖(occupied d.F)ᗮ.orthogonalProjection w‖ := by
    rw [occupied_complement_norm d.F proj]
    exact lift w hw
  have four := four_missing _ _ hd hd' b rank
  have comm := graph_reality d.F _ proj ran d.transport
  have pair := capture_pair d.F four cap (zero_pair d.F proj comm)
  rw [physicalPlus_rank] at rank
  refine ⟨ran,rank,four,read_injective _ _ hd hd' b,read_range _ _,?_,pair,?_⟩
  · intro u hu
    rw [←proj,← show s.ε/(96*(n:ℝ))/2 = s.ε/(192*n) by ring]
    exact reduced_lower _ _ hd hd' b u hu
  · rw [← show s.ε/(96*(n:ℝ))/2 = s.ε/(192*n) by ring]
    exact read_lower _ _ hd hd' b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.native_pair
