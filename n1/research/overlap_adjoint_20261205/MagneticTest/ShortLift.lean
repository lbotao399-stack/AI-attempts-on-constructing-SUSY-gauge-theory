import SmallChart

/-!
# Support control including seams and the unique small lift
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
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}

def liftBox (ρ : ℝ) (x y : MagCoord) (z : Fin 4 → ℤ) : Prop :=
  ∀ i, |y i - x i - (z i:ℝ)| ≤ ρ

theorem cell_support (p : 0 < ρ) (r : ρ < 1/2)
    (a : y ∈ tsupport (cellBump ρ x)) : ∃ z, liftBox ρ x y z := by
  have b (i : Fin 4) : cos (ρ*(2*π)) ≤ cos ((y i-x i)*(2*π)) := by
    have u : tsupport (cellBump ρ x) ⊆
        {y : MagCoord | cos (ρ*(2*π)) ≤ cos ((y i-x i)*(2*π))} := by
      apply closure_minimal _ (isClosed_le continuous_const
        (Real.continuous_cos.comp (((continuous_apply i).sub continuous_const).mul continuous_const)))
      intro v e
      have h := prod_ne_zero_iff.mp (show cellBump ρ x v ≠ 0 from e) i (mem_univ _)
      exact le_of_lt (sub_pos.mp (not_le.mp fun z => h (smoothTransition.zero_of_nonpos z)))
    exact u a
  choose z hz using fun i => reduced_cos p r (b i)
  exact ⟨z,hz⟩

theorem unique_lift (r : ρ < 1/2) {z t : Fin 4 → ℤ} (p : liftBox ρ x y z)
    (q : liftBox ρ x y t) : z = t := by
  funext i
  obtain ⟨a,b⟩ := abs_le.mp (p i)
  obtain ⟨c,d⟩ := abs_le.mp (q i)
  have u : (z i:ℝ) < (t i:ℝ)+1 := by linarith
  have v : (t i:ℝ) < (z i:ℝ)+1 := by linarith
  have e : z i < t i+1 := by exact_mod_cast u
  have h : t i < z i+1 := by exact_mod_cast v
  omega

theorem chart_cover (p : 0 < ρ) (r : ρ < 1/2) :
    ∃ t : Finset MagCoord, ∀ y, ∃ x ∈ t, 0 < cellBump ρ x y := by
  let U (x : MagCoord) := {y | 0 < cellBump ρ x y}
  have o (x) : IsOpen (U x) := isOpen_lt continuous_const (cell_smooth _ _).continuous
  obtain ⟨t,h⟩ := (isCompact_Icc (a:=(0:MagCoord)) (b:=1)).elim_finite_subcover U o
    (fun x _ => Set.mem_iUnion.mpr ⟨x,cell_center p r x⟩)
  refine ⟨t,?_⟩
  intro y
  let y₀ : MagCoord := fun i => Int.fract (y i)
  have b : y₀ ∈ Set.Icc (0:MagCoord) 1 := ⟨fun i => Int.fract_nonneg (y i),
    fun i => (Int.fract_lt_one (y i)).le⟩
  obtain ⟨x,m⟩ := Set.mem_iUnion.mp (h b)
  obtain ⟨hx,a⟩ := Set.mem_iUnion.mp m
  refine ⟨x,hx,?_⟩
  have e := cell_periodic ρ x y₀ (fun i => ⌊y i⌋)
  rw [show shiftedPoint y₀ (fun i => ⌊y i⌋) = y from funext fun i => Int.fract_add_floor (y i)] at e
  rwa [e]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cell_support
#print axioms XuGap.MagneticGrid.unique_lift
#print axioms XuGap.MagneticGrid.chart_cover
