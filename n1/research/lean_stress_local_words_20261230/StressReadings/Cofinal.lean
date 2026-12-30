import StressReadings.Profile

/-! Cofinal radii recover the original U13 word hypothesis. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
def AllWalls (T : Theory) : Prop :=
  ∀ (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test), InDiamond n h → defect T n ν V h = 0

theorem cover_diamond {h : Test} (hc : HasCompactSupport h) (R : ℝ) :
    ∃ n : ℕ, R ≤ (n : ℝ) + 1 ∧ InDiamond n h := by
  obtain ⟨s, hs⟩ := (show IsCompact (tsupport h) from hc).bddAbove_image
    (timePart.continuous.abs.add spatialPart.continuous.norm).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max R s)
  refine ⟨n, by linarith [le_max_left R s], fun x hx => ?_⟩
  rw [spaceSq_eq, Real.sqrt_sq (norm_nonneg _)]
  exact lt_of_le_of_lt (hs (mem_image_of_mem _ hx)) ((le_max_right R s).trans_lt hn)

/-- Exact commutation at the prescribed integer walls gives cofinal witnesses. -/
theorem words_of_walls (hw : AllWalls T) : StressWords T := by
  intro ν V h hc v _ w _ ε R he
  obtain ⟨n, hr, hD⟩ := cover_diamond hc R
  refine ⟨n + 1, hr, fun f hf => ?_⟩
  have e : f = wall n := by ext x; rw [hf, wall_eval]
  subst f
  change ‖⟪(w : T.H), (defect T n ν V h v : T.H)⟫_ℂ‖ < ε
  rw [hw n ν V h hD, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right, norm_zero]
  exact he

theorem charge_of_walls (hf : Fields T) (hl : Locality T)
    (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (hw : AllWalls T) : StressCharge T :=
  stressCharge hf hl even cons (words_of_walls hw)

theorem walls_iff_words (hf : Fields T) (hl : Locality T)
    (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) :
    AllWalls T ↔ StressWords T :=
  ⟨words_of_walls, fun hw => wall_zero (stressCharge hf hl even cons hw)⟩

#print axioms StressReadings.AllWalls
#print axioms StressReadings.cover_diamond
#print axioms StressReadings.words_of_walls
#print axioms StressReadings.charge_of_walls
#print axioms StressReadings.walls_iff_words

end StressReadings
