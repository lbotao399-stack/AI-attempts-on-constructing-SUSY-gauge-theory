import MassLift.Tiles

/-! Smooth masks with one fixed support and all finite derivative bounds. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open Real

theorem roof_support {x : ℝ} (h : roof x ≠ 0) : |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra! e
    apply h
    simp [roof,smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith)]
  · by_contra! e
    apply h
    simp [roof,smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      smoothTransition.one_of_one_le e.le]

theorem window_support {a : ℝ} (ha : 0 < a) :
    tsupport (boxMask a) ⊆ Metric.closedBall 0 (2*a) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have h (j : Fin 4) : ‖x j‖ ≤ a := by
    have e : roof (x j / a) ≠ 0 := by
      intro e
      exact hx (Finset.prod_eq_zero (Finset.mem_univ j) e)
    have hu := roof_support e
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul] at hu
    simpa using hu
  rw [Metric.mem_closedBall,dist_zero_right,PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _j : Fin 4, a^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h j) _
    _ = _ := by simp; ring

theorem smooth_window (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (boxMask a) := by
  unfold boxMask
  apply contDiff_prod (t := (Finset.univ : Finset (Fin 4))) (f := fun j (x : E4) => roof (x j / a))
  intro j _
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => x j / a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.div_const a
  exact (Complex.ofRealCLM.contDiff.comp
    (smoothTransition.contDiff.comp (hp.add (contDiff_const (c := (1 : ℝ)))))).sub
    (Complex.ofRealCLM.contDiff.comp (smoothTransition.contDiff.comp hp))

def localTest (f : E4 → ℂ) (h : ContDiff ℝ (⊤ : ℕ∞) f)
    {c : E4} {a : ℝ} (hs : tsupport f ⊆ Metric.closedBall c a) : Test where
  toFun := f
  smooth' := h
  decay' k n := by
    have ht : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul (h.continuous_iteratedFDeriv
        (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))).norm
    obtain ⟨C,hC⟩ := (isCompact_closedBall c a).exists_bound_of_continuousOn ht.continuousOn
    refine ⟨max 0 C, fun x => ?_⟩
    by_cases mem : x ∈ Metric.closedBall c a
    · exact (le_abs_self _).trans ((hC x mem).trans (le_max_right _ _))
    · have e : iteratedFDeriv ℝ n f x = 0 := by
        by_contra ne
        exact mem (hs (tsupport_iteratedFDeriv_subset n (subset_closure ne)))
      simp [e]

def tile {a : ℝ} (ha : 0 < a) : Test :=
  localTest _ (smooth_window a) (window_support ha)

#print axioms MassLift.roof_support
#print axioms MassLift.window_support
#print axioms MassLift.smooth_window
#print axioms MassLift.localTest
#print axioms MassLift.tile

end MassLift
end
