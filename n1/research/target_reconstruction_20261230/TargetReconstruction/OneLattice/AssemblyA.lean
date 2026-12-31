import TargetReconstruction.OneLattice.Nodes
import TargetReconstruction.Periodic.PointSupport
import TargetReconstruction.Periodic.PointBump

namespace TargetReconstruction.OneLattice.Assembly
open MeasureTheory Filter Paper
open scoped Topology SchwartzMap ContDiff
noncomputable section

variable {V : Type} {k : ℕ} {χ : Fin k → Test}

def factors (χ g : Fin k → Test) (i : Fin k) : Test :=
  SchwartzMap.smulLeftCLM ℂ (χ i) (g i)

theorem factors_apply (χ g : Fin k → Test) (i : Fin k) (x : Space) :
    factors χ g i x = χ i x * g i x :=
  SchwartzMap.smulLeftCLM_apply_apply (χ i).hasTemperateGrowth _ _

theorem smaller (χ g : Fin k → Test) (i : Fin k) :
    tsupport (factors χ g i) ⊆ tsupport (χ i) := by
  rw [show ⇑(factors χ g i) = _ from funext (factors_apply χ g i)]
  exact tsupport_mul_subset_left

def word (v : Fin k → V) (f : Fin k → Test) : Word V := List.ofFn fun i => (v i, f i)

variable {v : Fin k → V}

theorem decreasing (h : Decreasing (word v χ)) (g : Fin k → Test) :
    Decreasing (word v (factors χ g)) := by
  refine ⟨?_, List.pairwise_ofFn.mpr fun {i j} hij x hx y hy =>
    List.pairwise_ofFn.mp h.2 hij x (smaller χ g i hx) y (smaller χ g j hy)⟩
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact (h.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (smaller χ g i)

/-- The same periods work for all products restricted by the cutoffs. -/
theorem longPeriods {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) (h : Decreasing (word v χ)) :
    ∀ᶠ m in atTop, 0 < p m ∧ ∀ g, Separate (p m) (word v (factors χ g)) ∧
      ∀ i, ∀ x ∈ tsupport (factors χ g i), ∀ μ, |x μ| < p m / 2 := by
  have ht := Periodic.Point.timed h
  obtain ⟨C, hC⟩ := Periodic.Point.bounded ht
  filter_upwards [hp.eventually (eventually_gt_atTop 0), Periodic.Point.separate hp ht,
    hp.eventually (eventually_gt_atTop (2*C))] with m hm hs hbox
  refine ⟨hm, fun g => ⟨?_, ?_⟩⟩
  · obtain ⟨δ, hδ, -, ha⟩ := hs
    exact ⟨δ, hδ, (decreasing h g).1, List.pairwise_ofFn.mpr fun {i j} hij x hx y hy =>
      List.pairwise_ofFn.mp ha hij x (smaller χ g i hx) y (smaller χ g j hy)⟩
  · intro i x hx μ
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans_lt
      ((hC _ (List.mem_ofFn.mpr ⟨i, rfl⟩) x (smaller χ g i hx)).trans_lt (by linarith))

def weight (χ : Fin k → Test) (x : Fin k → Space) : ℂ := ∏ i, χ i (x i)

def box (χ : Fin k → Test) := Set.univ.pi fun i => tsupport (χ i)

theorem inBox : Function.support (weight χ) ⊆ box χ :=
  fun _ hx => Set.mem_univ_pi.mpr fun i =>
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))

theorem compactBox (h : ∀ i, HasCompactSupport (χ i)) : IsCompact (box χ) :=
  isCompact_univ_pi fun i => (h i).isCompact

theorem smoothWeight (χ : Fin k → Test) : ContDiff ℝ ∞ (weight χ) :=
  contDiff_prod fun i _ => (χ i).smooth ⊤ |>.comp (contDiff_apply ℝ Space i)

/-- Multiplication by one term of the partition. -/
def localize (χ : Fin k → Test) : Joint k →L[ℂ] Joint k :=
  SchwartzMap.smulLeftCLM ℂ (weight χ)

theorem localize_apply (hc : ∀ i, HasCompactSupport (χ i)) (P : Joint k) (x : Fin k → Space) :
    localize χ P x = weight χ x * P x := by
  have hs : HasCompactSupport (weight χ) :=
    (compactBox hc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal inBox (compactBox hc).isClosed)
  exact SchwartzMap.smulLeftCLM_apply_apply (hs.hasTemperateGrowth (smoothWeight χ)) P x

theorem localize_product (hc : ∀ i, HasCompactSupport (χ i)) {g : Fin k → Test} {P : Joint k}
    (hP : IsProduct g P) : ⇑(localize χ P) = weight (factors χ g) := by
  funext x
  simp only [localize_apply hc, weight, hP x, factors_apply, Finset.prod_mul_distrib]

/-- A finite sum of point evaluations. -/
def latticeForm (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field) :
    Joint k →L[ℂ] ℂ where
  toFun P := latticeCorrelation (N := N) a β c Z l P
  map_add' P Q := by simp [latticeCorrelation, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z P := by
    simp only [latticeCorrelation, smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  cont := continuous_finsetSum _ fun x _ =>
    (continuous_const.mul (TemperedDistribution.delta (fun i => position a (x i))).continuous).mul continuous_const

end
end TargetReconstruction.OneLattice.Assembly
