import TargetLocalWard.Detector

/-! A smooth Wilson test for the universal null directions of the Hessian. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open scoped Classical
variable {P : Set (Edge N)}
theorem detects_nonneg (P : Set (Edge N)) (x : Frame N) :
    0 ≤ hess (readField (ordered N) (detector P)) x x := by
  rw [detects_all]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem detects_iff (P : Set (Edge N)) (x : Frame N) :
    hess (readField (ordered N) (detector P)) x x = 0 ↔ OnGradient P x := by
  constructor
  · intro hz a
    rw [detects_all] at hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hz a (Finset.mem_univ _)
    refine (exact_iff P (x a)).mpr fun e he => ?_
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp hz' ⟨e,he⟩ (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp h
  · intro h
    exact ward_right (detects_law _ _) ((detects_smooth P).of_le (by norm_num)).contDiffAt x h

theorem detects_positive (P : Set (Edge N)) (x : Frame N) :
    0 < hess (readField (ordered N) (detector P)) x x ↔ ¬OnGradient P x := by
  rw [← detects_iff]
  exact (detects_nonneg P x).lt_iff_ne.trans (ne_comm)

theorem universal_iff (P : Set (Edge N)) (x : Frame N) :
    (∀ f : GaugeField N → ℝ, f 1 = 0 → PatchLaw (ordered N) P f →
      ContDiff ℝ 6 (readField (ordered N) f) →
      hess (readField (ordered N) f) x x = 0) ↔ OnGradient P x := by
  constructor
  · intro h
    exact (detects_iff P x).mp (h _ (detects_zero P) (detects_law _ P) (detects_smooth P))
  · intro h f _ hl hd
    exact ward_right hl (hd.of_le (by norm_num)).contDiffAt x h

end
end TargetLocalWard

#print axioms TargetLocalWard.detects_nonneg
#print axioms TargetLocalWard.detects_iff
#print axioms TargetLocalWard.detects_positive
#print axioms TargetLocalWard.universal_iff
