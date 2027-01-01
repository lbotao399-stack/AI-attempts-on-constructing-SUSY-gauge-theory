import TargetStressDecay.Scales

/-! Nested energy windows. The cuts act on both sides of each bounded compression. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

structure Cuts (P : ℝ → R) : Prop where
  bound : ∀ x, 0 < x → ‖P x‖ ≤ 1
  left : ∀ x y, 0 < x → x ≤ y → P x * P y = P x
  right : ∀ x y, 0 < x → x ≤ y → P y * P x = P x

def Compress (P T : ℝ → R) : Prop :=
  ∀ x y, 0 < x → x ≤ y → P x * T y * P x = T x

theorem norm_cut_left {A X : R} (h : ‖A‖ ≤ 1) : ‖A * X‖ ≤ ‖X‖ :=
  (norm_mul_le A X).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem norm_cut_right {A X : R} (h : ‖A‖ ≤ 1) : ‖X * A‖ ≤ ‖X‖ :=
  (norm_mul_le X A).trans (mul_le_of_le_one_right (norm_nonneg _) h)

theorem norm_cut {A X : R} (h : ‖A‖ ≤ 1) : ‖A * X * A‖ ≤ ‖X‖ :=
  (norm_cut_right h).trans (norm_cut_left h)

theorem norm_mono {P T : ℝ → R} (p : Cuts P) (h : Compress P T)
    {x y : ℝ} (u : 0 < x) (v : x ≤ y) : ‖T x‖ ≤ ‖T y‖ := by
  rw [← h x y u v]
  exact norm_cut (p.bound _ u)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def height (T : ι → ℝ → R) (E : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ‖T i E‖

theorem le_height (T : ι → ℝ → R) (i : ι) (E : ℝ) : ‖T i E‖ ≤ height T E :=
  Finset.le_sup' (fun i => ‖T i E‖) (Finset.mem_univ i)

theorem height_le {T : ι → ℝ → R} {E b : ℝ} (h : ∀ i, ‖T i E‖ ≤ b) : height T E ≤ b :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem height_nonneg (T : ι → ℝ → R) (E : ℝ) : 0 ≤ height T E :=
  (norm_nonneg _).trans (le_height T (Classical.arbitrary ι) E)

theorem height_mono {P : ℝ → R} {T : ι → ℝ → R} (p : Cuts P)
    (h : ∀ i, Compress P (T i)) (x y : ℝ) (u : 0 < x) (v : x ≤ y) :
    height T x ≤ height T y :=
  height_le fun i => (norm_mono p (h i) u v).trans (le_height _ _ _)

end
end TargetStressDecay

#print axioms TargetStressDecay.Cuts
#print axioms TargetStressDecay.Compress
#print axioms TargetStressDecay.norm_cut_left
#print axioms TargetStressDecay.norm_cut_right
#print axioms TargetStressDecay.norm_cut
#print axioms TargetStressDecay.norm_mono
#print axioms TargetStressDecay.height
#print axioms TargetStressDecay.le_height
#print axioms TargetStressDecay.height_le
#print axioms TargetStressDecay.height_nonneg
#print axioms TargetStressDecay.height_mono
