import TargetReconstruction.Rotation.StepCoeff

/-! # Symmetry of the radial coefficients -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


variable {K : Tensor} {q : ℕ} {L : Test} {a b : I4}

lemma Kills.eq (u : Kills q L) {f g : R} (e : ∀ t : ℝ, 0 < t → f t = g t) :
    L f = L g := by
  rw [← sub_eq_zero,← map_sub]
  apply u
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [e t ht]

lemma axis_ne (i : I4) {t : ℝ} (ht : 0 < t) : t • axis i ≠ 0 :=
  smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by simp [axis]))

lemma rot_axis (ab : a ≠ b) (i : I4) (t : ℝ) :
    rot a b (t • axis i) =
      if i = b then -(t • axis (Equiv.swap a b i)) else t • axis (Equiv.swap a b i) := by
  ext m
  rw [rot_at ab]
  have iff : Equiv.swap a b m = i ↔ m = Equiv.swap a b i := by
    rw [← (Equiv.swap a b).injective.eq_iff (a := m)]
    simp
  simp only [apply_ite (fun z : Space => z m),PiLp.neg_apply,axis,PiLp.smul_apply,
    EuclideanSpace.single_apply,iff,smul_eq_mul]
  by_cases e : m = Equiv.swap a b i
  · have r : m = a ↔ i = b := by
      rw [e,← (Equiv.swap a b).injective.eq_iff (a := Equiv.swap a b i)]
      simp
    split_ifs <;> simp <;> grind
  split_ifs <;> simp <;> grind

lemma move (h : StressPair K) (ab : a ≠ b) (i j k l m : I4)
    (s : sign b i * sign b j * sign b k * sign b l = 1)
    {t : ℝ} (ht : 0 < t) :
    A (K i j k l) m t =
      A (K (Equiv.swap a b i) (Equiv.swap a b j) (Equiv.swap a b k)
        (Equiv.swap a b l)) (Equiv.swap a b m) t := by
  unfold A slice
  rw [turn h ab i j k l (axis_ne m ht),s,one_mul,rot_axis ab]
  split
  · exact (evenK h _ _ _ _ (axis_ne _ ht)).symm
  · rfl

lemma swapD (h : StressPair K) (u : Kills q L) (ab : a ≠ b) (i j m : I4) :
    L (A (K i i j j) m) =
      L (A (K (Equiv.swap a b i) (Equiv.swap a b i) (Equiv.swap a b j)
        (Equiv.swap a b j)) (Equiv.swap a b m)) :=
  u.eq fun _ ht => move h ab _ _ _ _ _ (by unfold sign; split_ifs <;> norm_num) ht

lemma swapS (h : StressPair K) (u : Kills q L) (ab : a ≠ b) (i j m : I4) :
    L (A (K i j i j) m) =
      L (A (K (Equiv.swap a b i) (Equiv.swap a b j) (Equiv.swap a b i)
        (Equiv.swap a b j)) (Equiv.swap a b m)) :=
  u.eq fun _ ht => move h ab _ _ _ _ _ (by unfold sign; split_ifs <;> norm_num) ht

lemma field_eq (h : StressPair K) (i j k l : I4) {x : Space} (hx : x ≠ 0) :
    K i j k l x = K k l i j x := (h.exchange i j k l x hx).trans
      (evenK h k l i j hx).symm

lemma revD (h : StressPair K) (u : Kills q L) (i j m : I4) :
    L (A (K i i j j) m) = L (A (K j j i i) m) :=
  u.eq fun _ ht => field_eq h _ _ _ _ (axis_ne m ht)

lemma revS (h : StressPair K) (u : Kills q L) (i j m : I4) :
    L (A (K i j i j) m) = L (A (K j i j i) m) := by
  apply u.eq
  intro t ht
  unfold A slice
  rw [h.symm _ _ _ _ _ (axis_ne m ht), h.symm' _ _ _ _ _ (axis_ne m ht)]

lemma matchD (h : StressPair K) (u : Kills q L) (ab : a ≠ b) :
    L (A (K a a b b) a) = L (A (K a a b b) b) := by
  rw [swapD h u ab,Equiv.swap_apply_left,Equiv.swap_apply_right,revD h u b a]

lemma matchS (h : StressPair K) (u : Kills q L) (ab : a ≠ b) :
    L (A (K a b a b) a) = L (A (K a b a b) b) := by
  rw [swapS h u ab,Equiv.swap_apply_left,Equiv.swap_apply_right,revS h u b a]

lemma sameY (u : Kills q L) {f g : Field} (e : ∀ x : Space, x ≠ 0 → f x = g x) (i j : I4) :
    L (Y f i j) = L (Y g i j) := by
  have p (x : Space) : L (prof f x) = L (prof g x) := by
    by_cases hx : x = 0
    · simp [hx,prof]
    apply u.eq
    intro t ht
    simp only [prof,Pi.smul_apply,slice,e _ (scaled ht hx)]
  simp only [Y,← prof_axis,map_sub,p]

lemma flipY (f : Field) (i j : I4) : Y f i j = Y f j i := by
  unfold Y
  rw [add_comm (axis i),sub_right_comm]

lemma doubleY (h : StressPair K) (ap : Approx K q) (u : Kills q L) (i j k l m : I4) :
    L (Y (K i j k l) m m) = 2 * L (A (K i j k l) m) := by
  obtain ⟨z,e⟩ := value_form h ap u i j k l
  rw [← val_mixed,← val_axis,e,mixed,← two_smul ℝ,form_scale]
  push_cast
  ring
