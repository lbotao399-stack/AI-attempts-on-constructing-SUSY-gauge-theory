import TargetReconstruction.Rotation.StepSym
import TargetReconstruction.Rotation.StepDrop

/-! # Consequences of conservation for the diagonal and shear components -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


variable {K : Tensor} {q : ℕ} {P Q : Test} {a b m : I4}

lemma vanishA (h : StressPair K) (i j k l m : I4) : Gone (A (K i j k l) m) := by
  by_cases hm : m = 3
  · subst m
    exact h.vanish i j k l
  let s := Equiv.swap m (3 : I4)
  have ht := (h.vanish (s i) (s j) (s k) (s l)).const_mul
    (sign 3 i * sign 3 j * sign 3 k * sign 3 l)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t pt
  unfold A slice
  rw [turn h hm i j k l (axis_ne m pt),rot_axis hm,if_neg hm,Equiv.swap_apply_left]

lemma balance (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q)
    (j k l b : I4) (d : Dual q P Q) :
    P (A (K b j k l) b) =
      ∑ m, (Q (A (K b j k l) m) - Q (A (K b j k l) b)) := by
  let f := A (K b j k l)
  let g := -(∑ m ∈ Finset.univ.erase b, Y (K m j k l) b m)
  let v := ∑ m, (f m - f b)
  have gone : ∀ i, Gone (f i) := vanishA h b j k l
  have hv : Gone v := Gone.sum fun i _ => (gone i).sub (gone b)
  have e (L R : Test) (u : Dual q L R) : L (f b) = R g := by
    have r := axis_law h ap u j k l b
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
      doubleY h ap (L := R) (fun _ => u.right),C_apply] at r
    simp only [g,map_neg,map_sum,f]
    linear_combination r
  have k' (L R : Test) (u : Dual q L R) : C L R g = C L R v := by
    simp only [g,v,map_neg,map_sum,map_sub]
    rw [← Finset.sum_erase_add _ (fun i => C L R (f i) - C L R (f b)) (Finset.mem_univ b),
      sub_self,add_zero,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [flipY,pair_law h ap u j k l (Finset.mem_erase.mp hi).1.symm,neg_sub]
  have r := remove hq (gone b) hv e k' P Q d
  simpa only [v,map_sum,map_sub] using r

abbrev D (K : Tensor) (a m : I4) := A (K a a a a) m
abbrev X (K : Tensor) (a b m : I4) := A (K a a b b) m
abbrev S (K : Tensor) (a b m : I4) := A (K a b a b) m

lemma diagC (h : StressPair K) (ap : Approx K q) (d : Dual q P Q) (a b : I4) :
    C P Q (D K a a) = C P Q (D K a b) := by
  by_cases ab : a = b
  · rw [ab]
  have r := pair_law h ap d a a a ab
  rw [sameY d.killC (fun x hx => h.symm b a a a x hx), flipY,
    pair_law h ap d b a a (Ne.symm ab),matchD h d.killC (Ne.symm ab)] at r
  exact sub_eq_zero.mp (by simpa only [sub_self] using r.symm)

lemma diagonal (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q) (a m : I4) :
    Small q (D K a m) := by
  have gone (i : I4) : Gone (D K a i) := vanishA h _ _ _ _ _
  have sub (i : I4) : Small q (D K a i - D K a a) := by
    apply square hq _ ((gone i).sub (gone a))
    intro P Q d
    rw [← C_apply,map_sub,diagC h ap d a i,sub_self]
  have f : Small q (D K a a) := by
    apply flat hq _ (gone a)
    intro P Q d
    rw [D,balance h ap hq _ _ _ _ d]
    apply Finset.sum_eq_zero
    intro i _
    rw [← map_sub]
    exact d.right (sub i)
  simpa using (sub m).add f

private lemma delta (h : StressPair K) (ap : Approx K q) (d : Dual q P Q) (a : I4)
    (bm : b ≠ m) :
    C P Q (Y (K a m a b) b m) = C P Q (S K a b b) - C P Q (S K a b m) := by
  rw [sameY d.killC (fun x hx => h.symm a m a b x hx),flipY,pair_law h ap d a a b bm]
  have e (r : I4) : C P Q (A (K b a a b) r) = C P Q (S K a b r) :=
    d.killC.eq fun _ ht => h.symm _ _ _ _ _ (axis_ne r ht)
  rw [e,e]

private lemma kappa (h : StressPair K) (ap : Approx K q) (d : Dual q P Q)
    (ab : a ≠ b) (am : a ≠ m) (bm : b ≠ m) :
    C P Q (Y (K m m a b) a b) = C P Q (X K a b a) - C P Q (X K a b m) := by
  rw [sameY d.killC (fun x hx => field_eq h m m a b hx),pair_law h ap d b m m ab.symm,
    swapD h d.killC am b m b,swapD h d.killC am b m a,
    Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ab.symm bm,
    revD h d.killC b a b,revD h d.killC b a m,← matchD h d.killC ab]
 
lemma shearC (h : StressPair K) (ap : Approx K q) (d : Dual q P Q) (ab : a ≠ b) (m : I4) :
    C P Q (X K a b m) - C P Q (X K a b a) +
      2 * (C P Q (S K a b m) - C P Q (S K a b a)) = 0 := by
  by_cases am : a = m
  · subst m;ring
  by_cases bm : b = m
  · subst m
    unfold X S
    rw [matchD h d.killC ab,matchS h d.killC ab]
    ring
  have r := triple h ap d m a b (Ne.symm am) (Ne.symm bm) ab
  rw [sameY d.killC (fun x hx => h.symm' b m a b x hx),
    delta h ap d a bm,delta h ap d b am,kappa h ap d ab am bm] at r
  unfold S at r
  rw [revS h d.killC b a a,revS h d.killC b a m,← matchS h d.killC ab] at r
  unfold S
  linear_combination -r

lemma shear (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q) (ab : a ≠ b)
    (hx : Small q (X K a b a)) : Small q (S K a b a) := by
  let u (m : I4) := X K a b m + (2 : ℂ) • S K a b m
  have gone (m : I4) : Gone (u m) :=
    (vanishA h a a b b m).add ((vanishA h a b a b m).mul _)
  have sub (m : I4) : Small q (u m - u a) := by
    apply square hq _ ((gone m).sub (gone a))
    intro P Q d
    rw [← C_apply]
    simp only [u,map_sub,map_add,map_smul,smul_eq_mul]
    linear_combination shearC h ap d ab m
  have f : Small q (u a) := by
    apply flat hq _ (gone a)
    intro P Q d
    simp only [u,S,X,map_add,map_smul,smul_eq_mul]
    rw [balance h ap hq a b b a d,balance h ap hq b a b a d,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro m _
    have e := d.right (sub m)
    simp only [u,S,X,map_sub,map_add,map_smul,smul_eq_mul] at e
    linear_combination e
  have e : Small q ((2 : ℂ) • S K a b a) := by simpa [u] using f.sub hx
  simpa [smul_smul] using e.mul (2 : ℂ)⁻¹

lemma spatial (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q) (ab : a ≠ b)
    (am : a ≠ m) (bm : b ≠ m) (hs : Small q (S K a b a))
    (hg : ∀ x y : ℝ, 0 < x → x ≤ y → ‖S K m b a y‖ ≤ (S K m b a x).re) :
    Small q (S K m b a) := by
  have r : Euler q (S K a b a) ((2 : ℂ) • S K m b a) := by
    apply duality
    intro P Q d
    have u : Kills q Q := fun _ => d.right
    have e (i : I4) (ia : i ≠ a) (ib : i ≠ b) : Q (S K a b i) = Q (S K m b a) := by
      have p : Q (S K a b i) = Q (S K i b a) := by
        unfold S
        rw [swapS h u ia,Equiv.swap_apply_left,Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne ib.symm ab.symm]
      rw [p]
      by_cases im : i = m
      · rw [im]
      unfold S
      rw [swapS h u im,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ib.symm bm, Equiv.swap_apply_of_ne_of_ne ia.symm am]
    rw [map_smul,smul_eq_mul]
    change P (A (K a b a b) a) = _
    rw [balance h ap hq b a b a d,← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ (show b ∈ Finset.univ.erase a by simp [ab.symm]),
      ← matchS h u ab, sub_self,add_zero,add_zero]
    change (∑ i ∈ (Finset.univ.erase a).erase b, (Q (S K a b i) - Q (S K a b a))) = _
    rw [d.right hs]
    have c : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (by simp [ab.symm]),Finset.card_erase_of_mem (by simp)]
      decide
    rw [Finset.sum_congr rfl (g := fun _ => Q (S K m b a)) (fun i hi => by
      simp only [Finset.mem_erase] at hi
      rw [sub_zero,e i hi.2.1 hi.1]), Finset.sum_const,c,two_smul,two_mul]
  have z := decreasing hs r (fun x y hx hy => by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_ofNat,mul_re,
      re_ofNat,im_ofNat,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (hg x y hx hy) (by norm_num))
  simpa [smul_smul] using z.mul (2 : ℂ)⁻¹
