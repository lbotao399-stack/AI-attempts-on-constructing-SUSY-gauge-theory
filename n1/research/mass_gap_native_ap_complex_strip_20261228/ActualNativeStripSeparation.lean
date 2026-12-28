import Mathlib
namespace XuGap.ActualNativeStripSeparation
noncomputable section
open Set Complex Metric

def strip (a:ℝ) : Set ℂ := {z : ℂ | |z.im|<a}
def closedStrip (a:ℝ) : Set ℂ := {z : ℂ | |z.im|≤a}

theorem closedStrip_convex (a:ℝ) : Convex ℝ (closedStrip a) := by
  intro x hx y hy r s hr hs hrs
  change |(r • x+s • y).im|≤a
  change |x.im|≤a at hx
  change |y.im|≤a at hy
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
  calc
    _≤ |r*x.im|+|s*y.im| := abs_add_le _ _
    _≤ r*a+s*a := by
      rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
    _=a:=by rw [←add_mul,hrs,one_mul]

/-- Actual one-variable Cauchy derivative bound on the smaller strip,
not a postulated real-im endpoint fit. -/
theorem strip_derivative_bound (f:ℂ→ℂ) (a C:ℝ) (ha:0<a)
    (hf:∀ z∈strip a,DifferentiableAt ℂ f z)
    (hC:∀ z∈strip a,‖f z‖≤C) (z:ℂ) (hz:z∈closedStrip (a/2)) :
    ‖deriv f z‖ ≤ C/(a/4) := by
  have hsub : closedBall z (a/4) ⊆ strip a:=by
    intro w hw
    change |w.im|<a
    change |z.im|≤a/2 at hz
    rw [mem_closedBall,dist_eq_norm] at hw
    have hi : |w.im-z.im|≤‖w-z‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w-z)
    calc
      |w.im| = |(w.im-z.im)+z.im|:=by ring_nf
      _≤|w.im-z.im|+|z.im|:=abs_add_le _ _
      _<a:=by linarith
  have hcl : closure (ball z (a/4)) ⊆ strip a :=
    (closure_ball_subset_closedBall).trans hsub
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (DifferentiableOn.diffContOnCl (fun w hw=>(hf w (hcl hw)).differentiableWithinAt))
  intro w hw
  exact hC w (hsub (sphere_subset_closedBall hw))

theorem strip_vertical_variation (f:ℂ→ℂ) (a C:ℝ) (ha:0<a)
    (hf:∀ z∈strip a,DifferentiableAt ℂ f z)
    (hC:∀ z∈strip a,‖f z‖≤C) (z:ℂ) (hz:z∈closedStrip (a/2)) :
    ‖f z-f (z.re:ℂ)‖≤(C/(a/4))*|z.im| := by
  have hx : (z.re:ℂ)∈closedStrip (a/2) := by simp [closedStrip]; positivity
  have hh (w:ℂ) (hw:w∈closedStrip (a/2)) : DifferentiableAt ℂ f w :=
    hf w (show w∈strip a from by
      change |w.im|<a
      change |w.im|≤a/2 at hw
      linarith)
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le hh
    (fun w hw=>strip_derivative_bound f a C ha hf hC w hw)
    (closedStrip_convex (a/2)) hx hz
  have hn : ‖z-(z.re:ℂ)‖=|z.im|:=by
    have he : z-(z.re:ℂ)=(z.im:ℂ)*I:=by
      apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rwa [hn] at h

/-- Uniform nonvanishing of a holomorphic scalar denominator on the
smaller vertical strip, from its true real value and proved Cauchy cost. -/
theorem strip_denominator_lower (f:ℂ→ℂ) (a C m:ℝ) (ha : 0 < a) (hf:∀ z∈strip a,DifferentiableAt ℂ f z)
    (hC:∀ z∈strip a,‖f z‖≤C) (z:ℂ) (hz:z∈closedStrip (a/2))
    (hreal : m ≤ ‖f (z.re : ℂ)‖)
    (hsmall:(C/(a/4))*|z.im| ≤ m/2) : m/2≤‖f z‖ := by
  have h1:=strip_vertical_variation f a C ha hf hC z hz
  have h2:=norm_sub_rev (f z) (f (z.re:ℂ))
  have h3:=norm_add_le (f (z.re:ℂ)-f z) (f z)
  rw [sub_add_cancel] at h3
  linarith


/-- A coordinate-by-coordinate filled complex point; first k coordinates
are the actual complex arguments while the rest are their real parts. -/
def mixPoint {n:ℕ} (z:Fin n→ℂ) (k:ℕ) : Fin n→ℂ :=
  fun i=>if i.val<k then z i else ((z i).re:ℂ)

theorem mixPoint_zero {n:ℕ} (z:Fin n→ℂ) :
    mixPoint z 0=(fun i=>((z i).re:ℂ)):=by
  funext i
  simp [mixPoint]

theorem mixPoint_full {n:ℕ} (z:Fin n→ℂ) :
    mixPoint z n=z:=by
  funext i
  simp [mixPoint,i.isLt]

theorem mixPoint_update {n:ℕ} (z:Fin n→ℂ) (k:Fin n) :
    Function.update (mixPoint z k.val) k (z k)=mixPoint z (k.val+1) ∧
      Function.update (mixPoint z k.val) k ((z k).re:ℂ)=mixPoint z k.val := by
  constructor
  · funext i
    by_cases h:i=k
    · subst i; simp [mixPoint]
    · rw [Function.update_of_ne h]
      unfold mixPoint
      have h' : i.val ≠ k.val := fun hh=>h (Fin.ext hh)
      have he : i.val<k.val ↔ i.val<k.val+1 := by omega
      simp only [he]
  · funext i
    by_cases h:i=k
    · subst i; simp [mixPoint]
    · rw [Function.update_of_ne h]

theorem mixPoint_im_bound {n:ℕ} (z:Fin n→ℂ) (b:ℝ) (hb:0≤b)
    (hz:∀ i,|(z i).im|≤b) (k:ℕ) (i:Fin n) :
    |(mixPoint z k i).im|≤b := by
  unfold mixPoint
  split
  · exact hz i
  · simpa using hb

/-- Uniform H estimate on a product strip, using Cauchy along each
actual complex coordinate before the finite telescoping sum. -/
theorem polystrip_variation {n:ℕ} (H:(Fin n→ℂ)→ℂ) (a C b:ℝ)
    (ha:0<a) (hC0:0≤C) (hb:0≤b) (hba:b≤a/2)
    (hHol:∀ (q:Fin n→ℂ) (i:Fin n),
      (∀ j, |(q j).im|<a) →
      ∀ w∈strip a,DifferentiableAt ℂ (fun v=>H (Function.update q i v)) w)
    (hH:∀ q:Fin n→ℂ,(∀ j,|(q j).im|<a)→‖H q‖≤C)
    (z:Fin n→ℂ) (hz:∀ i,|(z i).im|≤b) :
    ‖H z-H (fun i=>((z i).re:ℂ))‖≤ (n:ℝ)*(C/(a/4))*b := by
  have hstep (k:Fin n) :
      ‖H (mixPoint z (k.val+1))-H (mixPoint z k.val)‖≤(C/(a/4))*b := by
    let q:=mixPoint z k.val
    have hq: ∀ j, |(q j).im|<a := by
      intro j
      have h:=mixPoint_im_bound z b hb hz k.val j
      linarith
    have hf:∀ w∈strip a,DifferentiableAt ℂ (fun v=>H (Function.update q k v)) w:=hHol q k hq
    have hF:∀ w∈strip a,‖H (Function.update q k w)‖≤C := by
      intro w hw
      apply hH
      intro i
      by_cases hi:i=k
      · subst i; simpa using hw
      · rw [Function.update_of_ne hi]; exact hq i
    have hzk:z k∈closedStrip (a/2):=(hz k).trans hba
    have hv:=strip_vertical_variation (fun v=>H (Function.update q k v)) a C ha hf hF (z k) hzk
    obtain ⟨he1,he2⟩:=mixPoint_update z k
    change ‖H (Function.update (mixPoint z k.val) k (z k))-
      H (Function.update (mixPoint z k.val) k ((z k).re:ℂ))‖≤ _ at hv
    rw [he1,he2] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hz k) (by positivity))
  have hsum (k:ℕ) (hk:k≤n) :
      ‖H (mixPoint z k)-H (mixPoint z 0)‖≤(k:ℝ)*(C/(a/4))*b := by
    induction k with
    | zero=>simp
    | succ k ih =>
      have h1:=hstep ⟨k,by omega⟩
      have h2:=ih (by omega)
      change ‖H (mixPoint z (k+1))-H (mixPoint z k)‖≤_ at h1
      calc
        _ = ‖(H (mixPoint z (k+1))-H (mixPoint z k))+
          (H (mixPoint z k)-H (mixPoint z 0))‖ := by congr 1; ring
        _ ≤ ‖H (mixPoint z (k+1))-H (mixPoint z k)‖+
          ‖H (mixPoint z k)-H (mixPoint z 0)‖ := norm_add_le _ _
        _ ≤ _ := by rw [Nat.cast_succ]; nlinarith
  simpa only [mixPoint_full,mixPoint_zero] using hsum n le_rfl

theorem polystrip_denominator_lower {n:ℕ} (H:(Fin n→ℂ)→ℂ) (a C b m:ℝ)
    (ha:0<a) (hC0:0≤C) (hb:0≤b) (hba:b≤a/2)
    (hHol:∀ (q:Fin n→ℂ) (i:Fin n),
      (∀ j, |(q j).im|<a) →
      ∀ w∈strip a,DifferentiableAt ℂ (fun v=>H (Function.update q i v)) w)
    (hH:∀ q:Fin n→ℂ,(∀ j,|(q j).im|<a)→‖H q‖≤C)
    (z:Fin n→ℂ) (hz:∀ i,|(z i).im|≤b)
    (hm : m ≤ ‖H (fun i=>((z i).re:ℂ))‖)
    (hsmall : (n:ℝ)*(C/(a/4))*b ≤ m/2) :
    m/2≤‖H z‖ :=by
  have h1:=polystrip_variation H a C b ha hC0 hb hba hHol hH z hz
  have h2:=norm_sub_rev (H z) (H (fun i=>((z i).re:ℂ)))
  have h3:=norm_add_le (H (fun i=>((z i).re:ℂ))-H z) (H z)
  rw [sub_add_cancel] at h3
  linarith

#print axioms XuGap.ActualNativeStripSeparation.mixPoint_zero
#print axioms XuGap.ActualNativeStripSeparation.mixPoint_full
#print axioms XuGap.ActualNativeStripSeparation.mixPoint_update
#print axioms XuGap.ActualNativeStripSeparation.mixPoint_im_bound
#print axioms XuGap.ActualNativeStripSeparation.polystrip_variation
#print axioms XuGap.ActualNativeStripSeparation.polystrip_denominator_lower
#print axioms XuGap.ActualNativeStripSeparation.closedStrip_convex
#print axioms XuGap.ActualNativeStripSeparation.strip_derivative_bound
#print axioms XuGap.ActualNativeStripSeparation.strip_vertical_variation
#print axioms XuGap.ActualNativeStripSeparation.strip_denominator_lower
end
end XuGap.ActualNativeStripSeparation
