import CollisionWindows

/-! # Weighted Taylor estimate for the error of smooth excision

The distance hypothesis holds for coordinate differences with the
supremum norm on the product. For a test vanishing through order m+r-1
on the collision set we gain r powers after differentiating m times.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper.Occupied
open Filter
open scoped Topology ContDiff SchwartzMap
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def jetSize (k m : ℕ) : Seminorm ℂ 𝓢(E,ℂ) :=
  (Finset.Iic (k,m)).sup (schwartzSeminormFamily ℂ E ℂ)

theorem jetSize_continuous (k m : ℕ) : Continuous (jetSize (E:=E) k m) :=
  Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i

theorem jetSize_bound {k m : ℕ} (f : 𝓢(E,ℂ)) {j : ℕ} (hj : j ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jetSize k m f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
    (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ E ℂ) (x:=f) (i:=(0,j)) (Finset.mem_Iic.mpr
      (Prod.mk_le_mk.mpr ⟨Nat.zero_le k,hj⟩)))

namespace Excision

private theorem taylor_zero (f : 𝓢(E,ℂ)) {x y : E} {C : ℝ} (hC : 0 ≤ C)
    (r j : ℕ) (hz : ∀ i, j ≤ i → i < j+r → iteratedFDeriv ℝ i f y = 0)
    (ht : ∀ z ∈ segment ℝ y x, ‖iteratedFDeriv ℝ (j+r) f z‖ ≤ C) :
    ∀ z ∈ segment ℝ y x, ‖iteratedFDeriv ℝ j f z‖ ≤ C * ‖x-y‖^r := by
  induction r generalizing j with
  | zero => simpa using ht
  | succ r ih =>
    have H := ih (j+1) (fun i hi hi' => hz i (by omega) (by omega)) (by
      rw [show j+1+r = j+r.succ by omega]
      exact ht)
    intro z hz'
    have h := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
      (𝕜:=ℝ) (f:=iteratedFDeriv ℝ j f)
      (fun w _ => ((f.smooth (j+1)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)) w)
      (fun w hw => by rw [norm_fderiv_iteratedFDeriv]; exact H w hw)
      (left_mem_segment ℝ y x) hz'
    rw [hz j le_rfl (by omega),sub_zero] at h
    rw [pow_succ,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz') (by positivity))

variable (B : ι → E →L[ℝ] F)
    (hB : ∀ i x, ∃ y, B i y = 0 ∧ ‖x-y‖ ≤ ‖B i x‖)
include hB

private theorem scale_gain {m w : ℕ} {f : 𝓢(E,ℂ)}
    (hz : ∀ y ∉ separatedRegion B, ∀ j < m, iteratedFDeriv ℝ j f y = 0)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j ≤ m, ∀ k ≤ w, ∀ x,
      (1+‖x‖)^k * ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    {t : ℝ} (ht : 1 ≤ t) {x : E} (hx : t ≤ ‖x‖ ∨ ∃ i, t * ‖B i x‖ ≤ 2)
    {j k r : ℕ} (hj : j+r ≤ m) (hk : k+r ≤ w) :
    t^r * ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖ ≤ 2^r * 3^k * C := by
  have hp := zero_lt_one.trans_le ht
  rcases hx with hx | ⟨i,hi⟩
  · have h1 : t ≤ 1+‖x‖ := hx.trans (le_add_of_nonneg_left zero_le_one)
    have h2 : ‖x‖ ≤ 1+‖x‖ := le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ (1+‖x‖)^r * (1+‖x‖)^k * ‖iteratedFDeriv ℝ j f x‖ := by gcongr
      _ ≤ C := by rw [← pow_add,add_comm r k]; exact hc j (by omega) _ hk _
      _ ≤ _ := le_mul_of_one_le_left hC
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (by norm_num)))
  obtain ⟨y,hy,hd⟩ := hB i x
  have hd' := (mul_le_mul_of_nonneg_left hd hp.le).trans hi
  have h2 : ‖x-y‖ ≤ 2 :=
    (le_mul_of_one_le_left (norm_nonneg _) ht).trans hd'
  have h0 := hz y (fun h => h i hy)
  let D := 3^k * C / (1+‖x‖)^k
  have hdD : ‖x‖^k * D ≤ 3^k * C := by
    calc
      _ ≤ (1+‖x‖)^k * D := by unfold D; gcongr; exact le_add_of_nonneg_left zero_le_one
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have hd1 (z : E) (hz' : z ∈ segment ℝ y x) :
      ‖iteratedFDeriv ℝ (j+r) f z‖ ≤ D := by
    have he : ‖x-z‖ ≤ 2 := by
      rw [norm_sub_rev]
      exact (norm_sub_le_of_mem_segment (by rwa [segment_symm] : z ∈ segment ℝ x y)).trans
        (by rwa [norm_sub_rev])
    have hs : 1+‖x‖ ≤ 3*(1+‖z‖) := by
      linarith [norm_nonneg z,norm_le_norm_sub_add x z]
    rw [show D = _ from rfl,le_div_iff₀ (by positivity : 0 < (1+‖x‖)^k),mul_comm]
    calc
      _ ≤ (3*(1+‖z‖))^k * ‖iteratedFDeriv ℝ (j+r) f z‖ := by gcongr
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hc _ hj k (by omega) z) (by positivity)
  have h := taylor_zero f (C:=D) (by unfold D; positivity) r j
    (fun u _ hu => h0 u (by omega)) hd1 x (right_mem_segment ℝ y x)
  calc
    _ ≤ t^r * ‖x‖^k * (D * ‖x-y‖^r) := by gcongr
    _ = (t * ‖x-y‖)^r * (‖x‖^k * D) := by rw [mul_pow]; ring
    _ ≤ 2^r * (3^k * C) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

variable [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The smooth restriction to a compact separated window converges
in the indicated weighted seminorm, with an explicit power. -/
theorem restrict_error (m w r : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (f : 𝓢(E,ℂ)),
      (∀ y ∉ separatedRegion B, ∀ j < m+r, iteratedFDeriv ℝ j f y = 0) →
      ∀ (t : ℝ) (ht : 1 ≤ t),
        jetSize w m (f - restrictTest B t ht f) ≤
          H * jetSize (w+(m+r)) (m+r) f / t^r := by
  choose A hA ha using mask_error_bound B
  let c (j i : ℕ) := (j.choose i:ℝ) * A i * 2^(r+i) * 3^w * 2^(w+(m+r))
  have hc (j i : ℕ) : 0 ≤ c j i := by unfold c; have := hA i; positivity
  let h (j : ℕ) := ∑ i ∈ Finset.range (j+1), c j i
  have h0 (j : ℕ) : 0 ≤ h j := Finset.sum_nonneg fun i _ => hc j i
  let H := ∑ j ∈ Finset.range (m+1), h j
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => h0 j
  refine ⟨H,hH,fun f hz t ht => ?_⟩
  let T := jetSize (w+(m+r)) (m+r) f
  have hT : 0 ≤ T := apply_nonneg _ _
  have hp := zero_lt_one.trans_le ht
  have hb (j : ℕ) (hj : j ≤ m+r) (k : ℕ) (hk : k ≤ w+(m+r)) (x : E) :
      (1+‖x‖)^k * ‖iteratedFDeriv ℝ j f x‖ ≤ 2^(w+(m+r))*T :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(w+(m+r),m+r)) hk hj f x
  have he : ⇑(f - restrictTest B t ht f) = fun x => (1 - mask B t x) • f x := by
    ext x
    change f x - mask B t x • f x = _
    rw [sub_smul,one_smul]
  have hpos : 0 ≤ H*T/t^r := by positivity
  refine Seminorm.finset_sup_apply_le hpos ?_
  rintro ⟨k,j⟩ hkj
  obtain ⟨hk,hj⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkj)
  refine SchwartzMap.seminorm_le_bound ℂ k j _ hpos (fun x => ?_)
  rw [he,le_div_iff₀ (by positivity : 0 < t^r)]
  have hs : ContDiff ℝ ∞ (fun z => 1 - mask B t z) :=
    contDiff_const.sub (smooth_mask B t)
  have he' := norm_iteratedFDeriv_smul_le hs f.smooth' x (n:=j) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ ‖x‖^k)) (by positivity : 0 ≤ t^r)).trans ?_
  refine le_trans (b:=h j * T) ?_
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=h) (fun i _ => h0 i)
      (Finset.mem_range_succ_iff.mpr hj)) hT)
  unfold h
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hzero : iteratedFDeriv ℝ i (fun z => 1 - mask B t z) x = 0
  · rw [hzero,norm_zero,mul_zero,zero_mul,mul_zero,zero_mul]
    exact mul_nonneg (hc j i) hT
  have hij := Finset.mem_range_succ_iff.mp hi
  have hr := scale_gain B hB hz (show 0 ≤ (2:ℝ)^(w+(m+r))*T by positivity) hb ht
    (mask_error_support B (support_iteratedFDeriv_subset i hzero))
    (j:=j-i) (k:=k) (r:=r+i) (by omega) (by omega)
  calc
    _ ≤ ‖x‖^k * ((j.choose i:ℝ) * (A i * t^i) * ‖iteratedFDeriv ℝ (j-i) f x‖) * t^r := by
      have := hA i; gcongr
      · exact ha i t ht x
      · exact le_rfl
    _ = (j.choose i:ℝ) * A i *
        (t^(r+i)*‖x‖^k*‖iteratedFDeriv ℝ (j-i) f x‖) := by rw [pow_add]; ring
    _ ≤ (j.choose i:ℝ) * A i * (2^(r+i)*3^w*(2^(w+(m+r))*T)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hA _))
      exact hr.trans (by gcongr; norm_num)
    _ = _ := by unfold c; ring

end Excision
end
end Paper.Occupied
