import WindowJets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth excision of a finite union of linear collision planes -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Paper.Occupied
open Filter
open scoped Topology ContDiff SchwartzMap
noncomputable section

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The open configuration space with the given linear collisions removed. -/
def separatedRegion (B : ι → E →L[ℝ] F) := {x | ∀ i, B i x ≠ 0}

/-- The ball of radius 2t with all pair separations at least 1/t. -/
def collisionWindow (B : ι → E →L[ℝ] F) (t : ℝ) :=
  {x | ‖x‖ ≤ 2*t ∧ ∀ i, 1 ≤ t * ‖B i x‖}

variable (B : ι → E →L[ℝ] F)

theorem collisionWindow_compact [FiniteDimensional ℝ E] (t : ℝ) : IsCompact (collisionWindow B t) := by
  have he : collisionWindow B t = Metric.closedBall (0:E) (2*t) ∩
      ⋂ i, {x | 1 ≤ t * ‖B i x‖} := by
    ext x
    simp [collisionWindow,Metric.mem_closedBall]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

theorem collisionWindow_subset (t : ℝ) : collisionWindow B t ⊆ separatedRegion B := by
  intro x hx i hi
  have h := hx.2 i
  norm_num [hi] at h

theorem collisionWindow_mono : Monotone (collisionWindow B) := by
  intro s t h x hx
  exact ⟨hx.1.trans (by gcongr),fun i => (hx.2 i).trans (by gcongr)⟩

namespace Excision

private def unitBump (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiffBump (0:F) := ⟨1,2,zero_lt_one,one_lt_two⟩

private def scales (g : ℝ → E → ℝ) :=
  (∀ t, ContDiff ℝ ∞ (g t)) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ x, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ C * t^j

private theorem scales_one : scales (fun _ _ => (1:ℝ) : ℝ → E → ℝ) := by
  refine ⟨fun _ => contDiff_const,fun j => ⟨1,zero_le_one,fun t ht x => ?_⟩⟩
  cases j with
  | zero => simp
  | succ j =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    positivity

private theorem scales_sub {f g : ℝ → E → ℝ} (hf : scales f) (hg : scales g) :
    scales (fun t x => f t x - g t x) := by
  refine ⟨fun t => (hf.1 t).sub (hg.1 t),fun j => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.2 j
  obtain ⟨D,hD,h'⟩ := hg.2 j
  refine ⟨C+D,add_nonneg hC hD,fun t ht x => ?_⟩
  change ‖iteratedFDeriv ℝ j (f t - g t) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.1 t).of_le (show (j:ℕ∞ω) ≤ ∞ from by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    ((hg.1 t).of_le (show (j:ℕ∞ω) ≤ ∞ from by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h t ht x) (h' t ht x))

private theorem scales_mul {f g : ℝ → E → ℝ} (hf : scales f) (hg : scales g) :
    scales (fun t x => f t x * g t x) := by
  refine ⟨fun t => (hf.1 t).mul (hg.1 t),fun j => ?_⟩
  choose C hC h using hf.2
  choose D hD h' using hg.2
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*C i*D (j-i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hC i)) (hD _),
    fun t ht x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf.1 t) (hg.1 t) x (n:=j) (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have he : t^i*t^(j-i) = t^j := by
    rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h i t ht x) (by positivity))
    (h' (j-i) t ht x) (norm_nonneg _) (by have := hC i; positivity)).trans_eq
    (by rw [← he]; ring)

private theorem scales_bump [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (r : ℝ → ℝ)
    (hr : ∀ t, 1 ≤ t → ‖r t‖ ≤ t) :
    scales (fun t x => unitBump F ((r t • A) x)) := by
  have h : ContDiff ℝ ∞ (unitBump F) := (unitBump F).contDiff
  refine ⟨fun t => h.comp (r t • A).contDiff,fun j => ?_⟩
  let f := (unitBump F).hasCompactSupport.toSchwartzMap h
  obtain ⟨C,hC,hj⟩ := f.decay 0 j
  refine ⟨C*‖A‖^j,by positivity,fun t ht x => ?_⟩
  change ‖iteratedFDeriv ℝ j (⇑(unitBump F) ∘ ⇑(r t • A)) x‖ ≤ _
  rw [(r t • A).iteratedFDeriv_comp_right h _ (i:=j) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hb : ‖iteratedFDeriv ℝ j (unitBump F) ((r t • A) x)‖ ≤ C := by
    simpa only [pow_zero,one_mul] using! hj ((r t • A) x)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_smul]
  calc
    _ ≤ C * (t * ‖A‖)^j := by gcongr; apply hr _ ht
    _ = _ := by rw [mul_pow]; ring

variable [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def mask (t : ℝ) (x : E) : ℝ :=
  unitBump E ((t⁻¹ • ContinuousLinearMap.id ℝ E) x) *
    ∏ i, (1 - unitBump F ((t • B i) x))

private theorem scales_mask : scales (mask B) := by
  refine scales_mul (scales_bump _ (fun t => t⁻¹) (fun t ht => ?_)) ?_
  · rw [Real.norm_eq_abs,abs_inv,abs_of_pos (zero_lt_one.trans_le ht)]
    exact (inv_le_one_of_one_le₀ ht).trans ht
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (scales_one (E:=E))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine scales_mul (scales_sub scales_one (scales_bump _ id ?_)) ih
    exact fun t ht => by simp [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le ht)]

theorem smooth_mask (t : ℝ) : ContDiff ℝ ∞ (mask B t) := (scales_mask B).1 t

theorem mask_error_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x,
    ‖iteratedFDeriv ℝ j (fun z => 1 - mask B t z) x‖ ≤ C * t^j :=
  (scales_sub scales_one (scales_mask B)).2 j

theorem mask_support {t : ℝ} (ht : 1 ≤ t) :
    tsupport (mask B t) ⊆ collisionWindow B t := by
  have hpos := zero_lt_one.trans_le ht
  refine closure_minimal ?_ (collisionWindow_compact B t).isClosed
  intro x hx
  change mask B t x ≠ 0 at hx
  constructor
  · by_contra! hn
    apply hx
    unfold mask
    rw [(unitBump E).zero_of_le_dist _,zero_mul]
    simp only [dist_zero_right,smul_apply,ContinuousLinearMap.id_apply,
      norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hpos,unitBump]
    rw [← div_eq_inv_mul,le_div_iff₀ hpos]
    exact hn.le
  · intro i
    by_contra! hn
    apply hx
    unfold mask
    rw [Finset.prod_eq_zero (Finset.mem_univ i),mul_zero]
    apply sub_eq_zero.mpr
    symm
    apply (unitBump F).one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right,smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_pos hpos,unitBump] using hn.le

private def core (t : ℝ) := {x | ‖x‖ < t ∧ ∀ i, 2 < t * ‖B i x‖}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem core_open (t : ℝ) : IsOpen (core B t) := by
  simp only [core,Set.setOf_and,Set.setOf_forall]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop))

private theorem mask_one {t : ℝ} {x : E} (hx : x ∈ core B t) : mask B t x = 1 := by
  have ht := (norm_nonneg x).trans_lt hx.1
  unfold mask
  rw [(unitBump E).one_of_mem_closedBall _,one_mul]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [(unitBump F).zero_of_le_dist _,sub_zero]
    simpa only [dist_zero_right,smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,unitBump] using (hx.2 i).le
  · simp only [Metric.mem_closedBall,dist_zero_right,smul_apply,
      ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,unitBump]
    rw [← div_eq_inv_mul,div_le_one ht]
    exact hx.1.le

theorem mask_error_support {t : ℝ} {x : E}
    (hx : x ∈ tsupport (fun z => 1 - mask B t z)) :
    t ≤ ‖x‖ ∨ ∃ i, t * ‖B i x‖ ≤ 2 := by
  have h : x ∉ core B t := by
    intro h'
    obtain ⟨y,hy,hs⟩ := mem_closure_iff.mp hx _ (core_open B t) h'
    exact hs (sub_eq_zero.mpr (mask_one B hy).symm)
  by_cases hl : ‖x‖ < t
  · right
    simpa [core,hl] using h
  · exact Or.inl (le_of_not_gt hl)

def restrictTest (t : ℝ) (ht : 1 ≤ t) (f : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  have hc : HasCompactSupport (fun x => mask B t x • f x) :=
    (collisionWindow_compact B t).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (Function.support_smul_subset_left _ _) |>.trans (mask_support B ht))
  hc.toSchwartzMap ((smooth_mask B t).smul f.smooth')

theorem restrict_support (t : ℝ) (ht : 1 ≤ t) (f : 𝓢(E,ℂ)) :
    tsupport (restrictTest B t ht f) ⊆ collisionWindow B t :=
  (closure_mono (Function.support_smul_subset_left _ _)).trans (mask_support B ht)

theorem restrict_eq {f : 𝓢(E,ℂ)} (hc : HasCompactSupport f)
    (hf : tsupport f ⊆ separatedRegion B) :
    ∃ n : ℕ, restrictTest B (2^n) (one_le_pow₀ one_le_two) f = f := by
  let A (n : ℕ) := core B (2^n)
  have hm : Monotone A := by
    intro n m h x hx
    have ht : (2:ℝ)^n ≤ 2^m := by gcongr; norm_num
    exact ⟨hx.1.trans_le ht,fun i => (hx.2 i).trans_le (by gcongr)⟩
  have hs : tsupport f ⊆ ⋃ n, A n := by
    intro x hx
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 from one_lt_two)
    have he : ∀ᶠ n : ℕ in atTop, ∀ i, 2 < (2:ℝ)^n * ‖B i x‖ :=
      eventually_all.mpr (fun i => (hpow.atTop_mul_const (norm_pos_iff.mpr (hf hx i))).eventually
        (eventually_gt_atTop 2))
    obtain ⟨n,h1,h2⟩ := ((hpow.eventually (eventually_gt_atTop ‖x‖)).and he).exists
    exact Set.mem_iUnion.mpr ⟨n,h1,h2⟩
  obtain ⟨n,hn⟩ := hc.elim_directed_cover A (fun _ => core_open _ _) hs hm.directed_le
  refine ⟨n,SchwartzMap.ext fun x => ?_⟩
  change mask B (2^n) x • f x = f x
  by_cases h : f x = 0
  · rw [h,smul_zero]
  · rw [mask_one B (hn (subset_tsupport _ h)),one_smul]

end Excision
end
end Paper.Occupied
