import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Products of Schwartz functions, and compact supports

The product `x ↦ ∏ⱼ hⱼ(xⱼ)` of Schwartz functions of different variables is a Schwartz function and depends continuously on each factor.
The functions with compact support are dense in the Schwartz space.

The scaled cutoff and the bound for a function of one coordinate follow the idea of `CutoffConvergence.lean` and `SchwartzTensor.lean` in
`n1/research/overlap_step18_lean_20261230/words`; the proofs are written anew. -/

namespace TargetReconstruction.Boundary
open Filter
open scoped Topology ContDiff SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false

/-! ## Products -/

section Tensor
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The seminorm that bounds all derivatives up to order `n` with weights up to `r`. -/
def semi (r n : ℕ) : Seminorm ℂ 𝓢(E,ℂ) := (Finset.Iic (r,n)).sup (schwartzSeminormFamily ℂ E ℂ)

/-- A product in which one argument is replaced. -/
theorem prod_update {β M : Type*} [CommMonoid M] (φ : ι → β → M) (h : ι → β) (i : ι) (f : β) :
    ∏ j, φ j (Function.update h i f j) = φ i f * ∏ j ∈ Finset.univ.erase i, φ j (h j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem contDiff_tensor (h : ι → 𝓢(E,ℂ)) : ContDiff ℝ ∞ fun x : ι → E => ∏ j, h j (x j) :=
  contDiff_prod fun j _ => ((h j).smooth ⊤).comp (contDiff_apply ℝ E j)

/-- The derivatives of a function of one variable `xⱼ`. -/
theorem norm_iteratedFDeriv_coord (f : 𝓢(E,ℂ)) (j : ι) (m : ℕ) (x : ι → E) :
    ‖iteratedFDeriv ℝ m (fun x : ι → E => f (x j)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x j)‖ := by
  let P : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y j
  change ‖iteratedFDeriv ℝ m (f ∘ P) x‖ ≤ ‖iteratedFDeriv ℝ m f (P x)‖
  rw [P.iteratedFDeriv_comp_right (f.smooth ⊤) x (i := m) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)

/-- The maximum norm is at most the product of the numbers `1 + ‖xⱼ‖`. -/
theorem norm_le_prod (x : ι → E) : ‖x‖ ≤ ∏ j, (1 + ‖x j‖) := by
  have h1 : ∀ s : Finset ι, 1 ≤ ∏ j ∈ s, (1 + ‖x j‖) := fun s =>
    Finset.prod_induction _ (fun t : ℝ => 1 ≤ t) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun j _ => le_add_of_nonneg_right (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans (h1 _))).2 fun i => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) (h1 _))

/-- The Schwartz seminorms of the product are bounded by the product of seminorms. -/
theorem tensor_bound (r n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ι → 𝓢(E,ℂ)) (x : ι → E),
    ‖x‖^r * ‖iteratedFDeriv ℝ n (fun x : ι → E => ∏ j, h j (x j)) x‖ ≤ K * ∏ j, (2^r * semi r n (h j)) := by
  refine ⟨∑ p ∈ (Finset.univ : Finset ι).sym n, ((p : Multiset ι).countPerms : ℝ),
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, fun h x => ?_⟩
  have hd := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (u := Finset.univ) (f := fun (j : ι) (x : ι → E) => h j (x j)) (N := ∞)
    (fun j _ => ((h j).smooth ⊤).comp (contDiff_apply ℝ E j)) (x := x) (n := n) (by exact_mod_cast le_top)
  have hx : ‖x‖^r ≤ ∏ j, (1 + ‖x j‖)^r := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_prod x) r
  refine (mul_le_mul hx hd (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_) (Nat.cast_nonneg _)
  have hc : (p : Multiset ι).count j ≤ n := (Multiset.count_le_card _ _).trans_eq p.2
  calc (1 + ‖x j‖)^r * ‖iteratedFDeriv ℝ ((p : Multiset ι).count j) (fun x : ι → E => h j (x j)) x‖
      ≤ (1 + ‖x j‖)^r * ‖iteratedFDeriv ℝ ((p : Multiset ι).count j) (h j) (x j)‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_coord _ _ _ _) (by positivity)
    _ ≤ 2^r * semi r n (h j) :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r,n)) le_rfl hc (h j) (x j)

/-- The product of Schwartz functions of different variables. -/
def tensor (h : ι → 𝓢(E,ℂ)) : 𝓢(ι → E,ℂ) where
  toFun x := ∏ j, h j (x j)
  smooth' := contDiff_tensor h
  decay' r n := by
    obtain ⟨K,_,hK⟩ := tensor_bound (ι := ι) (E := E) r n
    exact ⟨_, hK h⟩

@[simp] theorem tensor_apply (h : ι → 𝓢(E,ℂ)) (x : ι → E) : tensor h x = ∏ j, h j (x j) := rfl

/-- The product as a continuous linear function of the factor `i`. -/
def tensorCLM (h : ι → 𝓢(E,ℂ)) (i : ι) : 𝓢(E,ℂ) →L[ℂ] 𝓢(ι → E,ℂ) :=
  SchwartzMap.mkCLM (σ := RingHom.id ℂ) (fun f x => ∏ j, (Function.update h i f j) (x j))
    (fun f g x => by
      have e := fun f => prod_update (fun j (g : 𝓢(E,ℂ)) => g (x j)) h i f
      rw [e, e, e, ← add_mul]; rfl)
    (fun a f x => by
      have e := fun f => prod_update (fun j (g : 𝓢(E,ℂ)) => g (x j)) h i f
      rw [e, e, RingHom.id_apply, smul_eq_mul, ← mul_assoc]; rfl)
    (fun f => contDiff_tensor _)
    (fun ⟨r,n⟩ => by
      obtain ⟨K,hK,hb⟩ := tensor_bound (ι := ι) (E := E) r n
      refine ⟨Finset.Iic (r,n), K * 2^r * ∏ j ∈ Finset.univ.erase i, (2^r * semi r n (h j)), ?_, fun f x => ?_⟩
      · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => mul_nonneg (by positivity) (apply_nonneg _ _))
      · refine (hb (Function.update h i f) x).trans (le_of_eq ?_)
        rw [prod_update (fun _ (g : 𝓢(E,ℂ)) => 2^r * semi r n g) h i f]
        change K * (2^r * semi r n f * _) = K * 2^r * _ * semi r n f
        ring)

theorem tensorCLM_apply (h : ι → 𝓢(E,ℂ)) (i : ι) (f : 𝓢(E,ℂ)) : tensorCLM h i f = tensor (Function.update h i f) := rfl

end Tensor

/-! ## Compact supports are dense -/

section Dense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function that is `1` on the unit ball and `0` outside the ball of radius `2`. -/
def bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0 : E) := ⟨1,2,one_pos,one_lt_two⟩

/-- The difference of the cutoff and `1`. -/
def defect (x : E) : ℂ := ((bump E x : ℝ) : ℂ) - 1

theorem contDiff_bump : ContDiff ℝ ∞ fun x : E => ((bump E x : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (bump E).contDiff

theorem contDiff_defect : ContDiff ℝ ∞ (defect : E → ℂ) := contDiff_bump.sub contDiff_const

theorem hasCompactSupport_bump : HasCompactSupport fun x : E => ((bump E x : ℝ) : ℂ) :=
  (bump E).hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero

theorem norm_defect_le (x : E) : ‖defect x‖ ≤ ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · have h1 : (bump E x : ℝ) = 1 := (bump E).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)
    simp [defect, h1]
  · refine le_trans ?_ h
    have e : defect x = ((bump E x - 1 : ℝ) : ℂ) := by simp [defect]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(bump E).nonneg (x := x), (bump E).le_one (x := x)]

/-- The derivatives of the scaled difference are of the order of the scale. -/
theorem defect_scaled (i : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ x : E,
    ‖iteratedFDeriv ℝ i (fun x : E => defect (c • x)) x‖ ≤ c * K * (1 + ‖x‖) := by
  cases i with
  | zero =>
    refine ⟨1, zero_le_one, fun c hc _ x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    calc ‖defect (c • x)‖ ≤ ‖c • x‖ := norm_defect_le _
      _ = c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ c * 1 * (1 + ‖x‖) := by rw [mul_one]; gcongr; linarith
  | succ i =>
    let χ : 𝓢(E,ℂ) := hasCompactSupport_bump.toSchwartzMap contDiff_bump
    refine ⟨SchwartzMap.seminorm ℂ 0 (i+1) χ, apply_nonneg _ _, fun c hc hc1 x => ?_⟩
    have hs : ContDiff ℝ (i+1 : ℕ) (defect : E → ℂ) := contDiff_defect.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_const_smul c hs, norm_smul, norm_pow, Real.norm_of_nonneg hc]
    have hd : iteratedFDeriv ℝ (i+1) (defect : E → ℂ) (c • x) = iteratedFDeriv ℝ (i+1) χ (c • x) := by
      change iteratedFDeriv ℝ (i+1) ((χ : E → ℂ) - fun _ => 1) (c • x) = _
      rw [iteratedFDeriv_sub_apply (χ.smooth (i+1)).contDiffAt contDiffAt_const, iteratedFDeriv_succ_const,
        Pi.zero_apply, sub_zero]
    rw [hd]
    have h1 := χ.norm_iteratedFDeriv_le_seminorm ℂ (i+1) (c • x)
    have h2 : c^(i+1) ≤ c := pow_le_of_le_one hc hc1 (Nat.succ_ne_zero i)
    calc c^(i+1) * ‖iteratedFDeriv ℝ (i+1) χ (c • x)‖
        ≤ c * SchwartzMap.seminorm ℂ 0 (i+1) χ := mul_le_mul h2 h1 (norm_nonneg _) hc
      _ ≤ c * SchwartzMap.seminorm ℂ 0 (i+1) χ * (1 + ‖x‖) :=
        le_mul_of_one_le_right (mul_nonneg hc (apply_nonneg _ _)) (le_add_of_nonneg_right (norm_nonneg _))

theorem hasCompactSupport_cut {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E,ℂ)) :
    HasCompactSupport fun x : E => ((bump E (c • x) : ℝ) : ℂ) * f x :=
  (hasCompactSupport_bump.comp_smul hc).mul_right

/-- `f` with the cutoff at the distance `1/c`. -/
def cut {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  (hasCompactSupport_cut hc f).toSchwartzMap ((contDiff_bump.comp (contDiff_const_smul c)).mul (f.smooth ⊤))

/-- The error of the cutoff is of the order of `c` in each seminorm. -/
theorem seminorm_cut_sub (f : 𝓢(E,ℂ)) (r n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (c : ℝ) (hc : c ≠ 0), 0 ≤ c → c ≤ 1 →
    SchwartzMap.seminorm ℂ r n (cut hc f - f) ≤ c * A := by
  choose K hK hb using defect_scaled (E := E)
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * K i * (2^(r+1) * semi (r+1) n f),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK i)) (mul_nonneg (by positivity) (apply_nonneg _ _)),
    fun c hc0 hc hc1 => ?_⟩
  refine SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg hc (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK i)) (mul_nonneg (by positivity) (apply_nonneg _ _)))) fun x => ?_
  have he : (⇑(cut hc0 f - f) : E → ℂ) = fun x => defect (c • x) * f x := by
    funext x
    change ((bump E (c • x) : ℝ) : ℂ) * f x - f x = _
    rw [defect, sub_mul, one_mul]
  rw [he]
  have hm := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (contDiff_defect.comp (contDiff_const_smul (F := E) c)) (f.smooth ⊤) x
    (n := n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖iteratedFDeriv ℝ i (defect ∘ fun x : E => c • x) x‖ ≤ c * K i * (1 + ‖x‖) := hb i c hc hc1 x
  have h2 : (1 + ‖x‖)^(r+1) * ‖iteratedFDeriv ℝ (n-i) f x‖ ≤ 2^(r+1) * semi (r+1) n f :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r+1,n)) le_rfl (Nat.sub_le n i) f x
  have h3 : ‖x‖^r ≤ (1 + ‖x‖)^r := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) r
  calc ‖x‖^r * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (defect ∘ fun x : E => c • x) x‖ * ‖iteratedFDeriv ℝ (n-i) f x‖)
      ≤ (1 + ‖x‖)^r * ((n.choose i : ℝ) * (c * K i * (1 + ‖x‖)) * ‖iteratedFDeriv ℝ (n-i) f x‖) := by gcongr
    _ = c * ((n.choose i : ℝ) * K i * ((1 + ‖x‖)^(r+1) * ‖iteratedFDeriv ℝ (n-i) f x‖)) := by ring
    _ ≤ c * ((n.choose i : ℝ) * K i * (2^(r+1) * semi (r+1) n f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (hK i))) hc

/-- The Schwartz functions with compact support are dense. -/
theorem dense_compact : Dense {f : 𝓢(E,ℂ) | HasCompactSupport f} := by
  intro f
  have hc : ∀ n : ℕ, (1 / ((n:ℝ)+1)) ≠ 0 := fun n => by positivity
  refine mem_closure_of_tendsto (f := fun n : ℕ => cut (hc n) f) (b := atTop) ?_
    (Eventually.of_forall fun n => hasCompactSupport_cut (hc n) f)
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
  rintro ⟨r,n⟩ ε hε
  obtain ⟨A,_,hA⟩ := seminorm_cut_sub f r n
  have ht : Tendsto (fun m : ℕ => 1 / ((m:ℝ)+1) * A) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const A
  filter_upwards [ht.eventually_lt_const hε] with m hm
  refine (hA _ (hc m) (by positivity) ?_).trans_lt hm
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg m)

end Dense
end
end TargetReconstruction.Boundary
