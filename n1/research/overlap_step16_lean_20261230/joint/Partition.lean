import LatticeWeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Explicit C∞ tensor partition by integer translates.
The compact bump is the telescoping difference of Mathlib's smooth step.
No normalization of an infinite denominator is required. -/
open Filter Finset
open scoped BigOperators Topology SchwartzMap
noncomputable section
namespace Step16Joint

def hat (x : ℝ) : ℂ :=
  (Real.smoothTransition (x+1) - Real.smoothTransition x : ℝ)

theorem hat_zero_left {x : ℝ} (h : x ≤ -1) : hat x = 0 := by
  unfold hat
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0)]
  norm_num

theorem hat_zero_right {x : ℝ} (h : 1 ≤ x) : hat x = 0 := by
  unfold hat
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1),
    Real.smoothTransition.one_of_one_le h]
  norm_num

theorem hat_nonzero_abs_lt_one {x : ℝ} (h : hat x ≠ 0) : |x| < 1 := by
  apply abs_lt.mpr
  exact ⟨lt_of_not_ge (fun H => h (hat_zero_left H)),
    lt_of_not_ge (fun H => h (hat_zero_right H))⟩

def active (x : ℝ) : Finset ℤ := {⌊x⌋, ⌊x⌋+1}

theorem hat_zero_off_active (x : ℝ) (n : ℤ) (h : n ∉ active x) :
    hat (x - n) = 0 := by
  have hn : n ≠ ⌊x⌋ ∧ n ≠ ⌊x⌋+1 := by simpa [active] using h
  have hfl := Int.floor_le x
  have hfr := Int.lt_floor_add_one x
  by_cases hk : n < ⌊x⌋
  · apply hat_zero_right
    have hcast : (n:ℝ)+1 ≤ (⌊x⌋:ℝ) := by
      exact_mod_cast (show n+1 ≤ ⌊x⌋ by omega)
    linarith
  · apply hat_zero_left
    have hcast : (⌊x⌋:ℝ)+2 ≤ (n:ℝ) := by
      exact_mod_cast (show ⌊x⌋+2 ≤ n by omega)
    linarith

theorem hat_sum_active (x : ℝ) : ∑ n ∈ active x, hat (x-n) = 1 := by
  rw [active, Finset.sum_pair (by omega : ⌊x⌋ ≠ ⌊x⌋+1)]
  have hfl := Int.floor_le x
  have hfr := Int.lt_floor_add_one x
  unfold hat
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - (⌊x⌋:ℝ)+1),
    Real.smoothTransition.zero_of_nonpos (by linarith : x - ((⌊x⌋:ℝ)+1) ≤ 0)]
  have h : x - ((⌊x⌋:ℝ)+1) + 1 = x-(⌊x⌋:ℝ) := by ring
  rw [h]
  push_cast
  ring

theorem hat_hasSum (x : ℝ) : HasSum (fun n : ℤ => hat (x-n)) 1 := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := active x)
    (f := fun n : ℤ => hat (x-n)) (fun n h => hat_zero_off_active x n h)
  rwa [hat_sum_active] at hs

theorem hat_smooth (r : ℕ) : ContDiff ℝ r hat := by
  let F : ℝ → ℝ := fun x => Real.smoothTransition (x+1) - Real.smoothTransition x
  have ht : ContDiff ℝ r Real.smoothTransition := Real.smoothTransition.contDiff
  have hf : ContDiff ℝ r F := (ht.comp (contDiff_id.add contDiff_const)).sub ht
  exact Complex.ofRealCLM.contDiff.comp hf

#print axioms hat_nonzero_abs_lt_one
#print axioms hat_zero_off_active
#print axioms hat_sum_active
#print axioms hat_hasSum
#print axioms hat_smooth


/-- Joint physical coordinate in the same flattening as translationCenter. -/
def jointCoord (k : ℕ) (q : Fin (4*k)) (x : JointSpace k) : ℝ :=
  (x (finProdFinEquiv.symm q).2).ofLp (finProdFinEquiv.symm q).1

def jointCoordCLM (k : ℕ) (q : Fin (4*k)) : JointSpace k →L[ℝ] ℝ :=
  (EuclideanSpace.proj (finProdFinEquiv.symm q).1).comp
    (ContinuousLinearMap.proj (finProdFinEquiv.symm q).2)

theorem jointCoord_eq_clm (k : ℕ) (q : Fin (4*k)) (x : JointSpace k) :
    jointCoord k q x = jointCoordCLM k q x := rfl

theorem jointCoord_smooth (k r : ℕ) (q : Fin (4*k)) :
    ContDiff ℝ r (jointCoord k q) :=
  (jointCoordCLM k q).contDiff

theorem jointCoord_sub_center (k : ℕ) (q : Fin (4*k)) (x : JointSpace k)
    (n : Fin (4*k) → ℤ) :
    jointCoord k q (x-translationCenter k n) = jointCoord k q x - n q := by
  unfold jointCoord translationCenter
  change (x (finProdFinEquiv.symm q).2).ofLp (finProdFinEquiv.symm q).1 -
    (n (finProdFinEquiv ((finProdFinEquiv.symm q).1,(finProdFinEquiv.symm q).2)) : ℝ) = _
  have h : ((finProdFinEquiv.symm q).1,(finProdFinEquiv.symm q).2) =
      finProdFinEquiv.symm q := rfl
  rw [h, Equiv.apply_symm_apply]

def jointBump (k : ℕ) (x : JointSpace k) : ℂ :=
  ∏ q : Fin (4*k), hat (jointCoord k q x)

def partitionBump (k : ℕ) (n : Fin (4*k) → ℤ) (x : JointSpace k) : ℂ :=
  jointBump k (x-translationCenter k n)

theorem partitionBump_eq_prod (k : ℕ) (n : Fin (4*k) → ℤ) (x : JointSpace k) :
    partitionBump k n x = ∏ q : Fin (4*k), hat (jointCoord k q x - n q) := by
  unfold partitionBump jointBump
  simp_rw [jointCoord_sub_center]

theorem jointBump_smooth (k r : ℕ) : ContDiff ℝ r (jointBump k) := by
  unfold jointBump
  apply contDiff_prod
  intro i _
  exact (hat_smooth r).comp (jointCoord_smooth k r i)

theorem partitionBump_smooth (k r : ℕ) (n : Fin (4*k) → ℤ) :
    ContDiff ℝ r (partitionBump k n) :=
  (jointBump_smooth k r).comp (contDiff_id.sub contDiff_const)

def jointActive (k : ℕ) (x : JointSpace k) : Finset (Fin (4*k) → ℤ) :=
  Fintype.piFinset fun q => active (jointCoord k q x)

theorem partitionBump_zero_off_active (k : ℕ) (x : JointSpace k) (n : Fin (4*k) → ℤ)
    (h : n ∉ jointActive k x) : partitionBump k n x = 0 := by
  classical
  have hq : ∃ q, n q ∉ active (jointCoord k q x) := by
    simpa [jointActive, Fintype.mem_piFinset] using h
  obtain ⟨q,hq⟩ := hq
  rw [partitionBump_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (hat_zero_off_active _ _ hq)

theorem partitionBump_sum_active (k : ℕ) (x : JointSpace k) :
    ∑ n ∈ jointActive k x, partitionBump k n x = 1 := by
  classical
  simp_rw [partitionBump_eq_prod]
  rw [jointActive, ← Finset.prod_univ_sum (fun q : Fin (4*k) => active (jointCoord k q x))
      (fun q (j : ℤ) => hat (jointCoord k q x - j))]
  simp only [hat_sum_active, Finset.prod_const_one]

/-- Pointwise finite partition of unity, including k=0. -/
theorem partitionBump_hasSum (k : ℕ) (x : JointSpace k) :
    HasSum (fun n : Fin (4*k) → ℤ => partitionBump k n x) 1 := by
  have hs := hasSum_sum_of_ne_finset_zero
    (L := SummationFilter.unconditional (Fin (4*k) → ℤ))
    (s := jointActive k x) (f := fun n => partitionBump k n x)
    (fun n h => partitionBump_zero_off_active k x n h)
  rwa [partitionBump_sum_active] at hs

#print axioms jointCoord_sub_center
#print axioms jointBump_smooth
#print axioms partitionBump_smooth
#print axioms partitionBump_zero_off_active
#print axioms partitionBump_sum_active
#print axioms partitionBump_hasSum


/-- Product bump has support contained in the radius-two ball of the
actual joint test domain (sup over positions of 4-dimensional L2 norm). -/
theorem jointBump_nonzero_norm_le_two (k : ℕ) (x : JointSpace k)
    (h : jointBump k x ≠ 0) : ‖x‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  have hcoord : ∀ μ : Fin 4, ‖(x j).ofLp μ‖ ≤ 1 := by
    intro μ
    let q : Fin (4*k) := finProdFinEquiv (μ,j)
    have hq : hat (jointCoord k q x) ≠ 0 := fun hz =>
      h (Finset.prod_eq_zero (Finset.mem_univ q) hz)
    have hm := (hat_nonzero_abs_lt_one hq).le
    simpa [jointCoord, q, Real.norm_eq_abs] using hm
  have hs : ‖x j‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _μ : Fin 4, (1:ℝ)^2 := Finset.sum_le_sum fun μ _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hcoord μ) 2
      _ = _ := by norm_num
  nlinarith [norm_nonneg (x j)]

theorem jointBump_tsupport_subset_ball (k : ℕ) :
    tsupport (jointBump k) ⊆ Metric.closedBall (0 : JointSpace k) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hn : jointBump k x ≠ 0 := hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using jointBump_nonzero_norm_le_two k x hn

theorem jointBump_hasCompactSupport (k : ℕ) : HasCompactSupport (jointBump k) :=
  (isCompact_closedBall (0 : JointSpace k) 2).of_isClosed_subset isClosed_closure
    (jointBump_tsupport_subset_ball k)

/-- A nonzero derivative of any order belongs to the same closed
radius-two support, independently of the translate. -/
theorem partitionBump_derivative_support (k i : ℕ) (n : Fin (4*k) → ℤ)
    (x : JointSpace k)
    (h : ‖iteratedFDeriv ℝ i (partitionBump k n) x‖ ≠ 0) :
    ‖x-translationCenter k n‖ ≤ 2 := by
  have hnorm : ‖iteratedFDeriv ℝ i (jointBump k) (x-translationCenter k n)‖ ≠ 0 := by
    unfold partitionBump at h
    rwa [iteratedFDeriv_comp_sub] at h
  have hx : x-translationCenter k n ∈ Function.support (iteratedFDeriv ℝ i (jointBump k)) := by
    apply Function.mem_support.mpr
    exact fun hz => hnorm (by rw [hz, norm_zero])
  have hz := jointBump_tsupport_subset_ball k (support_iteratedFDeriv_subset i hx)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz

/-- Uniform derivative bounds of every specified finite order follow from
compact support and continuity in the actual joint test space. -/
theorem jointBump_jet_bound (k i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ i (jointBump k) x‖ ≤ B := by
  have hdiff : Continuous (fun x => ‖iteratedFDeriv ℝ i (jointBump k) x‖) :=
    ((jointBump_smooth k i).continuous_iteratedFDeriv le_rfl).norm
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : JointSpace k) 2).bddAbove_image hdiff.continuousOn
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : JointSpace k) 2
  · exact (hb (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have hz : iteratedFDeriv ℝ i (jointBump k) x = 0 := by
      by_contra hne
      have ht : x ∈ Function.support (iteratedFDeriv ℝ i (jointBump k)) := hne
      exact hx (jointBump_tsupport_subset_ball k (support_iteratedFDeriv_subset i ht))
    simp [hz]

/-- One constant controls every derivative through r, at every translate
and every point. The constant is allowed to depend on the fixed list
length k and order r. -/
theorem partitionBump_uniform_jets (k r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i, i ≤ r → ∀ x,
       ‖iteratedFDeriv ℝ i (partitionBump k n) x‖ ≤ B := by
  classical
  choose B hB hjet using fun i => jointBump_jet_bound k i
  let M : ℝ := ∑ i ∈ Finset.range (r+1), B i
  refine ⟨M, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro n i hi x
  unfold partitionBump
  rw [iteratedFDeriv_comp_sub]
  exact (hjet i _).trans (Finset.single_le_sum (fun j _ => hB j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

#print axioms jointBump_nonzero_norm_le_two
#print axioms jointBump_tsupport_subset_ball
#print axioms jointBump_hasCompactSupport
#print axioms partitionBump_derivative_support
#print axioms jointBump_jet_bound
#print axioms partitionBump_uniform_jets


theorem partitionBump_tsupport_subset_ball (k : ℕ) (n : Fin (4*k) → ℤ) :
    tsupport (partitionBump k n) ⊆ Metric.closedBall (translationCenter k n) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change ‖x-translationCenter k n‖ ≤ 2
  exact jointBump_nonzero_norm_le_two k _ hx

theorem partitionBump_hasCompactSupport (k : ℕ) (n : Fin (4*k) → ℤ) :
    HasCompactSupport (partitionBump k n) :=
  (isCompact_closedBall (translationCenter k n) 2).of_isClosed_subset isClosed_closure
    (partitionBump_tsupport_subset_ball k n)

/-- Every compact test meets only finitely many partition cells. This
proof is uniform over x for a fixed compact support, not a separate
pointwise finite set of active cells. -/
theorem compactTest_finite_active (k : ℕ) (f : JointSpace k → ℂ)
    (hf : HasCompactSupport f) :
    ∃ s : Finset (Fin (4*k) → ℤ), ∀ n ∉ s, ∀ x, partitionBump k n x * f x = 0 := by
  obtain ⟨R,hR⟩ := hf.bddAbove_image continuous_norm.continuousOn
  obtain ⟨M,hM⟩ := exists_nat_ge (R+2)
  refine ⟨box (4*k) M, ?_⟩
  intro n hn x
  by_contra hz
  have hfz : f x ≠ 0 := fun h => hz (by rw [h,mul_zero])
  have hbz : partitionBump k n x ≠ 0 := fun h => hz (by rw [h,zero_mul])
  have hnorm : ‖x‖ ≤ R := hR (Set.mem_image_of_mem _ (subset_closure hfz))
  have hnrm := jointBump_nonzero_norm_le_two k _ hbz
  have hrad := radius_le_norm_add_margin k n x 2 hnrm
  have hr : (radius n : ℝ) ≤ M := by linarith
  exact hn (radius_mem_box (by exact_mod_cast hr))

/-- Finite partition recombination for compact Schwartz tests. -/
theorem compactTest_sum (k : ℕ) (f : JointSpace k → ℂ)
    (s : Finset (Fin (4*k) → ℤ))
    (hs : ∀ n ∉ s, ∀ x, partitionBump k n x * f x = 0) (x : JointSpace k) :
    ∑ n ∈ s, partitionBump k n x * f x = f x := by
  have h₁ := ((partitionBump_hasSum k x).mul_right (f x)).tsum_eq
  have h₂ : ∑' n, partitionBump k n x * f x = ∑ n ∈ s, partitionBump k n x * f x :=
    tsum_eq_sum (fun n hn => hs n hn x)
  simpa only [h₂, one_mul] using h₁

#print axioms partitionBump_tsupport_subset_ball
#print axioms partitionBump_hasCompactSupport
#print axioms compactTest_finite_active
#print axioms compactTest_sum


/-- Actual linear space of compactly supported joint Schwartz tests. -/
def compactTests (k : ℕ) : Submodule ℂ (𝓢(JointSpace k,ℂ)) where
  carrier := {f | HasCompactSupport (⇑f)}
  zero_mem' := by
    change HasCompactSupport (⇑(0 : 𝓢(JointSpace k,ℂ)))
    rw [FunLike.coe_zero]
    exact HasCompactSupport.zero
  add_mem' := by
    intro f g hf hg
    change HasCompactSupport (⇑f) at hf
    change HasCompactSupport (⇑g) at hg
    change HasCompactSupport (fun x => f x + g x)
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change HasCompactSupport (⇑f) at hf
    change HasCompactSupport (fun x => c • f x)
    exact HasCompactSupport.smul_left (f := fun _ => c) hf

/-- Localize a Schwartz test by the explicit compact bump, as a linear map
into the compact test submodule. The carrier retains the actual test,
rather than a purely algebraic surrogate. -/
def localize (k : ℕ) (n : Fin (4*k) → ℤ) :
    𝓢(JointSpace k,ℂ) →ₗ[ℂ] compactTests k where
  toFun f := by
    have hc : HasCompactSupport (fun x => partitionBump k n x * f x) :=
      (partitionBump_hasCompactSupport k n).mul_right
    have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => partitionBump k n x * f x) :=
      ((contDiff_infty.mpr (fun r => partitionBump_smooth k r n))).mul f.smooth'
    exact ⟨hc.toSchwartzMap hsm, hc⟩
  map_add' f g := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    change partitionBump k n x * (f x + g x) = _
    rw [mul_add]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    change partitionBump k n x * (a * f x) = a * (partitionBump k n x * f x)
    ring

theorem localize_apply (k : ℕ) (n : Fin (4*k) → ℤ) (f : 𝓢(JointSpace k,ℂ))
    (x : JointSpace k) :
    (localize k n f : 𝓢(JointSpace k,ℂ)) x = partitionBump k n x * f x := rfl

/-- Finite reconstruction inside the actual compact-test submodule. -/
theorem localize_finite_reconstruct (k : ℕ) (f : compactTests k) :
    ∃ s : Finset (Fin (4*k) → ℤ),
      (∀ n ∉ s, localize k n (f : 𝓢(JointSpace k,ℂ)) = 0) ∧
      ∑ n ∈ s, localize k n (f : 𝓢(JointSpace k,ℂ)) = f := by
  classical
  obtain ⟨s,hs⟩ := compactTest_finite_active k (⇑(f : 𝓢(JointSpace k,ℂ))) f.property
  refine ⟨s, ?_, ?_⟩
  · intro n hn
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    exact hs n hn x
  · apply Subtype.ext
    rw [Submodule.coe_sum]
    apply SchwartzMap.ext
    intro x
    rw [_root_.sum_apply]
    simp only [localize_apply]
    exact compactTest_sum k _ s hs x

/-- Each compact test is exactly the finite partition sum when evaluated
by the given compact-limit linear functional L; no contact prescription
has been chosen or changed by the partition. -/
theorem localize_limit_reconstruct (k : ℕ) (L : compactTests k →ₗ[ℂ] ℂ)
    (f : compactTests k) :
    ∑' n, L (localize k n (f : 𝓢(JointSpace k,ℂ))) = L f := by
  classical
  obtain ⟨s,hzero,hs⟩ := localize_finite_reconstruct k f
  rw [tsum_eq_sum (s := s) (fun n hn => by rw [hzero n hn,map_zero]) , ← map_sum, hs]

#print axioms localize
#print axioms localize_apply
#print axioms localize_finite_reconstruct
#print axioms localize_limit_reconstruct


/-- A genuinely global tempered distribution extending the given selected
compact-test limit. The only analytic premise is a uniform actual local
jet estimate on the fixed compact partition. No abstract partition
existence or global tail hypothesis is needed, nor is a finite-period
uniformity claim made. -/
def extendCompactLimit (k r : ℕ) (L : compactTests k →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ n (f : 𝓢(JointSpace k,ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => partitionBump k n y * f y) x‖ ≤ M) →
      ‖L (localize k n f)‖ ≤ C * M) :
    𝓢(JointSpace k,ℂ) →L[ℂ] ℂ := by
  let B := Classical.choose (partitionBump_uniform_jets k r)
  have hB : 0 ≤ B := (Classical.choose_spec (partitionBump_uniform_jets k r)).1
  have hjet := (Classical.choose_spec (partitionBump_uniform_jets k r)).2
  let A : (Fin (4*k) → ℤ) → (𝓢(JointSpace k,ℂ) →ₗ[ℂ] ℂ) :=
    fun n => L.comp (localize k n)
  let C' := C * (2^r * B * ((1+2)^(4*k+2) * 2^(4*k+2)))
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hweight : ∀ n f, ‖A n f‖ ≤ C' * seminormRect (4*k+2) r f * weight (4*k) n :=
    localLimit_bound_from_jets k r A (partitionBump k) 2 B C (by norm_num) hB
      (partitionBump_smooth k r) hjet
      (fun n i _ x hx => partitionBump_derivative_support k i n x hx)
      hlocal
  exact postLimit_schwartz k r A C' hC' hweight

theorem extendCompactLimit_apply (k r : ℕ) (L : compactTests k →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ n (f : 𝓢(JointSpace k,ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => partitionBump k n y * f y) x‖ ≤ M) →
      ‖L (localize k n f)‖ ≤ C * M)
    (f : 𝓢(JointSpace k,ℂ)) :
    extendCompactLimit k r L C hC hlocal f = ∑' n, L (localize k n f) := rfl

/-- The extension agrees on the entire original compact-test submodule.
In particular it preserves any chosen local contact prescription already
encoded in L. -/
theorem extendCompactLimit_agrees (k r : ℕ) (L : compactTests k →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ n (f : 𝓢(JointSpace k,ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => partitionBump k n y * f y) x‖ ≤ M) →
      ‖L (localize k n f)‖ ≤ C * M)
    (f : compactTests k) :
    extendCompactLimit k r L C hC hlocal (f : 𝓢(JointSpace k,ℂ)) = L f := by
  rw [extendCompactLimit_apply]
  exact localize_limit_reconstruct k L f

#print axioms extendCompactLimit
#print axioms extendCompactLimit_apply
#print axioms extendCompactLimit_agrees
end Step16Joint
