import PhysicalDensity

/-! Local compact distribution from actual multilinear profile values via
Step16's exact unit-cell cutoff Fourier expansion. No arbitrary joint
Schwartz extension is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators ContDiff
open MeasureTheory Filter Set Step16Joint Step17Prep.JointDensity.Port
namespace Step17Prep.JointRealization

/-- The same unit cell and cutoff margin as the established density proof. -/
def origin (d : ℕ) : Fin d→ℝ := fun _=> -1/2
abbrev margin : ℝ := 1/4
private theorem margin_pos : 0<margin := by norm_num

def middleCube (d : ℕ) : Set (Fin d→ℝ) := {x | ∀ i, |x i|≤(1:ℝ)/4}

theorem middle_closed (d : ℕ) : IsClosed (middleCube d) := by
  rw [show middleCube d = ⋂ i, (fun x : Fin d→ℝ => |x i|) ⁻¹' Iic ((1:ℝ)/4) by ext x; simp [middleCube]]
  exact isClosed_iInter (fun i => isClosed_Iic.preimage ((continuous_apply i).abs))

theorem middle_in_open {d : ℕ} : middleCube d ⊆ openCube d (origin d) := by
  intro x hx i hi
  have h := abs_le.mp (hx i)
  simp only [origin]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem middle_in_closed {d : ℕ} : middleCube d ⊆ closedCube d (origin d) := by
  intro x hx i hi
  have h := middle_in_open hx i hi
  exact ⟨h.1.le,h.2.le⟩

theorem middle_compact (d : ℕ) : IsCompact (middleCube d) :=
  (compact_closedCube (origin d)).of_isClosed_subset (middle_closed d) middle_in_closed

/-- Actual compact joint-test submodule supported in the inner half of the
unit cube, not a separately chosen algebraic test carrier. -/
def BoxTest (d : ℕ) : Submodule ℂ (FlatTest d) where
  carrier := {f | tsupport f ⊆ middleCube d}
  zero_mem' := by
    change tsupport (fun _ : Fin d→ℝ => (0:ℂ)) ⊆ middleCube d
    simp
  add_mem' hf hg := (tsupport_add _ _).trans (union_subset hf hg)
  smul_mem' c f hf := by
    apply (closure_minimal _ (middle_closed d))
    intro x hx
    by_contra hn
    have h0 : f x=0 := by
      by_contra hz
      exact hn (hf (subset_tsupport f hz))
    exact hx (by simp [h0])

theorem box_compact {d : ℕ} (f : BoxTest d) : HasCompactSupport (f : FlatTest d) :=
  HasCompactSupport.of_support_subset_isCompact (middle_compact d) ((subset_tsupport _).trans f.property)

/-- Unweighted finite-order maximal jet on flat test spaces. -/
def jetMax (d r : ℕ) : Seminorm ℂ (FlatTest d) :=
  (Finset.range (r+1)).sup (SchwartzMap.seminorm ℂ 0)

theorem jetMax_deriv {d r j : ℕ} (hj : j≤r) (f : FlatTest d) (x : Fin d→ℝ) :
    ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ jetMax d r f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Fixed-box bound on the actual ordered multilinear profile test inputs.
The factors may be anywhere in the full closed cube, including its boundary. -/
def BoxProductBound {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) : Prop := ∀ f : Fin k→FlatTest 4,
      (∀ j, tsupport (f j)⊆closedCube 4 (origin 4)) →
      ‖W f‖ ≤ C * ∏ j, jetMax 4 m (f j)

/-- Literal 4D one-position cutoff Fourier mode of the physical block. -/
def blockMode {k : ℕ} (n : Fin (4*k)→ℤ) (j : Fin k) : FlatTest 4 :=
  modeTest (origin 4) margin margin_pos (positionBlock n j)

theorem mode_jet_growth (m : ℕ) : ∃ B : ℝ,0≤B ∧ ∀ n : Fin 4→ℤ,
    jetMax 4 m (modeTest (origin 4) margin margin_pos n) ≤ B*((radius n:ℝ)+1)^m := by
  obtain ⟨B,hB,hbd⟩ := cutoffMode_deriv_bounds (origin 4) margin margin_pos m
  refine ⟨B,hB,?_⟩
  intro n
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro j hj
  apply SchwartzMap.seminorm_le_bound ℂ 0 j _ (by positivity)
  intro x
  change ‖x‖^0 * ‖iteratedFDeriv ℝ j (cutoffMode 4 (origin 4) margin n) x‖ ≤ _
  simp only [pow_zero,one_mul]
  exact hbd j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) n x

/-- A genuine product-jet physical source law gives polynomial growth of
all joint frequency coefficients evaluated on the actual block modes. -/
theorem mode_source_growth {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C) :
    ∃ A : ℝ,0≤A ∧ ∀ n : Fin (4*k)→ℤ, ‖W (blockMode n)‖ ≤ A*((radius n:ℝ)+1)^(k*m) := by
  obtain ⟨B,hB,hbd⟩ := mode_jet_growth m
  refine ⟨C*B^k,by positivity,?_⟩
  intro n
  calc
    _ ≤ C*∏ j,jetMax 4 m (blockMode n j) := hW _ (fun j=>mode_support _ _ _ _)
    _ ≤ C*∏ _j : Fin k,B*((radius n:ℝ)+1)^m := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.prod_le_prod (fun _ _ => apply_nonneg _ _)
      intro j hj
      apply (hbd (positionBlock n j)).trans
      apply mul_le_mul_of_nonneg_left _ hB
      apply pow_le_pow_left₀ (by positivity)
      have hh : (radius (positionBlock n j):ℝ) ≤ (radius n:ℝ) := by exact_mod_cast positionBlock_radius_le n j
      linarith
    _ = _ := by simp [mul_pow,←pow_mul,mul_assoc,Nat.mul_comm]

/-- Frequency coefficient of the local kernel applied to the actual joint
profile, with physical multilinear evaluations as the frequency coefficients. -/
def kernelTerm {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (f : BoxTest (4*k)) (n : Fin (4*k)→ℤ) : ℂ :=
  cubeCoeff (4*k) (origin (4*k)) n (f : FlatTest (4*k)) * W (blockMode n)

/-- The exact Step16 bound supplies joint derivative control of every local
coefficient. No kernel theorem from another Lean version is being assumed. -/
theorem box_coeff_bound {d : ℕ} (hd : 0<d) (r : ℕ) (f : BoxTest d) (n : Fin d→ℤ) :
    ‖cubeCoeff d (origin d) n (f : FlatTest d)‖ ≤ jetMax d r f / ((radius n:ℝ)+1)^r := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hJ : 0≤jetMax (e+1) r f := apply_nonneg _ _
  have h0 (x : Fin (e+1)→ℝ) : ‖(f : FlatTest (e+1)) x‖≤jetMax (e+1) r f := by
    simpa using jetMax_deriv (Nat.zero_le r) (f : FlatTest (e+1)) x
  have hr := fun x => jetMax_deriv (le_rfl : r≤r) (f : FlatTest (e+1)) x
  apply (cubeCoeff_bound_compact (origin (e+1)) n f (f.val.smooth r) (box_compact f) (f.property.trans middle_in_open) _ _ hJ h0 hr).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply max_le le_rfl
  exact div_le_self hJ (one_le_pow₀ (by linarith [Real.two_le_pi] : 1≤Real.pi))

/-- Summable weighted bound for actual local kernel series, uniform in the
joint profile's controlling finite-order jet. -/
theorem kernelTerm_bound {k : ℕ} (hk : 0<k) (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C) :
    ∃ A : ℝ,0≤A ∧ ∀ f : BoxTest (4*k), ∀ n,
      ‖kernelTerm W f n‖ ≤ A * jetMax (4*k) (k*m+4*k+2) f * weight (4*k) n := by
  obtain ⟨A,hA,hbd⟩ := mode_source_growth W m C hC hW
  refine ⟨A,hA,?_⟩
  intro f n
  unfold kernelTerm
  rw [norm_mul]
  have hJ : 0≤jetMax (4*k) (k*m+4*k+2) f := apply_nonneg _ _
  have hp : 0 < (radius n:ℝ)+1 := by positivity
  calc
    _ ≤ (jetMax (4*k) (k*m+4*k+2) f / ((radius n:ℝ)+1)^(k*m+4*k+2)) *
          (A*((radius n:ℝ)+1)^(k*m)) :=
      mul_le_mul (box_coeff_bound (by omega) _ f n) (hbd n) (norm_nonneg _) (by positivity)
    _ = _ := by unfold weight; rw [show k*m+4*k+2=k*m+(4*k+2) by omega,pow_add]; field_simp

/-- Absolute convergence of the local joint-source series for every compact
joint test in the actual fixed box. -/
theorem kernelTerm_summable {k : ℕ} (hk : 0<k) (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C) (f : BoxTest (4*k)) : Summable (kernelTerm W f) := by
  obtain ⟨A,hA,hbd⟩ := kernelTerm_bound hk W m C hC hW
  exact ((summable_weight (4*k)).mul_left (A*jetMax (4*k) (k*m+4*k+2) f)).of_norm_bounded (hbd f)

private theorem coeff_add {d : ℕ} (f g : BoxTest d) (n : Fin d→ℤ) :
    cubeCoeff d (origin d) n (↑(f+g) : FlatTest d) = cubeCoeff d (origin d) n (f : FlatTest d)+cubeCoeff d (origin d) n (g : FlatTest d) := by
  unfold cubeCoeff
  have h : (fun x=>cubePhase d n x*(↑(f+g) : FlatTest d) x) = fun x=>cubePhase d n x*(f : FlatTest d) x + cubePhase d n x*(g : FlatTest d) x := by
    funext x; simp [mul_add]
  rw [h,integral_add (cubeCoeff_integrable _ _ _ _ f.val.continuous (box_compact f)) (cubeCoeff_integrable _ _ _ _ g.val.continuous (box_compact g))]

private theorem coeff_smul {d : ℕ} (c : ℂ) (f : BoxTest d) (n : Fin d→ℤ) :
    cubeCoeff d (origin d) n (↑(c•f) : FlatTest d)=c*cubeCoeff d (origin d) n (f : FlatTest d) := by
  unfold cubeCoeff
  have h : (fun x=>cubePhase d n x*(↑(c•f) : FlatTest d) x) = fun x=>c*(cubePhase d n x*(f : FlatTest d) x) := by
    funext x; simp [smul_eq_mul,mul_left_comm]
  rw [h,integral_const_mul]

/-- Construct (rather than postulate) the canonical Fourier series local
compact joint distribution from the multilinear one-point profile law. -/
def boxKernel {k : ℕ} (hk : 0<k) (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C) : BoxTest (4*k) →ₗ[ℂ] ℂ where
  toFun f := ∑' n,kernelTerm W f n
  map_add' f g := by
    have he : kernelTerm W (f+g)=fun n=>kernelTerm W f n+kernelTerm W g n := by
      funext n
      unfold kernelTerm
      rw [coeff_add,add_mul]
    rw [he,(kernelTerm_summable hk W m C hC hW f).tsum_add (kernelTerm_summable hk W m C hC hW g)]
  map_smul' c f := by
    have he : kernelTerm W (c•f)=fun n=>c*kernelTerm W f n := by
      funext n
      unfold kernelTerm
      rw [coeff_smul,mul_assoc]
    rw [he,tsum_mul_left]
    rfl

theorem boxKernel_bound {k : ℕ} (hk : 0<k) (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C) :
    ∃ B : ℝ,0≤B ∧ ∀ f : BoxTest (4*k), ‖boxKernel hk W m C hC hW f‖ ≤ B * jetMax (4*k) (k*m+4*k+2) f := by
  obtain ⟨A,hA,hbd⟩ := kernelTerm_bound hk W m C hC hW
  refine ⟨A*(2*2^(4*k)),by positivity,?_⟩
  intro f
  have hJ : 0≤jetMax (4*k) (k*m+4*k+2) f := apply_nonneg _ _
  change ‖∑' n,kernelTerm W f n‖ ≤ _
  calc
    _ ≤ ∑' n,‖kernelTerm W f n‖ := norm_tsum_le_tsum_norm ((kernelTerm_summable hk W m C hC hW f).norm)
    _ ≤ ∑' n,A*jetMax (4*k) (k*m+4*k+2) f*weight (4*k) n :=
      ((kernelTerm_summable hk W m C hC hW f).norm).tsum_le_tsum (hbd f) ((summable_weight (4*k)).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      calc
        _ ≤ (A*jetMax (4*k) (k*m+4*k+2) f)*(2*2^(4*k)) := mul_le_mul_of_nonneg_left (tsum_weight_le (4*k)) (mul_nonneg hA hJ)
        _ = _ := by ring

#print axioms BoxTest
#print axioms mode_source_growth
#print axioms kernelTerm_bound
#print axioms boxKernel
#print axioms boxKernel_bound
end Step17Prep.JointRealization
