import LatticeDag.Ordered.Root
import LatticeDag.Split.Fields.Words
import LatticeDag.FreeLevel

/-! # From separated weak derivatives to point derivatives -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}

/-! Derivatives in one slot preserve disjoint compact supports. -/

def testD (μ : Fin 4) (j : Fin k) (f : Fin k → Test) := update f j (dt μ (f j))

theorem support_mono (μ : Fin 4) (j : Fin k) (f : Fin k → Test) (i : Fin k) :
    tsupport (testD μ j f i) ⊆ tsupport (f i) := by
  by_cases e : i = j
  · subst i
    simpa only [testD, update_self] using dt_supp μ (f j)
  · simp [testD, e]

theorem sep_testD (hf : Sp f) (μ : Fin 4) (j : Fin k) : Sp (testD μ j f) := by
  constructor
  · intro i
    by_cases e : i = j
    · subst i
      rw [testD, update_self]
      exact HasCompactSupport.of_support_subset_isCompact (hf.1 j).isCompact
        ((subset_tsupport _).trans (dt_supp μ (f j)))
    · simpa [testD, e] using hf.1 i
  · exact fun a b hab => (hf.2 a b hab).mono (support_mono _ _ _ a) (support_mono _ _ _ b)

theorem box_testD (μ : Fin 4) (j : Fin k) (f : Fin k → Test) :
    box (testD μ j f) ⊆ box f := fun _ h i hi => support_mono μ j f i (h i hi)

section
variable {g : (Fin k → E4) → ℂ}

/-! The directional derivative on the configuration space. -/

def vec (j : Fin k) (μ : Fin 4) : Fin k → E4 :=
  Pi.single j (EuclideanSpace.single μ (1 : ℝ))

theorem line_eq (j : Fin k) (x : Fin k → E4) (μ : Fin 4) (t : ℝ) :
    x + t • vec j μ = update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [vec]
  · simp [vec, h]

def partialAt (g : (Fin k → E4) → ℂ) (j : Fin k) (μ : Fin 4) (x : Fin k → E4) :=
  fderiv ℝ g x (vec j μ)

theorem along (hg : DifferentiableAt ℝ g x) (j : Fin k) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => g (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ))))
      (partialAt g j μ x) 0 := by
  simp only [← line_eq]
  have a : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • vec j μ) := by
    simpa using hg.hasFDerivAt
  have b : HasDerivAt (fun t : ℝ => x + t • vec j μ) (vec j μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vec j μ)).const_add x
  exact a.comp_hasDerivAt 0 b

theorem partial_cont (hg : ContDiffOn ℝ ∞ g {x | Injective x}) (j : Fin k) (μ : Fin 4) :
    ContinuousOn (partialAt g j μ) {x | Injective x} := by
  exact (hg.continuousOn_fderiv_of_isOpen (inj_open k) (by simp)).clm_apply continuousOn_const

/-! Product tests and compact integration, following the calculation in FieldNodes.S_dt. -/

theorem vary_product (f : Fin k → Test) (x : Fin k → E4) (j : Fin k) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => ∏ i, f i
        (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i))
      (∏ i, testD μ j f i (x i)) 0 := by
  unfold testD
  have p : ∀ t : ℝ, ∏ i, f i (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i) =
      f j (x j + t • EuclideanSpace.single μ (1 : ℝ)) * ∏ i ∈ Finset.univ.erase j, f i (x i) := fun t => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  have q : ∏ i, update f j (dt μ (f j)) i (x i) =
      dt μ (f j) (x j) * ∏ i ∈ Finset.univ.erase j, f i (x i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [p]
  rw [q, dt_apply]
  refine HasDerivAt.mul_const ?_ _
  have a : HasFDerivAt (f j) (fderiv ℝ (f j) (x j)) (x j + (0 : ℝ) • EuclideanSpace.single μ (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact (f j).differentiableAt.hasFDerivAt
  have b : HasDerivAt (fun t : ℝ => x j + t • EuclideanSpace.single μ (1 : ℝ)) (EuclideanSpace.single μ (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))).const_add (x j)
  exact a.comp_hasDerivAt 0 b

theorem integral_direction (u : (Fin k → E4) → ℂ) (v : Fin k → E4)
    (su : ContDiff ℝ ∞ u) (cu : HasCompactSupport u) :
    ∫ x, fderiv ℝ u x v = 0 := by
  haveI : (volume : Measure (Fin k → E4)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure E4))
  have c1 : Continuous fun x => fderiv ℝ u x v := (su.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ u x v) volume := c1.integrable_of_hasCompactSupport (cu.fderiv_apply (𝕜 := ℝ) v)
  have i2 : Integrable u volume := su.continuous.integrable_of_hasCompactSupport cu
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin k → E4)))
    (f := u) (g := fun _ => (1 : ℂ)) (v := v) (by simpa using i1) (by simp) (by simpa using i2)
    (su.differentiable (by simp)) (differentiable_const _)
  simpa using this.symm

/-! Multiplying by a separated test removes any diagonal irregularity. -/

def density (g : (Fin k → E4) → ℂ) (f : Fin k → Test) (x : Fin k → E4) :=
  g x * ∏ i, f i (x i)

theorem density_out (hf : Sp f) (hx : x ∉ box f) (g : (Fin k → E4) → ℂ) :
    density g f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(box_compact hf).isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp only [density, prod_out hy, mul_zero]

theorem density_smooth (hg : ContDiffOn ℝ ∞ g {x | Injective x}) (hf : Sp f) :
    ContDiff ℝ ∞ (density g f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ box f
  · exact ((hg.contDiffAt ((inj_open k).mem_nhds (box_inj hf hx))).mul
      (prod_smooth f).contDiffAt)
  exact contDiffAt_const.congr_of_eventuallyEq (density_out hf hx g)

theorem density_rule (hg : ContDiffOn ℝ ∞ g {x | Injective x}) (hf : Sp f)
    (j : Fin k) (μ : Fin 4) (x : Fin k → E4) :
    fderiv ℝ (density g f) x (vec j μ) =
      density (partialAt g j μ) f x + density g (testD μ j f) x := by
  by_cases hx : x ∈ box f
  · have d := along ((density_smooth hg hf).differentiable (by simp) x) j μ
    have a := along ((hg.contDiffAt ((inj_open k).mem_nhds
      (box_inj hf hx))).differentiableAt (by simp)) j μ
    have h := a.mul (vary_product f x j μ)
    simp only [zero_smul, add_zero, update_eq_self] at h
    exact d.unique h
  have h' : x ∉ box (testD μ j f) := fun h => hx (box_testD μ j f h)
  rw [(density_out hf hx g).fderiv_eq]
  simp [density, prod_out hx, prod_out h']

/-! Equivalence of weak and pointwise readings off every coincidence diagonal. -/

def smear (g : (Fin k → E4) → ℂ) (f : Fin k → Test) : ℂ :=
  ∫ x, density g f x

theorem density_int (hg : ContinuousOn g {x | Injective x}) (hf : Sp f) :
    Integrable (density g f) := Split.dens_int' hg hf (box_inj hf)

/-- The operator on the test side has a minus sign. No ordering of time is required. -/
theorem by_parts (hg : ContDiffOn ℝ ∞ g {x | Injective x}) (hf : Sp f) (j : Fin k) (μ : Fin 4) :
    smear (partialAt g j μ) f = -smear g (testD μ j f) := by
  have hc : HasCompactSupport (density g f) :=
    HasCompactSupport.intro (box_compact hf) fun x hx => (density_out hf hx g).eq_of_nhds
  have hz := integral_direction _ (vec j μ) (density_smooth hg hf) hc
  simp_rw [density_rule hg hf] at hz
  rw [integral_add (density_int (partial_cont hg _ _) hf)
    (density_int hg.continuousOn (sep_testD hf μ j))] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem weak_iff {a : (Fin k → E4) → ℂ} (hg : ContDiffOn ℝ ∞ g {x | Injective x})
    (ha : ContinuousOn a {x | Injective x}) (j : Fin k) (μ : Fin 4) :
    (∀ f, Sp f → smear a f = -smear g (testD μ j f)) ↔
      ∀ x : Fin k → E4, Injective x →
        HasDerivAt (fun t : ℝ => g (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ))))
          (a x) 0 := by
  have d (x : Fin k → E4) (hx : Injective x) :=
    along ((hg.contDiffAt ((inj_open k).mem_nhds hx)).differentiableAt (by simp)) j μ
  constructor
  · intro h x hx
    have e : partialAt g j μ x - a x = 0 := by
      apply Split.zero_of_sep ((partial_cont hg j μ).sub ha) _ hx
      intro f hf
      simp_rw [sub_mul]
      change (∫ y, density (partialAt g j μ) f y - density a f y) = 0
      rw [integral_sub (density_int (partial_cont hg j μ) hf) (density_int ha hf)]
      exact sub_eq_zero.mpr ((by_parts hg hf j μ).trans (h f hf).symm)
    rw [← sub_eq_zero.mp e]
    exact d x hx
  intro h f hf
  rw [← by_parts hg hf j μ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ box f
  · have hi := box_inj hf hx
    exact congrArg (fun c => c * ∏ i, f i (x i)) ((h x hi).unique (d x hi))
  simp [density, prod_out hx]

end

#print axioms DerivativeFields.testD
#print axioms DerivativeFields.support_mono
#print axioms DerivativeFields.sep_testD
#print axioms DerivativeFields.box_testD
#print axioms DerivativeFields.vec
#print axioms DerivativeFields.line_eq
#print axioms DerivativeFields.partialAt
#print axioms DerivativeFields.along
#print axioms DerivativeFields.partial_cont
#print axioms DerivativeFields.vary_product
#print axioms DerivativeFields.integral_direction
#print axioms DerivativeFields.density
#print axioms DerivativeFields.density_out
#print axioms DerivativeFields.density_smooth
#print axioms DerivativeFields.density_rule
#print axioms DerivativeFields.smear
#print axioms DerivativeFields.density_int
#print axioms DerivativeFields.by_parts
#print axioms DerivativeFields.weak_iff

end DerivativeFields
end
