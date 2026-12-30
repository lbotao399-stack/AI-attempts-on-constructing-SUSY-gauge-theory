import ProductAverage
import CompactCore
import CutoffConvergence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Strict-half support preserving reduction of joint Schwartz density.
The sole generic density input is the exact statement `SchwartzKernel.products_dense`
specialized to the physical Euclidean space. No half-support extension is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical
namespace Step17Prep.JointDensity

abbrev OneTest := 𝓢(Paper.Space, ℂ)

def ProductSet (k : ℕ) : Set (JointTest k) :=
  {P | ∃ f : Fin k → OneTest, (∀ j,HasCompactSupport (f j)) ∧ ∀ x, P x = ∏ j,f j (x j)}

def HalfProductSet (axis : Fin 4) (u : ℝ) (k : ℕ) : Set (JointTest k) :=
  {P | ∃ f : Fin k → OneTest, (∀ j,HasCompactSupport (f j)) ∧
    (∀ j x, x ∈ tsupport (f j) → u < x axis) ∧ ∀ x,P x = ∏ j,f j (x j)}

/-- Literal donor density proposition, not half-density, covariance, or positivity. -/
def ProductDensity : Prop := ∀ k : ℕ, Dense (Submodule.span ℂ (ProductSet k) : Set (JointTest k))

private theorem half_open (axis : Fin 4) (u : ℝ) : IsOpen {x : Paper.Space | u < x axis} :=
  isOpen_lt continuous_const (by fun_prop)

/-- A real smooth compact cutoff can be chosen equal to one on every compact K
strictly inside the physical halfspace, with topological support still strict. -/
theorem exists_half_cutoff (axis : Fin 4) (u : ℝ) (K : Set Paper.Space)
    (hK : IsCompact K) (hpos : ∀ x∈K,u<x axis) :
    ∃ c : OneTest, (∀ x∈K,c x=1) ∧ HasCompactSupport c ∧
      ∀ x∈tsupport c,u<x axis := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let U : Set Paper.Space := {x | u<x axis} ∩ Metric.ball 0 (B+1)
  have hU : IsOpen U := (half_open axis u).inter Metric.isOpen_ball
  have hKU : K ⊆ U := by
    intro x hx
    refine ⟨hpos x hx,?_⟩
    simpa [Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt (hB x hx) (lt_add_one B)
  obtain ⟨V,hV,hKV,hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  have hclos : IsCompact (closure V) := by
    apply (isCompact_closedBall (0 : Paper.Space) (B+1)).of_isClosed_subset isClosed_closure
    exact fun x hx => Metric.ball_subset_closedBall (hVU hx).2
  have hi : K ⊆ interior (closure V) := fun x hx =>
    interior_maximal subset_closure hV (hKV hx)
  obtain ⟨c,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,Paper.Space)) (n:=⊤) hK.isClosed hi
  let g : Paper.Space → ℂ := fun x => (c x : ℂ)
  have hs : Function.support g ⊆ closure V := by
    intro x hx
    by_contra h
    exact hx (by simp [g,h0 x h])
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hclos hs
  have hsm : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp c.contMDiff.contDiff
  refine ⟨hc.toSchwartzMap hsm,?_,hc,?_⟩
  · intro x hx
    change g x = 1
    change (c x : ℂ) = 1
    rw [h1.self_of_nhdsSet x hx]
    norm_num
  · intro x hx
    exact (hVU (closure_minimal hs isClosed_closure hx)).1

private theorem prod_growth {k : ℕ} (c : Fin k → OneTest) :
    Function.HasTemperateGrowth (fun x : Configuration k => ∏ j,c j (x j)) := by
  classical
  suffices h : ∀ s : Finset (Fin k), Function.HasTemperateGrowth
      (fun x : Configuration k => ∏ j ∈ s,c j (x j)) by
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Function.HasTemperateGrowth.const (E:=Configuration k) (1:ℂ))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((c i).hasTemperateGrowth.comp (ContinuousLinearMap.proj (R:=ℝ) i).hasTemperateGrowth).mul ih

/-- Multiply by a product of coordinate cutoffs, continuously in the full
Schwartz topology. The multiplier itself need not be Schwartz on the joint space. -/
def cropJoint {k : ℕ} (c : Fin k → OneTest) : JointTest k →L[ℂ] JointTest k :=
    SchwartzMap.smulLeftCLM ℂ (fun x : Configuration k => ∏ j,c j (x j))

@[simp] theorem cropJoint_apply {k : ℕ} (c : Fin k → OneTest) (p : JointTest k)
    (x : Configuration k) : cropJoint c p x = (∏ j,c j (x j))*p x := by
  exact SchwartzMap.smulLeftCLM_apply_apply (F:=ℂ) (prod_growth c) p x

/-- A cropped compact product is a product of genuine one-point Schwartz tests
with the support of each individual cutoff, not merely joint half support. -/
theorem cropJoint_product {k : ℕ} (axis : Fin 4) (u : ℝ) (c : Fin k → OneTest)
    (hc : ∀ j x, x ∈ tsupport (c j) → u < x axis) (p : JointTest k)
    (hp : p ∈ ProductSet k) : cropJoint c p ∈ HalfProductSet axis u k := by
  obtain ⟨f,hf,hP⟩ := hp
  let g : Fin k → OneTest := fun j => SchwartzMap.smulLeftCLM ℂ (c j) (f j)
  have he (j : Fin k) (x : Paper.Space) : g j x = c j x*f j x :=
    SchwartzMap.smulLeftCLM_apply_apply (F:=ℂ) (c j).hasTemperateGrowth (f j) x
  have hs (j : Fin k) : tsupport (g j) ⊆ tsupport (c j) := by
    have heq : (g j : Paper.Space→ℂ) = fun x => c j x*f j x := funext (he j)
    rw [heq]
    exact tsupport_mul_subset_left
  refine ⟨g,?_,fun j x hx=>hc j x (hs j hx),?_⟩
  · intro j
    have heq : (g j : Paper.Space→ℂ) = fun x => c j x*f j x := funext (he j)
    rw [hasCompactSupport_def,heq]
    exact ((hf j).mul_left (f:=c j)).isCompact
  · intro x
    rw [cropJoint_apply,hP,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => (he j (x j)).symm)

/-- Compact joint half tests lie in the closure of the span of strict-half
product tests, assuming only unrestricted compact-product density of the donor.
One multiplier for each actual coordinate projection fixes the whole joint test. -/
theorem compact_half_span_closure {k : ℕ} (hD : ProductDensity) (axis : Fin 4) (u : ℝ)
    (f : JointTest k) (hf : HasCompactSupport f)
    (hpos : ∀ x∈tsupport f,∀ j,u<x j axis) :
    f ∈ closure (Submodule.span ℂ (HalfProductSet axis u k) : Set (JointTest k)) := by
  classical
  have hc (j : Fin k) : ∃ c : OneTest, (∀ x∈((fun x : Configuration k => x j) '' tsupport f),c x=1) ∧
      HasCompactSupport c ∧ ∀ x∈tsupport c,u<x axis := by
    apply exists_half_cutoff axis u _ (hf.isCompact.image (by fun_prop))
    rintro x ⟨y,hy,rfl⟩
    exact hpos y hy j
  choose c h1 hc hstrict using hc
  let T := cropJoint c
  let A := Submodule.span ℂ (HalfProductSet axis u k)
  have hmap : Submodule.span ℂ (ProductSet k) ≤ A.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    intro p hp
    exact Submodule.subset_span (cropJoint_product axis u c (fun j x hx => hstrict j x hx) p hp)
  have hclosed : IsClosed (T ⁻¹' (closure (A : Set (JointTest k)))) := isClosed_closure.preimage T.continuous
  have hs : (Submodule.span ℂ (ProductSet k) : Set (JointTest k)) ⊆ T ⁻¹' (closure (A : Set (JointTest k))) :=
    fun p hp => subset_closure (hmap hp)
  have hfmem := closure_minimal hs hclosed ((hD k) f)
  have hfix : T f = f := by
    ext x
    by_cases hx : x∈tsupport f
    · rw [cropJoint_apply]
      have hj (j : Fin k) : c j (x j) = 1 := h1 j _ ⟨x,hx,rfl⟩
      simp [hj]
    · have hz : f x=0 := by
        by_contra h
        exact hx (subset_tsupport f h)
      change cropJoint c f x = f x
      rw [cropJoint_apply,hz,mul_zero]
  simpa [T,A,hfix] using hfmem

/-- Remove the compactness restriction by the already proved support-preserving
canonical cutoff convergence, still without opening the plane. -/
theorem half_span_closure {k : ℕ} (hD : ProductDensity) (axis : Fin 4) (u : ℝ)
    (f : JointTest k) (hpos : ∀ x∈tsupport f,∀ j,u<x j axis) :
    f ∈ closure (Submodule.span ℂ (HalfProductSet axis u k) : Set (JointTest k)) := by
  apply isClosed_closure.mem_of_tendsto (compactCutoff_tendsto f)
  filter_upwards with n
  exact compact_half_span_closure hD axis u (compactCutoff n f) (compactCutoff_hasCompactSupport n f)
    (fun x hx j => hpos x (compactCutoff_support_subset n f hx) j)

#print axioms exists_half_cutoff
#print axioms cropJoint_product
#print axioms compact_half_span_closure
#print axioms half_span_closure
end Step17Prep.JointDensity
