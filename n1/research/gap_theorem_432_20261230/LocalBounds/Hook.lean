import XuGap.GraphScale
import XuGap.LocalTransport
import XuGap.MeasureOrbit
import XuGap.ShellQuotient
import XuGap.TensorGap

/-!
Xu v2, Appendix E.1, in signature (+---). All test tensor slots are
contravariant. D is the lower partial derivative, U the raised one.
All field identities are weak identities tested on a fixed local word.
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped ContDiff ENat InnerProductSpace

namespace XuGap

set_option synthInstance.maxHeartbeats 100000

set_option maxHeartbeats 600000

namespace Hook

abbrev I := Fin 4

abbrev X := I → ℝ

def e (i : I) : X := Pi.single i 1

def smooth : Subalgebra ℝ (X → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f h hf hh
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ h from hh)
  mul_mem' := by
    intro f h hf hh
    exact (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ h from hh)
  algebraMap_mem' := fun c => (show ContDiff ℝ ∞ (fun _ : X => c) from contDiff_const)

def S := ↥smooth

instance : CommRing S := inferInstanceAs (CommRing ↥smooth)

instance : Algebra ℝ S := inferInstanceAs (Algebra ℝ ↥smooth)

def S.val (f : S) : X → ℝ := (show ↥smooth from f).val

def mk (f : X → ℝ) (h : ContDiff ℝ ∞ f) : S := (⟨f,h⟩ : ↥smooth)

def ev (x : X) : S →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem extS {f g : S} (h : ∀ x, ev x f = ev x g) : f = g :=
  @Subtype.ext (X → ℝ) (fun u => u ∈ smooth) f g (funext h)

private theorem cd (f : S) : ContDiff ℝ ∞ f.val := (show ↥smooth from f).property

private theorem dif (f : S) : Differentiable ℝ f.val := (cd f).differentiable (by simp)

def D (i : I) : S →ₗ[ℝ] S where
  toFun f := mk (fun x => fderiv ℝ f.val x (e i)) (
    ((cd f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  map_add' f g := by
    apply extS; intro x
    change fderiv ℝ (fun x => f.val x + g.val x) x (e i) = _
    rw [fderiv_fun_add (dif f x) (dif g x)]
    rfl
  map_smul' c f := by
    apply extS; intro x
    change fderiv ℝ (fun x => c • f.val x) x (e i) = _
    rw [fderiv_fun_const_smul (dif f x) c]
    rfl

private theorem D_mul (i : I) (f g : S) :
    D i (f * g) = D i f * g + f * D i g := by
  apply extS; intro x
  change fderiv ℝ (fun x => f.val x * g.val x) x (e i) =
    fderiv ℝ f.val x (e i) * g.val x + f.val x * fderiv ℝ g.val x (e i)
  rw [fderiv_fun_mul (dif f x) (dif g x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

def sg (i : I) : ℝ := if i = 0 then 1 else -1

def g (i j : I) : ℝ := if i = j then sg i else 0

def U (i : I) : S →ₗ[ℝ] S where
  toFun f := sg i • D i f
  map_add' := by intros; rw [map_add,smul_add]
  map_smul' := by intros; rw [map_smul,smul_comm]; rfl

private theorem Ueq (i : I) (f : S) : U i f = sg i • D i f := rfl

private theorem U_mul (i : I) (f h : S) :
    U i (f * h) = U i f * h + f * U i h := by
  simp only [Ueq,D_mul,smul_add,smul_mul_assoc,mul_smul_comm]

end Hook

open Hook

abbrev Hook.Tensor := I → I → I → S

def Hook.alt (f : Tensor) : Tensor :=
  fun i j k => (1/2 : ℝ) • (f i j k - f j i k)

def Hook.tr (f : Tensor) (j : I) := ∑ i, sg i • f i j i

/-- Transpose of the projection on covariant fields. Remove the three-form
and the metric trace of the antisymmetrized test, each with factor 1/3. -/
def Hook.project (f : Tensor) : Tensor := fun i j k =>
  let b := alt f
  b i j k - (1/3 : ℝ) • (b i j k + b j k i + b k i j) -
    (1/3 : ℝ) • (g i k • tr b j - g j k • tr b i)

/-- Equality in a neighborhood permits unrestricted differentiation. -/
def Hook.Near (x : X) (f h : S) : Prop := f.val =ᶠ[𝓝 x] h.val

private theorem Hook.Near.atPoint {x : X} {f h : S} (a : Near x f h) : ev x f = ev x h :=
  Filter.EventuallyEq.eq_of_nhds a

private theorem Hook.Near.diff {x : X} {f h : S} (a : Near x f h) (i : I) :
    Near x (D i f) (D i h) := by
  have d := Filter.EventuallyEq.fderiv (𝕜 := ℝ) a
  exact d.mono fun _ he => congrArg (fun l : X →L[ℝ] ℝ => l (e i)) he

private theorem Hook.Near.scaled {x : X} {f h : S} (a : Near x f h) (c : ℝ) :
    Near x (c • f) (c • h) := (show f.val =ᶠ[𝓝 x] h.val from a).const_smul c

private theorem Hook.Near.minus {x : X} {f h a b : S} (u : Near x f h) (v : Near x a b) :
    Near x (f - a) (h - b) := Filter.EventuallyEq.sub u v

def Hook.Slab (R : ℝ) (f : S) : Prop := ∀ x : X, R < |x 0| → Near x f 0

abbrev Hook.Space := EuclideanSpace ℝ (Fin 3)

def Hook.spatial : X →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x j.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def Hook.cutoff : ContDiffBump (0 : Space) := ⟨2,3,by norm_num,by norm_num⟩

def Hook.χ (R : ℝ) : S :=
  mk (fun x => cutoff (R⁻¹ • spatial x))
    (cutoff.contDiff.comp (spatial.contDiff.const_smul R⁻¹))

theorem Hook.cutoff_one {R : ℝ} (hr : 0 < R) {x : X} (hx : ‖spatial x‖ ≤ 2*R) :
    ev x (χ R) = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr]
  change ‖spatial x‖ ≤ R * 2
  rwa [mul_comm]

theorem Hook.cutoff_zero {R : ℝ} (hr : 0 < R) {x : X} (hx : 3*R ≤ ‖spatial x‖) :
    ev x (χ R) = 0 := by
  apply cutoff.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hr]
  change R * 3 ≤ ‖spatial x‖
  rwa [mul_comm]

private theorem Hook.nearInner {R : ℝ} (hr : 0 < R) {x : X} (hx : ‖spatial x‖ < 2*R) :
    Near x (χ R) 1 := by
  filter_upwards [spatial.continuous.norm.continuousAt (gt_mem_nhds hx)] with y hy
  exact cutoff_one hr (le_of_lt hy)

private theorem Hook.nearOuter {R : ℝ} (hr : 0 < R) {x : X} (hx : 3*R < ‖spatial x‖) :
    Near x (χ R) 0 := by
  filter_upwards [spatial.continuous.norm.continuousAt (lt_mem_nhds hx)] with y hy
  exact cutoff_zero hr (le_of_lt hy)

private theorem Hook.nearZeroMul {x : X} {f : S} (h : Near x f 0) (b : S) : Near x (f*b) 0 := by
  unfold Near at *
  filter_upwards [h] with y hy
  change f.val y * b.val y = 0
  rw [hy]; exact zero_mul _

private theorem Hook.compactCylinder {R : ℝ} (hr : 0 < R) {f : S}
    (ht : Slab R f) (hs : ∀ x : X, 3*R < ‖spatial x‖ → Near x f 0) :
    HasCompactSupport f.val := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (3*R)) ?_
  intro x hx
  have t : |x 0| ≤ R := le_of_not_gt fun h => hx (ht x h).atPoint
  have s : ‖spatial x‖ ≤ 3*R := le_of_not_gt fun h => hx (hs x h).atPoint
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  cases i using Fin.cases with
  | zero => rw [Real.norm_eq_abs]; linarith
  | succ j => exact (PiLp.norm_apply_le (spatial x) j).trans s

private theorem Hook.slabMul {R : ℝ} {f : S} (h : Slab R f) (b : S) : Slab R (b*f) := by
  rw [mul_comm]
  exact fun x hx => nearZeroMul (h x hx) b

private theorem Hook.compactCut {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) :
    HasCompactSupport (χ R * f).val :=
  compactCylinder hr (slabMul h _) fun _ hx => nearZeroMul (nearOuter hr hx) f

/-- A compact spacetime cylinder containing the fixed word. -/
def Hook.InBox (ρ : ℝ) (y : X) := |y 0| ≤ ρ ∧ ‖spatial y‖ ≤ ρ

def Hook.Apart (ρ : ℝ) (f : S) :=
  ∀ x ∈ tsupport f.val, ∀ y, InBox ρ y → |x 0 - y 0| < ‖spatial x - spatial y‖

structure Hook.Edge (R : ℝ) (f : S) : Prop where
  time : Slab R f
  inner : ∀ x : X, ‖spatial x‖ < 2*R → Near x f 0
  outer : ∀ x : X, 3*R < ‖spatial x‖ → Near x f 0

private theorem Hook.D_one (i : I) : D i 1 = 0 := by
  apply extS; intro y
  change fderiv ℝ (fun _ : X => (1:ℝ)) y (e i) = ev y 0
  simp

private theorem Hook.edgeD {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) (i : I) :
    Edge R (D i (χ R) * f) := by
  refine ⟨slabMul h _,fun x hx => ?_,fun x hx => ?_⟩
  · exact nearZeroMul (by simpa only [D_one] using (nearInner hr hx).diff i) _
  · exact nearZeroMul (by simpa only [map_zero] using (nearOuter hr hx).diff i) _

private theorem Hook.Edge.scaled {R : ℝ} {f : S} (h : Edge R f) (c : ℝ) : Edge R (c • f) := by
  have a {x} (u : Near x f 0) : Near x (c • f) 0 := by simpa using u.scaled c
  exact ⟨fun x hx => a (h.time x hx),fun x hx => a (h.inner x hx),fun x hx => a (h.outer x hx)⟩

private theorem Hook.edgeU {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) (i : I) :
    Edge R (U i (χ R) * f) := by
  rw [Ueq,smul_mul_assoc]
  exact (edgeD hr h i).scaled _

theorem Hook.Edge.spacelike {R ρ : ℝ} {f : S} (h : Edge R f) (hR : 2*ρ < R) : Apart ρ f := by
  intro x hx y hy
  have hx' : ¬Near x f 0 := fun u => (notMem_tsupport_iff_eventuallyEq.mpr u) hx
  have ht : |x 0| ≤ R := le_of_not_gt fun t => hx' (h.time x t)
  have hs : 2*R ≤ ‖spatial x‖ := le_of_not_gt fun t => hx' (h.inner x t)
  linarith [abs_sub (x 0) (y 0), norm_sub_norm_le (spatial x) (spatial y), hy.1,hy.2]

/-- Orientation epsilon_{0123} = 1. -/
def Hook.eps (i j r s : I) : ℝ :=
  Matrix.detRowAlternating ![e i,e j,e r,e s]

theorem Hook.orientation : eps 0 1 2 3 = 1 := by
  have h : ![e 0,e 1,e 2,e 3] = (1 : Matrix I I ℝ) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold eps
  rw [h]
  exact Matrix.det_one

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Real-linear reads on smooth functions. Only the values on compact
tests enter the physical hypotheses. The extension away from compact
support is immaterial. -/
abbrev Hook.Read (Y : Type*) [AddCommGroup Y] [Module ℝ Y] := S →ₗ[ℝ] Y

def Hook.Local (ρ : ℝ) (A : Read Y) :=
  ∀ f : S, HasCompactSupport f.val → Apart ρ f → A f = 0

private theorem Hook.edge_zero {ρ R : ℝ} {A : Read Y} (ha : Local ρ A)
    (hr : 0 < R) (hR : 2*ρ < R) {f : S} (h : Edge R f) : A f = 0 :=
  ha f (compactCylinder hr h.time h.outer) (h.spacelike hR)

/-- Compactly tested stress conservation in the second slot. -/
def Hook.Conserved (T : I → I → Read Y) :=
  ∀ j (f : S), HasCompactSupport f.val → (∑ k, T j k (U k f)) = 0

/-- Ordinary stress-tensor translation input for any normalized smooth
time smear supported in the specified interval and a spatial cutoff.
P j is the local action of the translation generator. -/
def Hook.StressAction (T : I → I → Read Y) (P : I → Y) (ρ : ℝ) :=
  ∀ R : ℝ, 0 < R → 2*ρ < R → ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    Function.support h ⊆ Set.Icc (-R) R → (∫ t, h t) = 1 →
    ∀ f : S, (∀ x, ev x f = h (x 0)) → ∀ j, T j 0 (χ R * f) = P j

private theorem Hook.shift_zero {T : I → I → Read Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (cons : Conserved T) (hr : 0 < R) (hR : 2*ρ < R)
    (j : I) {f : S} (hf : Slab R f) :
    ∑ k, T j k (χ R * U k f) = 0 := by
  refine Eq.trans ?_ (cons j _ (compactCut hr hf))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U_mul,map_add,edge_zero (loc j k) hr hR (edgeU hr hf k),zero_add]

/-! Strengthening: a single ordinary stress measurement on each word
suffices. Move the time average by a compact primitive, then change
the spatial cutoff by locality. -/

private theorem Hook.primitive {R : ℝ} (hr : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ h) (hs : Function.support h ⊆ Set.Icc (-R) R)
    (hm : (∫ t, h t) = 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, HasDerivAt b (h t) t) ∧
      ∀ t, R < |t| → b t = 0 := by
  let b := fun t => ∫ y in (-R-1)..t, h y
  have hb (t : ℝ) : HasDerivAt b (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      hc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt
  refine ⟨b,contDiff_infty_iff_deriv.mpr ⟨fun t => (hb t).differentiableAt,?_⟩,hb,?_⟩
  · rwa [show deriv b = h from funext fun t => (hb t).deriv]
  · intro t ht
    rcases lt_abs.mp ht with ha | ha
    · unfold b
      rw [intervalIntegral.integral_of_le (show -R-1 ≤ t by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero,hm]
      intro y hy
      by_contra hne
      have he := hs (show y ∈ Function.support h from hne)
      exact hy ⟨by linarith [he.1],by linarith [he.2]⟩
    · have he : Set.EqOn h (fun _ => 0) (Set.uIcc (-R-1) t) := by
        intro y hy
        by_contra hne
        have hs' := hs (show y ∈ Function.support h from hne)
        have ht' : y ≤ max (-R-1) t := hy.2
        rcases le_max_iff.mp ht' with k|k <;> linarith [hs'.1]
      unfold b
      rw [intervalIntegral.integral_congr he]
      simp

private theorem Hook.time_change {T : I → I → Read Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (cons : Conserved T) (hr : 0 < R) (hR : 2*ρ < R)
    {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hs : Function.support h ⊆ Set.Icc (-R) R)
    (hm : (∫ t, h t) = 0) (f : S) (hf : ∀ x, ev x f = h (x 0)) (j : I) :
    T j 0 (χ R * f) = 0 := by
  obtain ⟨b,hb,hd,ho⟩ := primitive hr hc hs hm
  let u := mk (fun x : X => b (x 0)) (hb.comp (contDiff_apply ℝ ℝ 0))
  have ht : Slab R u := by
    intro x hx
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).abs.continuousAt
      (lt_mem_nhds hx)] with y hy
    exact ho _ hy
  have hu (i : I) : U i u = if i = 0 then f else 0 := by
    rw [Ueq]
    apply extS; intro x
    have d := ((hd (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (0:I) x)).fderiv
    rw [map_smul]
    change sg i • fderiv ℝ (b ∘ fun y : X => y 0) x (e i) = _
    rw [d]
    by_cases hi : i = 0
    · subst i
      simp [sg,e,hf]
    · simp [hi,e,Ne.symm hi]
  have a := shift_zero loc cons hr hR j ht
  rw [Finset.sum_eq_single (0:I)] at a
  · rwa [hu,if_pos rfl] at a
  · intro k _ hk
    simp [hu,hk]
  · simp

/-- Input at one finite radius with one ordinary compact time profile.
No reference to the hook construction occurs in this statement. -/
def Hook.Measured (T : I → I → Read Y) (P : I → Y) (r : ℝ) :=
  ∃ (h : ℝ → ℝ) (f : S), ContDiff ℝ ∞ h ∧ Function.support h ⊆ Set.Icc (-r) r ∧
    (∫ t, h t) = 1 ∧ (∀ x, ev x f = h (x 0)) ∧ ∀ j, T j 0 (χ r * f) = P j

private theorem Hook.spatial_change {ρ R r : ℝ} (hr : 0 < r) (hρ : 2*ρ < r) (hR : r ≤ R)
    {F : Read Y} (loc : Local ρ F) {f : S} (ht : Slab r f) :
    F (χ R * f) = F (χ r * f) := by
  have hR' := hr.trans_le hR
  have hs : Slab R f := fun y hy => ht y (hR.trans_lt hy)
  rw [← sub_eq_zero,← map_sub]
  apply loc
  · refine compactCylinder hR' ?_ ?_
    · intro x k
      simpa only [sub_zero] using (slabMul hs (χ R) x k).minus (slabMul hs (χ r) x k)
    · intro x k
      simpa only [sub_zero] using (nearZeroMul (nearOuter hR' k) f).minus
        (nearZeroMul (nearOuter hr (x := x) (by linarith)) f)
  · intro x hx y hy
    have a : ¬Near x (χ R * f - χ r * f) 0 :=
      fun u => (notMem_tsupport_iff_eventuallyEq.mpr u) hx
    have t : |x 0| ≤ r := by
      refine le_of_not_gt fun k => a ?_
      simpa using (slabMul ht (χ R) x k).minus (slabMul ht (χ r) x k)
    have s : 2*r ≤ ‖spatial x‖ := by
      refine le_of_not_gt fun k => a ?_
      have eq := (nearInner hR' (x := x) (by linarith)).minus (nearInner hr k)
      rw [sub_self] at eq
      rw [← sub_mul]
      exact nearZeroMul eq f
    linarith [abs_sub (x 0) (y 0),norm_sub_norm_le (spatial x) (spatial y),hy.1,hy.2]

theorem Hook.stress_from_one {T : I → I → Read Y} {P : I → Y} {ρ r : ℝ}
    (hr : 0 < r) (hρ : 2*ρ < r) (loc : ∀ j k, Local ρ (T j k))
    (cons : Conserved T) (one : Measured T P r) :
    StressAction T P r := by
  obtain ⟨g,b,hg,gs,gm,hb,meas⟩ := one
  intro R hR hR' h hc hs hm f hf j
  have rR : r ≤ R := by linarith
  have ht : Slab r b := by
    intro x hx
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).abs.continuousAt
      (lt_mem_nhds hx)] with y hy
    change ev y b = 0
    rw [hb]
    by_contra hn
    exact (not_le.mpr hy) (abs_le.mpr (gs (show y 0 ∈ Function.support g from hn)))
  have diff : Function.support (fun t => h t - g t) ⊆ Set.Icc (-R) R := by
    intro t ht'
    by_contra k
    have h1 : h t = 0 := Classical.byContradiction fun hn => k (hs hn)
    have h2 : g t = 0 := by
      by_contra hn
      have hh := gs (show t ∈ Function.support g from hn)
      exact k ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact ht' (show h t - g t = 0 by rw [h1,h2,sub_zero])
  have mass : (∫ t, h t - g t) = 0 := by
    rw [integral_sub (hc.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs))
      (hg.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc gs)),hm,gm,sub_self]
  have z := time_change loc cons hR (by linarith) (hc.sub hg) diff mass (f - b)
    (fun x => by rw [map_sub,hf,hb]) j
  rw [mul_sub,map_sub,spatial_change hr hρ rR (loc j 0) ht,meas] at z
  exact sub_eq_zero.mp z

section ComplexDomain

attribute [local instance 1100] Algebra.toModule

end ComplexDomain

-- Kernel audit

end XuGap
