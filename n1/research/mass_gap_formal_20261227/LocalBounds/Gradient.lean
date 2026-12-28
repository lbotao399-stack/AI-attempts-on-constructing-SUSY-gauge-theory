import XuGap

/-!
# Two intersecting circles for Xu v2, Appendix C.3

Use the two common null rays to identify the two linear primitives modulo
the tested errors. The remaining four rays separate the mixed coefficients.
All divisions take place on compact smooth tests in Euclidean transfer units.
-/

noncomputable section
open Filter Topology MeasureTheory Set Asymptotics
open scoped ComplexConjugate InnerProductSpace ContDiff ENat SchwartzMap
namespace XuGap

abbrev UniformGradient.Z := ℂ × ℂ
open UniformGradient
def UniformGradient.north : Z := (1, 0)
def UniformGradient.south : Z := (0, 1)
def UniformGradient.bar (z : Z) : Z := (conj z.1, conj z.2)
def UniformGradient.perp (z : Z) : Z := (-conj z.2, conj z.1)
def UniformGradient.det (x y : Z) : ℂ := x.1 * y.2 - x.2 * y.1

/-- Lower-index Pauli convention of XuGap.bispinor. -/
def UniformGradient.symbol (u z : Z) (k : Momentum) : ℂ :=
  u.1 * ((k 0 + (k 3 : ℂ)) * z.1 + (k 1 - Complex.I * k 2) * z.2) +
  u.2 * ((k 1 + Complex.I * k 2) * z.1 + (k 0 - (k 3 : ℂ)) * z.2)

def UniformGradient.ray (z : Z) (k : Momentum) := symbol (bar z) z k

theorem UniformGradient.ray_real (z : Z) (k : Momentum) : ((ray z k).re : ℂ) = ray z k := by
  apply Complex.ext
  · simp
  · simp [ray, symbol, bar]
    ring

theorem UniformGradient.ray_perp (z : Z) (k : Momentum) (h : k 0 = 0) :
    ray (perp z) k = -ray z k := by
  simp [ray, symbol, bar, perp, h]
  ring

theorem UniformGradient.det_perp {z : Z} (h : z ≠ 0) : det z (perp z) ≠ 0 := by
  intro e
  rw [det, perp] at e
  change z.1 * conj z.1 - z.2 * -conj z.2 = 0 at e
  rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero] at e
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg z.1)
    (Complex.normSq_nonneg z.2)).mp e
  exact h (Prod.ext (Complex.normSq_eq_zero.mp a) (Complex.normSq_eq_zero.mp b))

theorem UniformGradient.symbol_smooth (u z : Z) : ContDiff ℝ ∞ (symbol u z) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun k : Momentum => (k i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff
  unfold symbol
  exact (contDiff_const.mul (((h 0).add (h 3)).mul contDiff_const |>.add
    (((h 1).sub (contDiff_const.mul (h 2))).mul contDiff_const))).add
    (contDiff_const.mul ((((h 1).add (contDiff_const.mul (h 2))).mul contDiff_const).add
       (((h 0).sub (h 3)).mul contDiff_const)))

theorem UniformGradient.symbol_scale (u z : Z) (k : Momentum) (t : ℝ) :
    symbol u z (t • k) = (t : ℂ) * symbol u z k := by
  simp [symbol]
  ring

theorem UniformGradient.ray_scale (z : Z) (k : Momentum) (t : ℂ) :
    ray (t • z) k = conj t * t * ray z k := by
  simp [ray, bar, symbol]
  ring

theorem UniformGradient.ray_sum (x y : Z) (k : Momentum) :
    ray (x+y) k + ray (x-y) k = 2 * (ray x k + ray y k) := by
  simp [ray, bar, symbol]
  ring

theorem UniformGradient.ray_cont (k : Momentum) : Continuous (fun z => ray z k) := by
  unfold ray bar symbol
  simp only
  exact ((Complex.continuous_conj.comp continuous_fst).mul (by fun_prop)).add
    ((Complex.continuous_conj.comp continuous_snd).mul (by fun_prop))

/-- A nonzero covector cannot annihilate all real null rays. -/
theorem UniformGradient.some_ray {k : Momentum} (hk : k ≠ 0) : ∃ x : Z, ray x k ≠ 0 := by
  by_contra! h
  have a := congrArg Complex.re (h north)
  have b := congrArg Complex.re (h south)
  have c := congrArg Complex.re (h (1,1))
  have d := congrArg Complex.re (h (1,Complex.I))
  simp [ray, bar, symbol, north, south] at a b c d
  apply hk
  ext i
  change k i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> linarith

private theorem UniformGradient.near_line {k : Momentum} {x : Z} (h : ray x k ≠ 0) (y : Z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ray (x + (t : ℂ) • y) k ≠ 0 ∧
      ray (x - (t : ℂ) • y) k ≠ 0 := by
  have a : Continuous (fun t : ℝ => ray (x + (t : ℂ) • y) k) :=
    (ray_cont k).comp (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have b : Continuous (fun t : ℝ => ray (x - (t : ℂ) • y) k) :=
    (ray_cont k).comp (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const))
  exact ((a.continuousAt.eventually_ne (x := 0) (by simpa using h)).and
    (b.continuousAt.eventually_ne (x := 0) (by simpa using h))).filter_mono nhdsWithin_le_nhds

/-- If the antipode is a zero, rotate slightly in one of two senses.
The sum of its two perturbed values is nonzero. -/
theorem UniformGradient.poles {k : Momentum} (hk : k ≠ 0) :
    ∃ x : Z, ray x k ≠ 0 ∧ ray (perp x) k ≠ 0 := by
  obtain ⟨x,hx⟩ := some_ray hk
  by_cases h : ray (perp x) k ≠ 0
  · exact ⟨x,hx,h⟩
  replace h := not_ne_iff.mp h
  obtain ⟨t,ht,ha,hb⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    (near_line hx (perp x))).exists
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hp : perp (x + (t : ℂ) • perp x) = perp x - (t : ℂ) • x := by
    ext <;> simp [perp, sub_eq_add_neg]
    ring
  have hm : perp (x - (t : ℂ) • perp x) = perp x + (t : ℂ) • x := by
    ext <;> simp [perp, sub_eq_add_neg]
    ring
  by_cases he : ray (perp x - (t : ℂ) • x) k = 0
  · refine ⟨_,hb,?_⟩
    rw [hm]
    have s := ray_sum (perp x) ((t : ℂ) • x) k
    rw [he, add_zero, h, zero_add, ray_scale, Complex.conj_ofReal] at s
    rw [s]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ht' ht') hx)
  · exact ⟨_,ha,by rwa [hp]⟩

/-- A real, unit spatial offset and four projective sample directions. -/
structure UniformGradient.Meridian (x y : Z) (c : ℂ) where
  w : Momentum
  spatial : w 0 = 0
  unit : ‖w‖ = 1
  first : ray x w = 0
  last : ray y w = 0
  plus : ray (x + c • y) w = 0
  minus : ray (x - c • y) w = 0

private def UniformGradient.constraints (x z : Z) : Momentum →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun k := ![k 0, (ray x k).re, (ray z k).re]
  map_add' k l := by
    have r (u : Z) : ray u (k+l) = ray u k + ray u l := by
      simp [ray, symbol]
      ring
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl <;> simp [r]
  map_smul' t k := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl <;> simp [ray, symbol_scale]

theorem UniformGradient.meridian (x : Z) (a c : ℂ) : Nonempty (Meridian x (a • perp x) c) := by
  let y := a • perp x
  let T := constraints x (x + c • y)
  have h : ¬ Function.Injective T := by
    intro hi
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [finrank_euclideanSpace, Module.finrank_pi] at hl
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨p,q,hpq,hn⟩ := h
  let w := ‖p-q‖⁻¹ • (p-q)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))]
  have ht : T w = 0 := by simp [w, map_sub, hpq]
  have h₀ : w 0 = 0 := congrFun ht 0
  have hx : ray x w = 0 := by
    rw [← ray_real, show (ray x w).re = 0 from congrFun ht 1, Complex.ofReal_zero]
  have hy : ray y w = 0 := by rw [ray_scale, ray_perp _ w h₀, hx, neg_zero, mul_zero]
  have hp : ray (x + c • y) w = 0 := by
    rw [← ray_real, show (ray (x+c • y) w).re = 0 from congrFun ht 2, Complex.ofReal_zero]
  refine ⟨⟨w,h₀,hw,hx,hy,hp,?_⟩⟩
  have hs := ray_sum x (c • y) w
  rw [hp, zero_add, hx, ray_scale, hy, mul_zero, zero_add, mul_zero] at hs
  exact hs

structure UniformGradient.Frame where
  x : Z
  y : Z
  basis : det x y ≠ 0
  realLine : Meridian x y 1
  imagLine : Meridian x y Complex.I

def UniformGradient.Frame.patch (F : Frame) : Set Momentum :=
  {k | ray F.x k ≠ 0 ∧ ray F.y k ≠ 0 ∧
    ray (F.x + F.y) k ≠ 0 ∧ ray (F.x - F.y) k ≠ 0 ∧
    ray (F.x + Complex.I • F.y) k ≠ 0 ∧ ray (F.x - Complex.I • F.y) k ≠ 0}

theorem UniformGradient.Frame.open_patch (F : Frame) : IsOpen F.patch := by
  have o (z : Z) : IsOpen {k | ray z k ≠ 0} :=
    isOpen_ne_fun (symbol_smooth (bar z) z).continuous continuous_const
  exact (o F.x).inter ((o F.y).inter ((o _).inter ((o _).inter ((o _).inter (o _)))))

/-- The cover includes spacelike, timelike and nonzero lightlike transfers. -/
theorem UniformGradient.frame_at {k : Momentum} (hk : k ≠ 0) : ∃ F : Frame, k ∈ F.patch := by
  obtain ⟨x,hx,hy⟩ := poles hk
  have xn : x ≠ 0 := by intro e; apply hx; simp [e, ray, symbol, bar]
  obtain ⟨t,ht,⟨a,b⟩,c,d⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    ((near_line hx (perp x)).and (near_line hx (Complex.I • perp x)))).exists
  have hn := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  obtain ⟨p⟩ := meridian x t 1
  obtain ⟨q⟩ := meridian x t Complex.I
  have e : det x ((t : ℂ) • perp x) ≠ 0 := by
    rw [show det x ((t : ℂ) • perp x) = t * det x (perp x) by simp [det]; ring]
    exact mul_ne_zero hn (det_perp xn)
  rw [smul_comm (t : ℂ) Complex.I] at c d
  have ey : ray ((t : ℂ) • perp x) k ≠ 0 := by
    rw [ray_scale, Complex.conj_ofReal]
    exact mul_ne_zero (mul_ne_zero hn hn) hy
  exact ⟨⟨x,_,e,p,q⟩, hx,ey,a,b,c,d⟩

section Interpolation

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
abbrev UniformGradient.Tri (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Z →ₗ[ℂ] Z →ₗ[ℂ] Z →ₗ[ℂ] V

theorem UniformGradient.basis_span {x y : Z} (h : det x y ≠ 0) (z : Z) :
    ∃ a b : ℂ, z = a • x + b • y := by
  refine ⟨det z y / det x y, det x z / det x y, ?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> unfold det <;> ring

theorem UniformGradient.bar_basis {x y : Z} (h : det x y ≠ 0) : det (bar x) (bar y) ≠ 0 := by
  rw [show det (bar x) (bar y) = conj (det x y) by simp [bar,det]]
  simpa using h

def UniformGradient.diag (A : Tri W) (z : Z) := A (bar z) z z
def UniformGradient.cross (A : Tri W) (u x y : Z) := A u x y + A u y x

private theorem UniformGradient.odd_even (A : Tri W) (B : Submodule ℂ W) (x y : Z)
    (hx : diag A x ∈ B) (hy : diag A y ∈ B)
    (hp : diag A (x+y) ∈ B) (hm : diag A (x-y) ∈ B) :
    cross A (bar x) x y + A (bar y) x x ∈ B ∧
    A (bar x) y y + cross A (bar y) x y ∈ B := by
  have ep : bar (x+y) = bar x + bar y := by simp [bar]
  have em : bar (x-y) = bar x - bar y := by simp [bar]
  constructor
  · apply (B.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
    convert B.sub_mem (B.sub_mem hp hm) (B.smul_mem (2 : ℂ) hy) using 1
    simp only [diag, cross, ep, em, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    module
  · apply (B.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
    convert B.sub_mem (B.add_mem hp hm) (B.smul_mem (2 : ℂ) hx) using 1
    simp only [diag, cross, ep, em, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    module

private theorem UniformGradient.both_parts (B : Submodule ℂ W) {a b : W}
    (hp : a + b ∈ B) (hm : a - b ∈ B) : a ∈ B ∧ b ∈ B := by
  constructor
  · apply (B.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
    convert B.add_mem hp hm using 1
    module
  · apply (B.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
    convert B.sub_mem hp hm using 1
    module

private theorem UniformGradient.quadratic (A : Tri W) (B : Submodule ℂ W) {x y : Z} (h : det x y ≠ 0)
    (u : Z) (hx : A u x x ∈ B) (hy : A u y y ∈ B) (hm : cross A u x y ∈ B) (z : Z) :
    A u z z ∈ B := by
  obtain ⟨a,b,rfl⟩ := basis_span h z
  convert B.add_mem (B.add_mem (B.smul_mem (a*a) hx) (B.smul_mem (b*b) hy))
    (B.smul_mem (a*b) hm) using 1
  simp only [cross, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- The six directions are unisolvent for bidegree (1,2) modulo any
complex submodule. Only the symmetric part of the last two slots enters. -/
theorem UniformGradient.interpolate (A : Tri W) (B : Submodule ℂ W) {x y : Z} (h : det x y ≠ 0)
    (hx : diag A x ∈ B) (hy : diag A y ∈ B)
    (hp : diag A (x+y) ∈ B) (hm : diag A (x-y) ∈ B)
    (hi : diag A (x+Complex.I • y) ∈ B) (hj : diag A (x-Complex.I • y) ∈ B)
    (u z : Z) : A u z z ∈ B := by
  have eb : bar (Complex.I • y) = (-Complex.I) • bar y := by simp [bar]
  have hy' : diag A (Complex.I • y) ∈ B := by
    simp only [diag, eb, map_smul, LinearMap.smul_apply]
    exact B.smul_mem _ (B.smul_mem _ (B.smul_mem _ hy))
  obtain ⟨p,q⟩ := odd_even A B x y hx hy hp hm
  obtain ⟨r,s⟩ := odd_even A B x (Complex.I • y) hx hy' hi hj
  have r' : cross A (bar x) x y - A (bar y) x x ∈ B := by
    apply (B.smul_mem_iff Complex.I_ne_zero).mp
    convert r using 1
    simp only [cross, eb, map_smul, LinearMap.smul_apply]
    module
  have s' : A (bar x) y y - cross A (bar y) x y ∈ B := by
    convert B.neg_mem s using 1
    simp only [cross, eb, map_smul, LinearMap.smul_apply, smul_smul, neg_mul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
    module
  obtain ⟨m,n⟩ := both_parts B p r'
  obtain ⟨v,w⟩ := both_parts B q s'
  obtain ⟨a,b,rfl⟩ := basis_span (bar_basis h) u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact B.add_mem (B.smul_mem _ (quadratic A B h (bar x) hx v m z))
    (B.smul_mem _ (quadratic A B h (bar y) n hy w z))

end Interpolation

section Tests

/-- A multiplier on a test in normalized transfer coordinates. -/
def UniformGradient.diff (f : CompactTransfer) (u z : Z) : CompactTransfer where
  f k := f.f k * (Complex.I * symbol u z k)
  smooth := f.smooth.mul (contDiff_const.mul (symbol_smooth _ _))
  compact := f.compact.mul_right

theorem UniformGradient.diff_support (f : CompactTransfer) (u z : Z) :
    tsupport (diff f u z).f ⊆ tsupport f.f := tsupport_mul_subset_left

private theorem UniformGradient.test_ext {f g : CompactTransfer} (h : ∀ k, f.f k = g.f k) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem UniformGradient.diff_comm (f : CompactTransfer) (u v z : Z) :
    diff (diff f u z) v z = diff (diff f v z) u z := by
  apply test_ext
  intro k
  simp only [diff]
  ring

/-- Divide only on a patch where the shared real ray does not vanish. -/
theorem UniformGradient.divide_ray (f : CompactTransfer) (z : Z) (h : ∀ k ∈ tsupport f.f, ray z k ≠ 0) :
    ∃ g : CompactTransfer, tsupport g.f ⊆ tsupport f.f ∧ diff g (bar z) z = f := by
  let a := fun k => Complex.I * ray z k
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul (symbol_smooth _ _)
  have nz (k) (hk : k ∈ tsupport f.f) : a k ≠ 0 := mul_ne_zero Complex.I_ne_zero (h k hk)
  let g := fun k => f.f k * (a k)⁻¹
  have hs : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport f.f
    · exact f.smooth.contDiffAt.mul (ha.contDiffAt.inv (nz k hk))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hk] with x hx
      simp [g, hx]
  refine ⟨⟨g,hs,f.compact.mul_right⟩, tsupport_mul_subset_left, test_ext ?_⟩
  intro k
  change f.f k * (a k)⁻¹ * a k = f.f k
  by_cases hk : f.f k = 0
  · rw [hk, zero_mul, zero_mul]
  · rw [mul_assoc, inv_mul_cancel₀ (nz k (subset_closure (s := Function.support f.f) hk)), mul_one]

/-- Smooth compact kernels at fixed shape have a common cost at every scale. -/
theorem UniformGradient.test_cost {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : CompactTransfer) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (A : Momentum → H) (M : ℝ),
      Continuous A → (∀ x, ‖A x‖ ≤ M) →
      ‖∫ x, inverseKernel f.test x •
        A (translateBy (t⁻¹ • ContinuousLinearMap.id ℝ Momentum) x)‖ ≤ C * M := by
  exact ⟨_,integral_nonneg (fun _ => norm_nonneg _),fun _ _ _ ha hb =>
    (patch_cost f.test _ ha hb).2⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Each component of the tested odd field is trilinear in the undotted
and two dotted slots. The circle-dependent primitive can be arbitrarily
large. Its normalization absorbs one power of the physical shell radius. -/
structure UniformGradient.Reads (W : Type*) [AddCommGroup W] [Module ℂ W] where
  field : CompactTransfer → Tri W
  add : ∀ f g h : CompactTransfer, (∀ k, f.f k = g.f k + h.f k) →
    ∀ u z, field f u z z = field g u z z + field h u z z
  prim : Momentum → CompactTransfer → Z →ₗ[ℂ] W
  grad : Momentum → CompactTransfer → Tri W
  test : ∀ w f u z v, grad w f u z v = prim w (diff f u z) v

def UniformGradient.Reads.residual (R : Reads W) (w : Momentum) (f : CompactTransfer) : Tri W :=
  R.field f - R.grad w f

def UniformGradient.Reads.curl (R : Reads W) (f : CompactTransfer) (z : Z) :=
  R.field (diff f south z) north z z - R.field (diff f north z) south z z

/-- Exactly four readings of one meridian, with one common linear primitive. -/
def UniformGradient.OnCircle (R : Reads W) (B : Submodule ℂ W) {x y : Z} {c : ℂ}
    (m : Meridian x y c) (U : Set Momentum) : Prop :=
  ∀ f : CompactTransfer, tsupport f.f ⊆ U →
    diag (R.residual m.w f) x ∈ B ∧ diag (R.residual m.w f) y ∈ B ∧
    diag (R.residual m.w f) (x + c • y) ∈ B ∧
    diag (R.residual m.w f) (x - c • y) ∈ B

def UniformGradient.Samples (R : Reads W) (B : Submodule ℂ W) (F : Frame) :=
  OnCircle R B F.realLine F.patch ∧ OnCircle R B F.imagLine F.patch

private theorem UniformGradient.common_pole {R : Reads W} {B : Submodule ℂ W} {p q : Momentum}
    {U : Set Momentum} {z : Z} (hz : ∀ k ∈ U, ray z k ≠ 0)
    (hp : ∀ g : CompactTransfer, tsupport g.f ⊆ U → diag (R.residual p g) z ∈ B)
    (hq : ∀ g : CompactTransfer, tsupport g.f ⊆ U → diag (R.residual q g) z ∈ B)
    (f : CompactTransfer) (hf : tsupport f.f ⊆ U) :
    R.prim q f z - R.prim p f z ∈ B := by
  obtain ⟨g,hg,e⟩ := divide_ray f z (fun k hk => hz k (hf hk))
  have d := B.sub_mem (hp g (hg.trans hf)) (hq g (hg.trans hf))
  simpa only [diag, Reads.residual, LinearMap.sub_apply, R.test, e,
    sub_sub_sub_cancel_left] using d

/-- Identify the linear primitives at both poles, then at all spinors.
No bound on either primitive separately occurs. -/
theorem UniformGradient.common_gradient {R : Reads W} {B : Submodule ℂ W} {F : Frame} (h : Samples R B F)
    (f : CompactTransfer) (hf : tsupport f.f ⊆ F.patch) (z : Z) :
    R.prim F.imagLine.w f z - R.prim F.realLine.w f z ∈ B := by
  have a := common_pole (U := F.patch) (R := R) (B := B) (z := F.x)
    (fun _ hk => hk.1) (fun g hg => (h.1 g hg).1) (fun g hg => (h.2 g hg).1) f hf
  have b := common_pole (U := F.patch) (R := R) (B := B) (z := F.y)
    (fun _ hk => hk.2.1) (fun g hg => (h.1 g hg).2.1) (fun g hg => (h.2 g hg).2.1) f hf
  obtain ⟨u,v,rfl⟩ := basis_span F.basis z
  simp only [map_add, map_smul]
  convert B.add_mem (B.smul_mem u a) (B.smul_mem v b) using 1
  module

theorem UniformGradient.recover {R : Reads W} {B : Submodule ℂ W} {F : Frame} (h : Samples R B F)
    (f : CompactTransfer) (hf : tsupport f.f ⊆ F.patch) (u z : Z) :
    R.residual F.realLine.w f u z z ∈ B := by
  have switch (v) (hv : diag (R.residual F.imagLine.w f) v ∈ B) :
      diag (R.residual F.realLine.w f) v ∈ B := by
    have d := common_gradient h (diff f (bar v) v) ((diff_support ..).trans hf) v
    convert B.add_mem hv d using 1
    simp only [diag, Reads.residual, LinearMap.sub_apply, R.test]
    module
  obtain ⟨a,b,c,d⟩ := h.1 f hf
  rw [one_smul] at c d
  obtain ⟨_,_,e,g⟩ := h.2 f hf
  exact interpolate _ B F.basis a b c d (switch _ e) (switch _ g) u z

/-- The two normalized derivatives commute on tests. -/
theorem UniformGradient.local_curl {R : Reads W} {B : Submodule ℂ W} {F : Frame} (h : Samples R B F)
    (f : CompactTransfer) (hf : tsupport f.f ⊆ F.patch) (z : Z) : R.curl f z ∈ B := by
  have a := recover h (diff f south z) ((diff_support ..).trans hf) north z
  have b := recover h (diff f north z) ((diff_support ..).trans hf) south z
  have hh := B.sub_mem a b
  simp only [Reads.residual, LinearMap.sub_apply, R.test, diff_comm f south north z,
    sub_sub_sub_cancel_right] at hh
  exact hh

end Tests

section Cover

/-- A single bump inside an admissible patch. -/
structure UniformGradient.Chart where
  frame : Frame
  center : Momentum
  bump : ContDiffBump center
  inside : tsupport (⇑bump) ⊆ frame.patch

def UniformGradient.Chart.core (C : Chart) := Metric.ball C.center C.bump.rIn

theorem UniformGradient.atlas (K : Set Momentum) (hc : IsCompact K) (hn : 0 ∉ K) :
    ∃ s : Finset Chart, K ⊆ ⋃ c ∈ s, c.core := by
  apply hc.elim_finite_subcover Chart.core (fun _ => Metric.isOpen_ball)
  intro k hk
  obtain ⟨F,hF⟩ := frame_at (show k ≠ 0 by rintro rfl; exact hn hk)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (F.open_patch.mem_nhds hF)
  let b : ContDiffBump k := ⟨r/2,r,by linarith,by linarith⟩
  have hb : tsupport (⇑b) ⊆ F.patch := b.tsupport_eq.subset.trans hs
  exact mem_iUnion.mpr ⟨⟨F,k,b,hb⟩,Metric.mem_ball_self b.rIn_pos⟩

theorem UniformGradient.Chart.split (C : Chart) (f : CompactTransfer) :
    ∃ g h : CompactTransfer, (∀ k, f.f k = g.f k + h.f k) ∧
      tsupport g.f ⊆ C.frame.patch ∧ tsupport h.f ⊆ tsupport f.f \ C.core := by
  have hs : ContDiff ℝ ∞ (fun k => (C.bump k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (C.bump.contDiff (n := ⊤))
  refine ⟨⟨fun k => f.f k * C.bump k, f.smooth.mul hs, f.compact.mul_right⟩,
    ⟨fun k => f.f k * (1 - (C.bump k : ℂ)), f.smooth.mul (contDiff_const.sub hs),
      f.compact.mul_right⟩, ?_, ?_, ?_⟩
  · intro k
    dsimp
    ring
  · refine Subset.trans ?_ C.inside
    apply closure_minimal _ (isClosed_tsupport _)
    intro k hk
    apply subset_closure
    change C.bump k ≠ 0
    intro e
    apply hk
    simp [e]
  · intro k hk
    refine ⟨tsupport_mul_subset_left hk,?_⟩
    intro he
    apply (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hk
    filter_upwards [Metric.isOpen_ball.mem_nhds he] with x hx
    simp [C.bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem UniformGradient.Reads.add_curl (R : Reads W) {f g h : CompactTransfer}
    (e : ∀ k, f.f k = g.f k + h.f k) (z : Z) :
    R.curl f z = R.curl g z + R.curl h z := by
  have d (u : Z) (k : Momentum) :
      (diff f u z).f k = (diff g u z).f k + (diff h u z).f k := by
    simp only [diff, e, add_mul]
  rw [Reads.curl, R.add _ _ _ (d south), R.add _ _ _ (d north), Reads.curl, Reads.curl]
  abel

/-- A finite sequence of splits suffices. No continuity of a transfer
density or convergence of a sum of patch constants is needed. -/
theorem UniformGradient.glue (R : Reads W) (B : Submodule ℂ W) (s : Finset Chart)
    (input : ∀ C ∈ s, Samples R B C.frame) (f : CompactTransfer)
    (cover : tsupport f.f ⊆ ⋃ c ∈ s, c.core) (z : Z) : R.curl f z ∈ B := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hf (k) : f.f k = 0 := by
      by_contra he
      have h := cover (subset_closure (s := Function.support f.f) he)
      simp at h
    have e := R.add_curl (f := f) (g := f) (h := f) (fun k => by simp [hf]) z
    have hz : R.curl f z = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [hz]
    exact B.zero_mem
  | @insert c s _ ih =>
    obtain ⟨g,h,e,hg,hh⟩ := c.split f
    rw [R.add_curl e]
    apply B.add_mem (local_curl (input c (Finset.mem_insert_self _ _)) g hg z)
    refine ih (fun j hj => input j (Finset.mem_insert_of_mem hj)) h ?_
    intro k hk
    obtain ⟨ha,hb⟩ := hh hk
    have d := cover ha
    simpa only [Finset.set_biUnion_insert, Set.mem_union, or_iff_right hb] using d

end Cover

section Dilations

open Real

def UniformGradient.dilate (f : CompactTransfer) (r : ℝ) (hr : r ≠ 0) : CompactTransfer where
  f k := f.f (r • k)
  smooth := f.smooth.comp (contDiff_const.smul contDiff_id)
  compact := f.compact.comp_homeomorph (Homeomorph.smulOfNeZero r hr)

theorem UniformGradient.scaled_kernel (f : CompactTransfer) (r : ℝ) (hr : r ≠ 0) (x : Momentum) :
    inverseKernel (dilate f r hr).test (r • x) =
      |(r ^ Module.finrank ℝ Momentum)⁻¹| • inverseKernel f.test x := by
  simp only [inverseKernel, SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq']
  rw [← Measure.integral_comp_smul]
  apply integral_congr_ae
  filter_upwards with k
  rw [real_inner_smul_right, real_inner_smul_left]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem UniformGradient.scaled_read (f : CompactTransfer) (r : ℝ) (hr : r ≠ 0) (A : Momentum → H) :
    offsetRead A 0 (dilate f r hr) =
      ∫ x, inverseKernel f.test x • A ((-(2*π)) • (r • x)) := by
  have hn : |(r ^ Module.finrank ℝ Momentum)⁻¹| ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr))
  apply (smul_right_injective H hn)
  unfold offsetRead
  dsimp only
  rw [← Measure.integral_comp_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [scaled_kernel, add_zero, smul_assoc]

theorem UniformGradient.scaled_cost (f : CompactTransfer) (r : ℝ) (hr : r ≠ 0)
    (A : Momentum → H) {M : ℝ} (hb : ∀ x, ‖A x‖ ≤ M) :
    ‖offsetRead A 0 (dilate f r hr)‖ ≤ (∫ x, ‖inverseKernel f.test x‖) * M := by
  rw [scaled_read]
  exact convolution_L1 volume _ (inverseKernel f.test).integrable (fun _ => hb _)

theorem UniformGradient.offset_add {f g h : CompactTransfer} (e : ∀ k, f.f k = g.f k + h.f k)
    {A : Momentum → H} (ha : Continuous A) {M : ℝ} (hb : ∀ x, ‖A x‖ ≤ M) :
    offsetRead A 0 f = offsetRead A 0 g + offsetRead A 0 h := by
  have hf : f.test = g.test + h.test := by ext k; exact e k
  unfold offsetRead
  rw [← integral_add (offsetRead_integrable g A 0 ha hb)
    (offsetRead_integrable h A 0 ha hb)]
  unfold inverseKernel
  rw [hf, map_add]
  apply integral_congr_ae
  filter_upwards with k
  exact add_smul _ _ _

/-- Scalar profile used in XuGap.TransferKernel, before phase conversion. -/
def UniformGradient.base : CompactTransfer where
  f k := frequencyCut k
  smooth := Complex.ofRealCLM.contDiff.comp (frequencyCut.contDiff (n := ⊤))
  compact := frequencyCut.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

def UniformGradient.low (r : ℝ) (hr : r ≠ 0) : CompactTransfer :=
  dilate base (-(2*π)⁻¹ * r) (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hr)

theorem UniformGradient.low_symbol (r : ℝ) (hr : r ≠ 0) (k : Momentum) :
    (low r hr).f k = multiplier (r • k) := by
  unfold multiplier
  rw [smul_smul]
  rfl

theorem UniformGradient.low_read (r : ℝ) (hr : r ≠ 0) (A : Spacetime → H) :
    offsetRead (A ∘ coordinates) 0 (low r hr) = unitCut.cut A r := by
  rw [low, scaled_read, LowPass.cut,
    ← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp'
       (fun x => unitCut.f x • A (r • x))]
  apply integral_congr_ae
  filter_upwards with x
  have e : -(2*π) * (-(2*π)⁻¹ * r) = r := by field_simp [Real.pi_ne_zero]
  rw [smul_smul, e, Function.comp_apply, map_smul]
  change transferKernel x • A (r • coordinates x) = kernel (coordinates x) • A (r • coordinates x)
  rw [kernel_coordinates]

/-- The particular cutoff of D1 is its own reverse. -/
theorem UniformGradient.unit_real (x : Spacetime) : conj (unitCut.f x) = unitCut.f x := by
  let y := coordinates.symm x
  change conj (inverseKernel base.test y) = inverseKernel base.test y
  simp only [inverseKernel, SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq']
  rw [← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with k
  change conj (Complex.exp _ * (frequencyCut k : ℂ)) =
    Complex.exp _ * (frequencyCut (-k) : ℂ)
  rw [map_mul, Complex.conj_ofReal, frequencyCut.neg, inner_neg_left,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp [mul_neg]

def UniformGradient.shell : CompactTransfer where
  f k := multiplier k - multiplier ((4 : ℝ) • k)
  smooth := smooth_multiplier.sub (smooth_multiplier.comp (contDiff_const.smul contDiff_id))
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 2)
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    apply hk
    dsimp only
    rw [multiplier_outside _ h.le, multiplier_outside _ (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      linarith), sub_self]

theorem UniformGradient.shell_off_origin : (0 : Momentum) ∉ tsupport shell.f := by
  apply not_mem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Metric.ball_mem_nhds (0 : Momentum) (by norm_num : (0:ℝ) < 1/4)] with k hk
  rw [Metric.mem_ball, dist_zero_right] at hk
  change multiplier k - multiplier ((4 : ℝ) • k) = 0
  rw [multiplier_plateau _ (by linarith : ‖k‖ ≤ 1), multiplier_plateau _ (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith), sub_self]

theorem UniformGradient.annulus {A : Spacetime → H} (ha : Continuous A) {M : ℝ} (hb : ∀ x, ‖A x‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    offsetRead (A ∘ coordinates) 0 (dilate shell t⁻¹ (inv_ne_zero ht.ne')) =
      unitCut.cut A (1/t) - unitCut.cut A (4/t) := by
  have h₁ : 1/t ≠ 0 := by positivity
  have h₄ : 4/t ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, ← low_read _ h₁, ← low_read _ h₄]
  symm
  apply offset_add _ (ha.comp coordinates.continuous) (fun x => hb _)
  intro k
  rw [low_symbol, low_symbol]
  change multiplier ((1/t) • k) = multiplier (t⁻¹ • k) -
    multiplier ((4 : ℝ) • t⁻¹ • k) + multiplier ((4/t) • k)
  rw [one_div, smul_smul, div_eq_mul_inv, sub_add_cancel]

end Dilations

section Powers

abbrev UniformGradient.Family (H : Type*) := ℝ → ℝ → H
def UniformGradient.scale (e : ℝ) := e^3 * Real.sqrt e
def UniformGradient.ratio (e s : ℝ) := if 0 < e*s then e*s else 1

theorem UniformGradient.ratio_pos (e s : ℝ) : 0 < ratio e s := by
  unfold ratio
  split <;> positivity

theorem UniformGradient.ratio_eq {e s : ℝ} (he : 0 < e) (hs : 0 < s) : ratio e s = e*s :=
  if_pos (mul_pos he hs)

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Uniformity in relative radius is inside the energy quantifier. -/
def UniformGradient.coarse : Submodule ℂ (Family H) where
  carrier := {a | ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
    ∀ s ∈ Ioc (0:ℝ) 1, ‖a e s‖ ≤ C * scale e * Real.sqrt s}
  zero_mem' := ⟨0,le_rfl,Eventually.of_forall (by simp)⟩
  add_mem' := by
    rintro a b ⟨C,hC,h⟩ ⟨D,hD,g⟩
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    filter_upwards [h,g] with e ha hb
    intro s hs
    exact (norm_add_le _ _).trans ((add_le_add (ha s hs) (hb s hs)).trans_eq (by ring))
  smul_mem' := by
    rintro c a ⟨C,hC,h⟩
    refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
    filter_upwards [h] with e ha
    intro s hs
    simp only [Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (ha s hs) (norm_nonneg _)).trans_eq (by ring)

/-- This submodule is used with a timelike vacuum read. There is no
uniform little-o assertion over varying relative radii. -/
def UniformGradient.strict : Submodule ℂ (Family H) where
  carrier := {a | ∀ s ∈ Ioc (0:ℝ) 1, (fun e => a e s) =o[𝓝[>] 0] scale}
  zero_mem' := fun _ _ => isLittleO_zero _ _
  add_mem' := by
    intro a b h g s hs
    exact (h s hs).add (g s hs)
  smul_mem' := by
    intro c a h s hs
    exact (h s hs).const_smul_left c

variable {H}

theorem UniformGradient.gain {a : Family H} (h : a ∈ coarse H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (0:ℝ) e,
      ‖(t : ℂ) • a e (t/e)‖ ≤ C * e^3 * t * Real.sqrt t := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with e ha (he : 0 < e)
  rintro t ⟨ht,hle⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hs : t/e ∈ Ioc (0:ℝ) 1 := ⟨div_pos ht he,(div_le_one he).mpr hle⟩
  refine (mul_le_mul_of_nonneg_left (ha _ hs) ht.le).trans_eq ?_
  rw [scale, show Real.sqrt t = Real.sqrt e * Real.sqrt (t/e) by
    rw [← Real.sqrt_mul he.le, mul_div_cancel₀ _ he.ne']]
  ring

theorem UniformGradient.strict_gain {a : Family H} (h : a ∈ strict H) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (fun e : ℝ => ((e*s : ℝ) : ℂ) • a e s) =o[𝓝[>] 0]
      (fun e : ℝ => e^4 * Real.sqrt e) := by
  change ∀ s ∈ Ioc (0:ℝ) 1, (fun e => a e s) =o[𝓝[>] 0] scale at h
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [isLittleO_iff.mp (show (fun e => a e s) =o[𝓝[>] 0] scale from h s hs) hc,
    self_mem_nhdsWithin] with e ha (he : 0 < e)
  have hs' := hs.1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_pos he hs').le,
    Real.norm_of_nonneg (by positivity)]
  rw [scale, Real.norm_of_nonneg (by positivity)] at ha
  refine (mul_le_mul (mul_le_of_le_one_right he.le hs.2) ha (norm_nonneg _) he.le).trans_eq ?_
  ring

end Powers

section Derivative

open Real
open scoped FourierTransform

def UniformGradient.axis (i : Fin 4) : Momentum := EuclideanSpace.single i 1
def UniformGradient.inverseAxis (v : Momentum) := (-(2*π))⁻¹ • v

private theorem UniformGradient.move (x v : Momentum) (t : ℝ) :
    (-(2*π)) • (x + t • inverseAxis v) = (-(2*π)) • x + t • v := by
  rw [smul_add, smul_comm _ t, inverseAxis, smul_inv_smul₀ (neg_ne_zero.mpr (by positivity))]

private theorem UniformGradient.kernel_phase (k v x : Momentum) :
    HasLineDerivAt ℝ (fun y => offsetPhase k ((-(2*π)) • y))
      ((Complex.I * (⟪v,k⟫_ℝ : ℂ)) * offsetPhase k ((-(2*π)) • x)) x (inverseAxis v) := by
  unfold HasLineDerivAt offsetPhase
  simp_rw [move, inner_add_left, real_inner_smul_left]
  have d := ((((hasDerivAt_id' (0:ℝ)).mul_const ⟪v,k⟫_ℝ).const_add
    ⟪(-(2*π)) • x,k⟫_ℝ).ofReal_comp.mul_const Complex.I).cexp
  simpa only [zero_mul, add_zero, one_mul, mul_comm Complex.I, mul_comm (Complex.exp _),
    real_inner_smul_left] using d

private theorem UniformGradient.transform (g : 𝓢(Momentum,ℂ)) (k : Momentum) :
    SchwartzMap.fourierTransformCLE ℂ g k =
      ∫ x, g x • offsetPhase k ((-(2*π)) • x) := by
  rw [SchwartzMap.fourierTransformCLE_apply, Real.fourierIntegral_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [offsetPhase, real_inner_smul_left, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, smul_eq_mul, mul_comm (g x)]
  congr 2
  push_cast
  ring

private theorem UniformGradient.neg_val (f : 𝓢(Momentum,ℂ)) (k : Momentum) : (-f) k = -f k := rfl

theorem UniformGradient.kernel_derivative (f g : CompactTransfer) (v : Momentum)
    (h : ∀ k, g.f k = f.f k * (Complex.I * (⟪v,k⟫_ℝ : ℂ))) :
    inverseKernel g.test = -SchwartzMap.pderivCLM ℂ (inverseAxis v) (inverseKernel f.test) := by
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  ext k
  let D := (Complex.I * (⟪v,k⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  let U := fun x : Momentum => offsetPhase k ((-(2*π)) • x)
  have hu : Continuous U :=
    (offsetPhase_smooth _).continuous.comp (continuous_const.smul continuous_id)
  have hb (x) : ‖U x‖ ≤ 1 := by simp [U, offsetPhase, Complex.norm_exp]
  have q := schwartz_ibp volume (inverseKernel f.test) D hu hb (kernel_phase k v)
  have e (a : CompactTransfer) : SchwartzMap.fourierTransformCLE ℂ (inverseKernel a.test) k =
      a.f k := by rw [inverseKernel, ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [e, h, map_neg, neg_val, transform]
  rw [← e f, transform, mul_comm]
  exact q

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem UniformGradient.offset_derivative (f g : CompactTransfer) (v : Momentum)
    (h : ∀ k, g.f k = f.f k * (Complex.I * (⟪v,k⟫_ℝ : ℂ)))
    {A B : Momentum → H} (ha : Continuous A) (hb : Continuous B)
    {M N : ℝ} (ba : ∀ x, ‖A x‖ ≤ M) (bb : ∀ x, ‖B x‖ ≤ N)
    (hd : ∀ x, HasLineDerivAt ℝ A (B x) x v) :
    offsetRead B 0 f = offsetRead A 0 g := by
  let U := fun x : Momentum => A ((-(2*π)) • x + 0)
  let V := fun x : Momentum => B ((-(2*π)) • x + 0)
  have du (x) : HasLineDerivAt ℝ U (V x) x (inverseAxis v) := by
    simp only [HasLineDerivAt, U, V, move, add_zero]
    exact hd _
  let d := SchwartzMap.pderivCLM ℂ (inverseAxis v) (inverseKernel f.test)
  have df (x) : HasLineDerivAt ℝ (⇑(inverseKernel f.test)) (d x) x (inverseAxis v) := by
    unfold d
    rw [SchwartzMap.pderivCLM_apply]
    exact (inverseKernel f.test).differentiableAt.hasFDerivAt.hasLineDerivAt _
  have hi := smear_integrable volume d
    (show Continuous U from ha.comp ((continuous_const.smul continuous_id).add continuous_const))
    (fun _ => ba _)
  have hi' := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) hi (offsetRead_integrable f B 0 hb bb)
    (offsetRead_integrable f A 0 ha ba) df du
  unfold offsetRead
  rw [kernel_derivative f g v h]
  have en (a : ℂ) (b : H) : (-a) • b = -(a • b) := neg_smul a b
  simp_rw [neg_val, en, integral_neg]
  exact hi'

end Derivative

section Realizations

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An unfiltered translated read. In the operator case this is simply
Translations.orbit applied to the compression. -/
structure UniformGradient.Orbit (V H : Type*) [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  tr : ℝ → V →ₗ[ℂ] (Spacetime → H)
  cont : ∀ e v, Continuous (tr e v)
  bounded : ∀ e v, ∃ M, ∀ x, ‖tr e v x‖ ≤ M

def UniformGradient.Orbit.raw (T : Orbit V H) (e : ℝ) (v : V) := (T.tr e v) ∘ coordinates

theorem UniformGradient.Orbit.raw_cont (T : Orbit V H) (e : ℝ) (v : V) : Continuous (T.raw e v) :=
  (T.cont e v).comp coordinates.continuous

theorem UniformGradient.Orbit.raw_bound (T : Orbit V H) (e : ℝ) (v : V) : ∃ M, ∀ x, ‖T.raw e v x‖ ≤ M := by
  obtain ⟨M,b⟩ := T.bounded e v
  exact ⟨M, fun _ => b _⟩

def UniformGradient.Orbit.read (T : Orbit V H) (e : ℝ) (f : CompactTransfer) : V →ₗ[ℂ] H where
  toFun v := offsetRead (T.raw e v) 0 f
  map_add' v w := by
    obtain ⟨_,a⟩ := T.raw_bound e v
    obtain ⟨_,b⟩ := T.raw_bound e w
    unfold offsetRead
    rw [← integral_add (offsetRead_integrable f _ _ (T.raw_cont e v) a)
      (offsetRead_integrable f _ _ (T.raw_cont e w) b)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Orbit.raw, Function.comp_apply, map_add, Pi.add_apply, smul_add]
  map_smul' c v := by
    simp only [offsetRead, Orbit.raw, Function.comp_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply]
    simp_rw [smul_comm _ c]
    exact integral_smul _ _

theorem UniformGradient.Orbit.add_test (T : Orbit V H) (e : ℝ) {f g h : CompactTransfer}
    (a : ∀ k, f.f k = g.f k + h.f k) (v : V) :
    T.read e f v = T.read e g v + T.read e h v := by
  obtain ⟨_,b⟩ := T.raw_bound e v
  exact offset_add a (T.raw_cont e v) b

theorem UniformGradient.Orbit.smul_test (T : Orbit V H) (e : ℝ) {f g : CompactTransfer} (c : ℂ)
    (a : ∀ k, f.f k = c * g.f k) (v : V) : T.read e f v = c • T.read e g v := by
  have hf : f.test = c • g.test := by ext k; exact a k
  change offsetRead _ _ _ = c • offsetRead _ _ _
  unfold offsetRead inverseKernel
  rw [hf, map_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  exact smul_assoc c (inverseKernel g.test x) (T.raw e v ((-(2*Real.pi)) • x + 0))

def UniformGradient.atScale (f : CompactTransfer) (e s : ℝ) :=
  dilate f (ratio e s)⁻¹ (inv_ne_zero (ratio_pos e s).ne')

def UniformGradient.Orbit.shellRead (T : Orbit V H) (f : CompactTransfer) : V →ₗ[ℂ] Family H where
  toFun v e s := T.read e (atScale f e s) v
  map_add' v w := by funext e s; exact map_add _ v w
  map_smul' c v := by funext e s; exact map_smul _ c v

/-- The primitive is linear in the spinor and in the normalized test.
It can vary freely with the circle, energy and radius. -/
structure UniformGradient.Primitive (W : Type*) [AddCommGroup W] [Module ℂ W] where
  apply : Momentum → CompactTransfer → Z →ₗ[ℂ] W
  add : ∀ w (f g h : CompactTransfer), (∀ k, f.f k = g.f k + h.f k) →
    apply w f = apply w g + apply w h
  smul : ∀ w (f g : CompactTransfer) (c : ℂ), (∀ k, f.f k = c * g.f k) →
    apply w f = c • apply w g

def UniformGradient.Primitive.gradient (P : Primitive W) (w : Momentum) (f : CompactTransfer) : Tri W :=
  LinearMap.mk₂ ℂ (fun u z => P.apply w (diff f u z))
    (by intro u v z; apply P.add; intro k; simp [symbol, diff]; ring)
    (by intro c u z; apply P.smul; intro k; simp [symbol, diff]; ring)
    (by intro u z v; apply P.add; intro k; simp [symbol, diff]; ring)
    (by intro c u z; apply P.smul; intro k; simp [symbol, diff]; ring)

/-- Postcompose a trilinear map in all three slots. -/
def UniformGradient.post (A : Tri V) (L : V →ₗ[ℂ] W) : Tri W :=
  A.compr₂ (LinearMap.llcomp ℂ Z V W L)

def UniformGradient.data (T : Orbit V H) (A : Tri V) (P : Primitive (Family H)) : Reads (Family H) where
  field f := post A (T.shellRead f)
  add f g h ha u z := by
    funext e s
    exact T.add_test e (f := atScale f e s) (g := atScale g e s) (h := atScale h e s)
      (fun _ => ha _) (A u z z)
  prim := P.apply
  grad := P.gradient
  test := by intros; rfl

/-- Actual residual to which C6 applies, before any curl. -/
def UniformGradient.error (T : Orbit V H) (A : Tri V) (P : Primitive (Family H)) (w : Momentum)
    (z : Z) (f : CompactTransfer) (e s : ℝ) :=
  offsetRead (T.raw e (diag A z)) 0 (atScale f e s) - P.apply w (diff f (bar z) z) z e s

def UniformGradient.Retained (x y : Z) (c : ℂ) (z : Z) : Prop :=
  z = x ∨ z = y ∨ z = x + c • y ∨ z = x - c • y

def UniformGradient.Four (T : Orbit V H) (A : Tri V) (P : Primitive (Family H)) (B : Submodule ℂ (Family H))
    (F : Frame) {c : ℂ} (m : Meridian F.x F.y c) : Prop :=
  ∀ (f : CompactTransfer), tsupport f.f ⊆ F.patch → ∀ z, Retained F.x F.y c z →
    error T A P m.w z f ∈ B

theorem UniformGradient.Four.samples {T : Orbit V H} {A : Tri V} {P : Primitive (Family H)}
    {B : Submodule ℂ (Family H)} {F : Frame} {c : ℂ} {m : Meridian F.x F.y c}
    (h : Four T A P B F m) : OnCircle (data T A P) B m F.patch := by
  intro f hf
  exact ⟨h f hf _ (Or.inl rfl), h f hf _ (Or.inr (Or.inl rfl)),
    h f hf _ (Or.inr (Or.inr (Or.inl rfl))), h f hf _ (Or.inr (Or.inr (Or.inr rfl)))⟩

end Realizations

section Pauli

variable {V H G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {D : Submodule ℂ G} {S : Superalgebra D} {τ : Type*}
  (M : PointMultiplet S V τ)

abbrev UniformGradient.Spin := Fin 2

def UniformGradient.lin (f : Spin → V) : Z →ₗ[ℂ] V where
  toFun z := z.1 • f 0 + z.2 • f 1
  map_add' x y := by simp [add_smul]; module
  map_smul' c z := by simp [smul_add, smul_smul]

/-- The two dotted slots are the varying charge and the current index. -/
def UniformGradient.odd : Tri V :=
  lin fun a => lin fun b => lin fun c => (-1 / (2*M.cX)) • M.bar b (M.J a c)

def UniformGradient.pz (z : Z) (i : Spin) := z.1 • M.deriv i 0 + z.2 • M.deriv i 1

/-- The expression `D1.descended`, retaining the factor c₁. -/
def UniformGradient.descended (z : Z) :=
  (-1 / (2 * M.cX)) •
    (pz M z 1 ((z.1 • M.bar 0 + z.2 • M.bar 1) (z.1 • M.J 0 0 + z.2 • M.J 0 1)) -
     pz M z 0 ((z.1 • M.bar 0 + z.2 • M.bar 1) (z.1 • M.J 1 0 + z.2 • M.J 1 1)))

theorem UniformGradient.descended_eq (z : Z) :
    descended M z = pz M z 1 (odd M north z z) - pz M z 0 (odd M south z z) := by
  simp [descended, odd, north, south, lin, map_add, map_smul]
  module

theorem UniformGradient.north_field (f : τ) : M.smear f true (descended M north) = (M.fz f).curl := by
  simp [descended, north, pz, M.hd, M.hbar, M.hJ, FZ.curl, FZ.a, FZ.c₁, M.common, smul_sub]

def UniformGradient.partialD (i : Fin 4) (v : V) :=
  if i = 0 then (1/2:ℂ) • (M.deriv 0 0 v + M.deriv 1 1 v)
  else if i = 1 then (1/2:ℂ) • (M.deriv 0 1 v + M.deriv 1 0 v)
  else if i = 2 then (Complex.I/2) • (M.deriv 0 1 v - M.deriv 1 0 v)
  else (1/2:ℂ) • (M.deriv 0 0 v - M.deriv 1 1 v)

def UniformGradient.Covariant (T : Orbit V H) :=
  ∀ e i v x, HasLineDerivAt ℝ (T.tr e v) (T.tr e (partialD M i v) x) x (coordinates (axis i))

def UniformGradient.coordTest (f : CompactTransfer) (i : Fin 4) : CompactTransfer where
  f k := f.f k * (Complex.I * k i)
  smooth := f.smooth.mul (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff))
  compact := f.compact.mul_right

variable {M} {T : Orbit V H}

theorem UniformGradient.Covariant.coord (h : Covariant M T) (f : CompactTransfer) (e : ℝ) (i : Fin 4) (v : V) :
    T.read e f (partialD M i v) = T.read e (coordTest f i) v := by
  obtain ⟨_,a⟩ := T.raw_bound e v
  obtain ⟨_,b⟩ := T.raw_bound e (partialD M i v)
  refine offset_derivative f _ (axis i) ?_ (T.raw_cont e v)
    (T.raw_cont e (partialD M i v)) a b ?_
  · intro k
    simp [coordTest, axis, EuclideanSpace.inner_single_left]
  · intro x
    simp only [HasLineDerivAt, Orbit.raw, Function.comp_apply, map_add, map_smul]
    exact h _ _ _ _

def UniformGradient.testLin (a b : ℂ) (f g : CompactTransfer) : CompactTransfer where
  f k := a * f.f k + b * g.f k
  smooth := (contDiff_const.mul f.smooth).add (contDiff_const.mul g.smooth)
  compact := (f.compact.mul_left).add (g.compact.mul_left)

private def UniformGradient.times (a : ℂ) (f : CompactTransfer) : CompactTransfer where
  f k := a * f.f k
  smooth := contDiff_const.mul f.smooth
  compact := f.compact.mul_left

theorem UniformGradient.Orbit.linear_test (T : Orbit V H) (e : ℝ) (a b : ℂ) (f g : CompactTransfer) (v : V) :
    T.read e (testLin a b f g) v = a • T.read e f v + b • T.read e g v := by
  rw [T.add_test e (g := times a f) (h := times b g) (fun _ => rfl),
      T.smul_test e (f := times a f) (g := f) a (fun _ => rfl), T.smul_test e (f := times b g) (g := g) b (fun _ => rfl)]

def UniformGradient.pole (a : Spin) := if a = 0 then north else south

def UniformGradient.spinTest (f : CompactTransfer) (a b : Spin) :=
  if a = b then testLin 1 (if a = 0 then 1 else -1) (coordTest f 0) (coordTest f 3)
  else testLin 1 (if a = 0 then -Complex.I else Complex.I) (coordTest f 1) (coordTest f 2)

private theorem UniformGradient.two (i : Spin) : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i

theorem UniformGradient.Covariant.spin (h : Covariant M T) (f : CompactTransfer) (e : ℝ) (a b : Spin) (v : V) :
    T.read e f (M.deriv a b v) = T.read e (spinTest f a b) v := by
  have i2 : Complex.I * (Complex.I / 2) = -(1/2 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [spinTest, T.linear_test, ← h.coord, partialD, smul_smul, i2] <;> module

theorem UniformGradient.Covariant.polar (h : Covariant M T) (f : CompactTransfer) (e : ℝ)
    (i : Spin) (z : Z) (v : V) :
    T.read e f (pz M z i v) = T.read e (diff f (pole i) z) v := by
  have a : diff f (pole i) z = testLin z.1 z.2 (spinTest f i 0) (spinTest f i 1) := by
    apply test_ext
    intro k
    rcases two i with rfl | rfl <;>
      simp [diff, symbol, pole, north, south, testLin, coordTest, spinTest] <;> ring
  rw [a, T.linear_test, pz, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_add, map_smul, map_smul, h.spin, h.spin]

theorem UniformGradient.Covariant.radius (h : Covariant M T) (f : CompactTransfer) (e s : ℝ)
    (i : Spin) (z : Z) (v : V) :
    T.shellRead f (pz M z i v) e s =
      (ratio e s : ℂ) • T.shellRead (diff f (pole i) z) v e s := by
  change T.read e (atScale f e s) _ = (ratio e s : ℂ) • T.read e (atScale (diff f (pole i) z) e s) v
  rw [h.polar]
  apply T.smul_test
  intro k
  let r := ratio e s
  change f.f (r⁻¹ • k) * (Complex.I * symbol (pole i) z k) =
    (r:ℂ) * (f.f (r⁻¹ • k) * (Complex.I * symbol (pole i) z (r⁻¹ • k)))
  rw [symbol_scale, Complex.ofReal_inv]
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ratio_pos _ _).ne'
  field_simp

theorem UniformGradient.Covariant.curl (h : Covariant M T) (P : Primitive (Family H)) (f : CompactTransfer)
    (z : Z) (e s : ℝ) :
    T.shellRead f (descended M z) e s =
      (ratio e s : ℂ) • (data T (odd M) P).curl f z e s := by
  rw [descended_eq, map_sub, Pi.sub_apply, Pi.sub_apply, h.radius, h.radius, ← smul_sub]
  rfl

end Pauli

section Inputs

/-- A fixed cutoff extends division to all physical tests. On any fixed
normalized compact support it equals one for all sufficiently small e. -/
def UniformGradient.clip (g : CompactTransfer) : CompactTransfer where
  f k := g.f k * multiplier ((2 : ℝ) • k)
  smooth := g.smooth.mul (smooth_multiplier.comp (contDiff_const.smul contDiff_id))
  compact := g.compact.mul_right

theorem UniformGradient.clip_support (g : CompactTransfer) : tsupport (clip g).f ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  apply hk
  change g.f k * multiplier ((2:ℝ) • k) = 0
  rw [multiplier_outside _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                               linarith), mul_zero]

theorem UniformGradient.clip_eventually (f : CompactTransfer) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (0:ℝ) 1, clip (atScale f e s) = atScale f e s := by
  obtain ⟨M,hM⟩ := f.compact.isBounded.exists_norm_le
  have hp : 0 < |M| + 1 := by positivity
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0:ℝ) < 1 / (2*(|M|+1)))] with e he
  intro s hs
  apply test_ext
  intro k
  by_cases hk : (atScale f e s).f k = 0
  · simp [clip, hk]
  have h := hM ((ratio e s)⁻¹ • k) (subset_closure (s := Function.support f.f) hk)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (ratio_pos _ _).le,
      inv_mul_le_iff₀ (ratio_pos e s), ratio_eq he.1 hs.1] at h
  have b := (le_div_iff₀ (show 0 < 2*(|M|+1) by positivity)).mp he.2
  have h' := h.trans (mul_le_mul_of_nonneg_left ((le_abs_self M).trans
    (le_add_of_nonneg_right zero_le_one)) (mul_pos he.1 hs.1).le)
  have d := h'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.1.le hs.2) hp.le)
  change (atScale f e s).f k * multiplier ((2 : ℝ) • k) = _
  rw [multiplier_plateau _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                               linarith), mul_one]

/-- These are the same root prescriptions as in CompactTransfer.divide,
including equality as a test and support containment. -/
structure UniformGradient.Inverse (v : ℂ) (w : Momentum) (g d : CompactTransfer) : Prop where
  support : tsupport d.f ⊆ tsupport g.f
  formula : ∀ k, d.f k = g.f k * (rootFactor v ⟪k,w⟫_ℝ)⁻¹
  root : d.root v w = g

theorem UniformGradient.inverse_exists {v : ℂ} (hv : v ≠ 0) (w : Momentum) (hw : ‖w‖ ≤ 1)
    (g : CompactTransfer) : ∃ d : CompactTransfer, Inverse v w (clip g) d := by
  have p (k) (hk : k ∈ tsupport (clip g).f) : |⟪k,w⟫_ℝ| ≤ 1 := by
    have m := clip_support g hk
    rw [Metric.mem_closedBall, dist_zero_right] at m
    exact (abs_real_inner_le_norm k w).trans ((mul_le_of_le_one_right (norm_nonneg k) hw).trans m)
  obtain ⟨d,a,b,c⟩ := (clip g).divide hv w p
  exact ⟨d,a,b,c⟩

/-- Uniform extension for the unit spatial offsets used here. -/
def UniformGradient.undo {v : ℂ} (hv : v ≠ 0) (w : Momentum) (f : CompactTransfer) :=
  if hw : ‖w‖ ≤ 1 then (inverse_exists hv w hw f).choose else f

theorem UniformGradient.undo_spec {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) : Inverse v w (clip f) (undo hv w f) := by
  rw [undo, dif_pos hw]
  exact (inverse_exists hv w hw f).choose_spec

theorem UniformGradient.undo_eventually {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ = 1)
    (f : CompactTransfer) : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (0:ℝ) 1,
      Inverse v w (atScale f e s) (undo hv w (atScale f e s)) := by
  filter_upwards [clip_eventually f] with e he
  intro s hs
  simpa only [he s hs] using undo_spec hv hw.le (atScale f e s)

theorem UniformGradient.undo_diff {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) (u z : Z) (e s : ℝ) (k : Momentum) :
    (diff (undo hv w (atScale f e s)) u z).f k =
      (ratio e s : ℂ) * (undo hv w (atScale (diff f u z) e s)).f k := by
  simp only [diff, (undo_spec hv hw _).formula, clip, atScale, dilate, symbol_scale,
    Complex.ofReal_inv]
  have hn : (ratio e s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ratio_pos _ _).ne'
  field_simp
  rw [mul_div_mul_left _ _ hn]
  ring

variable {V E H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {v : ℂ}

/-- A common primitive before testing. In C6 take L = K + G.integrated.
Neither L nor the underlying orbit has a uniform norm hypothesis. -/
def UniformGradient.fromCircle (hv : v ≠ 0) (U : Orbit E H) (L : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E) :
    Primitive (Family H) where
  apply w f :=
    { toFun := fun z e s => (ratio e s : ℂ) •
        U.read e (undo hv w (atScale f e s)) (L w e s z)
      map_add' := by intros; funext e s; simp [smul_add]
      map_smul' := by
        intro c x
        funext e s
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_comm _ c] }
  add w f g h a := by
    apply LinearMap.ext
    intro z
    funext e s
    change (ratio e s : ℂ) • U.read e (undo hv w (atScale f e s)) (L w e s z) =
      (ratio e s : ℂ) • U.read e (undo hv w (atScale g e s)) (L w e s z) +
      (ratio e s : ℂ) • U.read e (undo hv w (atScale h e s)) (L w e s z)
    rw [← smul_add]
    congr 1
    apply U.add_test
    intro k
    by_cases hw : ‖w‖ ≤ 1
    · simp only [(undo_spec hv hw _).formula, clip, atScale, dilate, a, add_mul]
    · simp only [undo, dif_neg hw, atScale, dilate, a]
  smul w f g c a := by
    apply LinearMap.ext
    intro z
    funext e s
    change (ratio e s : ℂ) • U.read e (undo hv w (atScale f e s)) (L w e s z) =
      c • (ratio e s : ℂ) • U.read e (undo hv w (atScale g e s)) (L w e s z)
    rw [smul_comm c (ratio e s : ℂ)]
    congr 1
    apply U.smul_test
    intro k
    by_cases hw : ‖w‖ ≤ 1
    · simp only [(undo_spec hv hw _).formula, clip, atScale, dilate, a, mul_assoc]
    · simp only [undo, dif_neg hw, atScale, dilate, a]

/-- Identification with the C6 left side. The outgoing map on L z
is the derivative tested on d, the inverse-root test. -/
theorem UniformGradient.circle_error (hv : v ≠ 0) (T : Orbit V H) (A : Tri V) (U : Orbit E H)
    (L : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E) (w : Momentum) (hw : ‖w‖ = 1)
    (z : Z) (f : CompactTransfer) (e s : ℝ) :
    error T A (fromCircle hv U L) w z f e s =
    offsetRead (T.raw e (diag A z)) 0 (atScale f e s) -
      U.read e (diff (undo hv w (atScale f e s)) (bar z) z) (L w e s z) := by
  unfold error
  rw [U.smul_test e (f := diff (undo hv w (atScale f e s)) (bar z) z)
    (g := undo hv w (atScale (diff f (bar z) z) e s)) _ (undo_diff hv hw.le f (bar z) z e s)]
  rfl

end Inputs

section Output

variable {V H G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Submodule ℂ G}
  {S : Superalgebra D} {τ : Type*} {M : PointMultiplet S V τ} {T : Orbit V H}
  {P : Primitive (Family H)}

def UniformGradient.reverse : LowPass where
  f x := conj (unitCut.f x)
  cont := unitCut.cont.star
  integrable := by simp_rw [unit_real]; exact unitCut.integrable
  mass := by simp_rw [unit_real]; exact unitCut.mass
  first := by simp_rw [unit_real]; exact unitCut.first

theorem UniformGradient.reverse_eq : reverse = unitCut := by
  have h : (fun x => conj (unitCut.f x)) = unitCut.f := funext unit_real
  unfold reverse
  congr

def UniformGradient.delta (T : Orbit V H) (p : LowPass) (v : V) (e t : ℝ) :=
  p.cut (T.tr e v) (1/t) - p.cut (T.tr e v) (4/t)

theorem UniformGradient.shell_eq (T : Orbit V H) (v : V) {e s : ℝ} (he : 0 < e) (hs : 0 < s) :
    T.shellRead shell v e s = delta T unitCut v e (e*s) := by
  obtain ⟨_,b⟩ := T.bounded e v
  change offsetRead (T.tr e v ∘ coordinates) 0 (atScale shell e s) = _
  unfold atScale
  simp only [ratio_eq he hs]
  exact annulus (T.cont e v) b (mul_pos he hs)

def UniformGradient.Covered (L : Finset Chart) := tsupport shell.f ⊆ ⋃ c ∈ L, c.core

theorem UniformGradient.finite_atlas : ∃ L : Finset Chart, Covered L :=
  atlas _ shell.compact shell_off_origin

def UniformGradient.Input (L : Finset Chart) (T : Orbit V H) (M : PointMultiplet S V τ)
    (P : Primitive (Family H)) (B : Submodule ℂ (Family H)) : Prop :=
  ∀ c ∈ L, Four T (odd M) P B c.frame c.frame.realLine ∧
    Four T (odd M) P B c.frame c.frame.imagLine

theorem UniformGradient.eliminate {L : Finset Chart} (hc : Covered L) {B : Submodule ℂ (Family H)}
    (h : Input L T M P B) (z : Z) : (data T (odd M) P).curl shell z ∈ B :=
  glue _ _ L (fun c h' => ⟨(h c h').1.samples,(h c h').2.samples⟩) _ hc z

theorem UniformGradient.one_bound (cov : Covariant M T) (z : Z)
    (h : (data T (odd M) P).curl shell z ∈ coarse H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (0:ℝ) e,
      ‖delta T unitCut (descended M z) e t‖ ≤ C * e^3 * t * Real.sqrt t := by
  obtain ⟨C,hC,g⟩ := gain h
  refine ⟨C,hC,?_⟩
  filter_upwards [g,self_mem_nhdsWithin] with e ha (he : 0 < e)
  intro t ht
  have hs := div_pos ht.1 he
  have hh := (shell_eq T (descended M z) he hs).symm.trans (cov.curl P shell z e (t/e))
  rw [ratio_eq he hs, mul_div_cancel₀ _ he.ne'] at hh
  rw [hh]
  exact ha t ht

def UniformGradient.sampled (z : Z) := z = north ∨ z = south ∨ z = (1,1) ∨ z = (1,-1)

/-- These are precisely the four polarizations and two low passes in D1.
The common constant precedes the energy threshold and the shell radius. -/
def UniformGradient.AllRadii (T : Orbit V H) (M : PointMultiplet S V τ) (C e : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) e, ∀ z, sampled z →
    ‖delta T unitCut (descended M z) e t‖ ≤ C * e^3 * t * Real.sqrt t ∧
    ‖delta T reverse (descended M z) e t‖ ≤ C * e^3 * t * Real.sqrt t

private theorem UniformGradient.combine_shells (cov : Covariant M T)
    (h : ∀ z, sampled z → (data T (odd M) P).curl shell z ∈ coarse H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, AllRadii T M C e := by
  obtain ⟨a,ha,A⟩ := one_bound (P := P) cov north (h north (Or.inl rfl))
  obtain ⟨b,hb,B⟩ := one_bound (P := P) cov south (h south (Or.inr (Or.inl rfl)))
  obtain ⟨c,hc',C⟩ := one_bound (P := P) cov (1,1) (h (1,1) (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨d,hd,D'⟩ := one_bound (P := P) cov (1,-1) (h (1,-1) (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨a+b+c+d,by positivity,?_⟩
  filter_upwards [A,B,C,D',self_mem_nhdsWithin] with e p q r u (he : 0 < e)
  intro t ht z hz
  have hpos := ht.1
  have bigger (j : ℝ) (hj : j ≤ a+b+c+d) (v : Z)
      (h' : ‖delta T unitCut (descended M v) e t‖ ≤ j * e^3 * t * Real.sqrt t) :
      ‖delta T unitCut (descended M v) e t‖ ≤ (a+b+c+d) * e^3 * t * Real.sqrt t :=
    h'.trans (by gcongr)
  rw [reverse_eq, and_self]
  rcases hz with rfl|rfl|rfl|rfl
  · exact bigger a (by linarith) _ (p t ht)
  · exact bigger b (by linarith) _ (q t ht)
  · exact bigger c (by linarith) _ (r t ht)
  · exact bigger d (by linarith) _ (u t ht)

theorem UniformGradient.uniform_gradient {L : Finset Chart} (hc : Covered L) (cov : Covariant M T)
    (h : Input L T M P (coarse H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, AllRadii T M C e :=
  combine_shells cov (P := P) (fun z _ => eliminate hc h z)

theorem UniformGradient.timelike {L : Finset Chart} (hc : Covered L) (cov : Covariant M T)
    (h : Input L T M P (strict H)) (z : Z) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (fun e => delta T unitCut (descended M z) e (e*s)) =o[𝓝[>] 0]
      (fun e : ℝ => e^4 * Real.sqrt e) := by
  refine (strict_gain (eliminate hc h z) hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  rw [← shell_eq T _ he hs.1, cov.curl P, ratio_eq he hs.1]

end Output

section Zero

variable {V H G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Submodule ℂ G}
  {S : Superalgebra D} {τ : Type*} {M : PointMultiplet S V τ} {T : Orbit V H}

/-- Each physical derivative is already a divergence on the compressed
orbit. The constants in this lemma may depend arbitrarily on energy. -/
theorem UniformGradient.zero_coordinate (cov : Covariant M T) (e : ℝ) (i : Fin 4) (v : V)
    {R : ℕ → ℝ} (hr : ∀ m, 0 < R m) (ht : Tendsto R atTop atTop) :
    Tendsto (fun m => unitCut.cut (T.tr e (partialD M i v)) (R m)) atTop (𝓝 0) := by
  obtain ⟨df,hf,d⟩ := kernel_direction (coordinates (axis i))
  obtain ⟨K,b⟩ := T.bounded e v
  let a : DirectionalTerm unitCut H :=
    ⟨coordinates (axis i), df,hf,d,T.tr e v,T.tr e (partialD M i v), T.cont e v,
      T.cont e _,K,b,T.bounded e _,cov e i v⟩
  exact derivative_vanishes a hr ht

/-- Physical zero transfer, separate from nonzero null transfer. -/
theorem UniformGradient.zero_transfer (cov : Covariant M T) (e : ℝ) (z : Z)
    {R : ℕ → ℝ} (hr : ∀ m, 0 < R m) (ht : Tendsto R atTop atTop) :
    Tendsto (fun m => unitCut.cut (T.tr e (descended M z)) (R m)) atTop (𝓝 0) := by
  let L (m : ℕ) := T.read e (low (R m) (hr m).ne')
  have hl (v : V) (m : ℕ) : L m v = unitCut.cut (T.tr e v) (R m) :=
    low_read (R m) (hr m).ne' _
  let N : Submodule ℂ V :=
    { carrier := {v | Tendsto (fun m => L m v) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun m => L m x) atTop (𝓝 0) at hx
        change Tendsto (fun m => L m y) atTop (𝓝 0) at hy
        simpa only [map_add, add_zero, Set.mem_setOf_eq] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun m => L m x) atTop (𝓝 0) at hx
        simpa only [map_smul, smul_zero, Set.mem_setOf_eq] using hx.const_smul c }
  have pv (i) (v : V) : partialD M i v ∈ N := by
    change Tendsto (fun m => L m _) atTop (𝓝 0)
    simp_rw [hl]
    exact zero_coordinate cov e i v hr ht
  have sv (a b : Spin) (v : V) : M.deriv a b v ∈ N := by
    have h : Complex.I * (Complex.I / 2) = -(1/2 : ℂ) := by
      rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl
    · convert N.add_mem (pv 0 v) (pv 3 v) using 1
      simp [partialD]
      module
    · convert N.sub_mem (pv 1 v) (N.smul_mem Complex.I (pv 2 v)) using 1
      simp [partialD, smul_smul, h]
      module
    · convert N.add_mem (pv 1 v) (N.smul_mem Complex.I (pv 2 v)) using 1
      simp [partialD, smul_smul, h]
      module
    · convert N.sub_mem (pv 0 v) (pv 3 v) using 1
      simp [partialD]
      module
  have dv (i) (v : V) : pz M z i v ∈ N := N.add_mem (N.smul_mem _ (sv i 0 v))
    (N.smul_mem _ (sv i 1 v))
  have w : descended M z ∈ N := by
    rw [descended_eq]
    exact N.sub_mem (dv _ _) (dv _ _)
  change Tendsto (fun m => L m (descended M z)) atTop (𝓝 0) at w
  simpa only [hl] using w

end Zero

section Blocks

variable {V G : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Submodule ℂ G}
  {S : Superalgebra D} {τ : Type*} {M : PointMultiplet S V τ}

abbrev UniformGradient.Op (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] := G →L[ℂ] G

def UniformGradient.blocks (t : ℝ → Translations G) (r : ℝ → V →ₗ[ℂ] Op G) : Orbit V (Op G) where
  tr e :=
    { toFun := fun v => (t e).orbit (r e v)
      map_add' := by
        intro u v
        funext x
        simp only [Translations.orbit, map_add, mul_add, add_mul, Pi.add_apply]
      map_smul' := by
        intro c u
        funext x
        simp only [Translations.orbit, map_smul, mul_smul_comm, smul_mul_assoc,
          Pi.smul_apply, RingHom.id_apply] }
  cont e v := ((t e).differentiable (r e v)).continuous
  bounded e v := ⟨_,(t e).bound (r e v)⟩

theorem UniformGradient.axis_eq (i : Fin 4) :
    coordinates (axis i) = fun j => if i = j then 1 else 0 := by
  funext j
  change EuclideanSpace.single i (1:ℝ) j = _
  simp [EuclideanSpace.single_apply, eq_comm]

theorem UniformGradient.block_covariant {t : ℝ → Translations G} {r : ℝ → V →ₗ[ℂ] Op G}
    (h : ∀ e i v, HasLineDerivAt ℝ ((t e).orbit (r e v))
      (r e (partialD M i v)) 0 (fun j => if i = j then 1 else 0)) :
    Covariant M (blocks t r) := by
  intro e i v x
  rw [axis_eq]
  exact (t e).direction (h e i v) x

/-- Direct D1 dyadic form, with either orientation of its kernel. -/
theorem UniformGradient.shell_input {t : ℝ → Translations G} {r : ℝ → V →ₗ[ℂ] Op G}
    {C e : ℝ} (he : 0 < e) (h : AllRadii (blocks t r) M C e) (m : ℕ)
    (p : LowPass) (hp : p = unitCut ∨ p = reverse) (z : Z) (hz : sampled z) :
    let a := (t e).orbit (r e (descended M z))
    let q := e / 2^(2*m)
    ‖p.cut a (shellRadius e m) - p.cut a (shellRadius e (m+1))‖ ≤
      C * e^3 * q * Real.sqrt q := by
  have hl : 1 ≤ (2:ℝ)^(2*m) := one_le_pow₀ (by norm_num)
  have hq : e / 2^(2*m) ∈ Ioc (0:ℝ) e := ⟨by positivity,div_le_self he.le hl⟩
  have a : 1 / (e / 2^(2*m)) = shellRadius e m := by
    rw [div_div_eq_mul_div, one_mul, shellRadius]
  have b : 4 / (e / 2^(2*m)) = shellRadius e (m+1) := by
    rw [div_div_eq_mul_div, shellRadius, Nat.mul_add, Nat.mul_one, pow_add]
    ring
  have q := h _ hq z hz
  unfold delta at q
  rw [a,b] at q
  rcases hp with rfl|rfl
  · exact q.1
  · exact q.2

end Blocks

section Rays

variable {O E : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exactly the common linear expression in Displace.Terms.Circle.gradient. -/
def UniformGradient.integrated (K : Z →ₗ[ℂ] E) (G : RayGradient O E Z) (N : Z → ℝ → E)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1)
    (lim : ∀ z, RayLimit (Real.log e⁻¹) (fun j t => G.word j t z) (N z)) : Z →ₗ[ℂ] E :=
  K + G.integrated N (Real.log_nonneg ((one_le_inv₀ he.1).mpr he.2)) lim

theorem UniformGradient.integrated_matches (K : Z →ₗ[ℂ] E) (G : RayGradient O E Z) (N : Z → ℝ → E)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1)
    (lim : ∀ z, RayLimit (Real.log e⁻¹) (fun j t => G.word j t z) (N z))
    {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {p q : E →L[ℂ] Y} {v : ℂ}
    (A : MotionLimit O V v p q (Real.log e⁻¹)) (z : Z) (h : G.Realizes A z) :
    integrated K G N he lim z = K z + ∫ t in (0:ℝ)..Real.log e⁻¹, A.N t := by
  unfold integrated
  rw [LinearMap.add_apply, G.matches _ N lim A z h]

end Rays

section NullRays

/-- Future null Pauli vector of a retained spinor, in unnormalized units. -/
def UniformGradient.direction (z : Z) : Spacetime := fun i => (ray z (axis i)).re

theorem UniformGradient.null_direction (z : Z) :
    direction z 0 ^ 2 = direction z 1 ^ 2 + direction z 2 ^ 2 + direction z 3 ^ 2 := by
  simp [direction, ray, axis, symbol, bar, EuclideanSpace.single_apply]
  ring

theorem UniformGradient.future {z : Z} (h : z ≠ 0) : 0 < direction z 0 := by
  have p : 0 < Complex.normSq z.1 + Complex.normSq z.2 := by
    have a := Complex.normSq_nonneg z.1
    have b := Complex.normSq_nonneg z.2
    by_contra! e
    exact h (Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
      (Complex.normSq_eq_zero.mp (by linarith)))
  have d : direction z 0 = Complex.normSq z.1 + Complex.normSq z.2 := by
    simp [direction, ray, axis, symbol, bar, EuclideanSpace.single_apply, Complex.normSq_apply]
  rwa [d]

theorem UniformGradient.real_pairing (z : Z) (k : Momentum) :
    ray z k = ((∑ i, direction z i * k i : ℝ) : ℂ) := by
  rw [← ray_real]
  congr 1
  simp [direction, ray, symbol, bar, axis, EuclideanSpace.single_apply, Fin.sum_univ_succ]
  ring

theorem UniformGradient.Meridian.orthogonal {x y : Z} {c : ℂ} (m : Meridian x y c)
    {z : Z} (hz : Retained x y c z) : (∑ i, direction z i * m.w i) = 0 := by
  have he : ray z m.w = 0 := by
    rcases hz with rfl|rfl|rfl|rfl
    · exact m.first
    · exact m.last
    · exact m.plus
    · exact m.minus
  rwa [real_pairing, Complex.ofReal_eq_zero] at he

theorem UniformGradient.Frame.admissible (F : Frame) {k : Momentum} (hk : k ∈ F.patch)
    {c : ℂ} (hc : c = 1 ∨ c = Complex.I) {z : Z} (hz : Retained F.x F.y c z) :
    0 < direction z 0 ∧ ray z k ≠ 0 := by
  have h : ray z k ≠ 0 := by
    rcases hz with rfl|rfl|rfl|rfl
    · exact hk.1
    · exact hk.2.1
    · rcases hc with rfl|rfl
      · rw [one_smul]; exact hk.2.2.1
      · exact hk.2.2.2.2.1
    · rcases hc with rfl|rfl
      · rw [one_smul]; exact hk.2.2.2.1
      · exact hk.2.2.2.2.2
  exact ⟨future (by intro e; apply h; simp [e, ray, symbol, bar]), h⟩

/-- The six determinants certify four distinct projective points on each circle. -/
theorem UniformGradient.Frame.distinct (F : Frame) {c : ℂ} (hc : c ≠ 0) :
    det F.x F.y ≠ 0 ∧
    det F.x (F.x + c • F.y) ≠ 0 ∧ det F.x (F.x - c • F.y) ≠ 0 ∧
    det F.y (F.x + c • F.y) ≠ 0 ∧ det F.y (F.x - c • F.y) ≠ 0 ∧
    det (F.x + c • F.y) (F.x - c • F.y) ≠ 0 := by
  have d := F.basis
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · convert mul_ne_zero hc d using 1
    simp [det]; ring
  · convert mul_ne_zero (neg_ne_zero.mpr hc) d using 1
    simp [det]; ring
  · convert neg_ne_zero.mpr d using 1
    simp [det]; ring
  · convert neg_ne_zero.mpr d using 1
    simp [det]; ring
  · convert mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) hc) d using 1
    simp [det]; ring

end NullRays

section FiniteTests

/-- One sample is a compact normalized test, one of the two offsets on
a chosen chart, and one of its four retained null directions. -/
structure UniformGradient.Probe (L : Finset Chart) where
  c : Chart
  mem : c ∈ L
  w : Momentum
  z : Z
  allowed : (w = c.frame.realLine.w ∧ Retained c.frame.x c.frame.y 1 z) ∨
    (w = c.frame.imagLine.w ∧ Retained c.frame.x c.frame.y Complex.I z)
  test : CompactTransfer
  support : tsupport test.f ⊆ c.frame.patch

variable {L : Finset Chart} {W : Type*} [AddCommGroup W] [Module ℂ W]

def UniformGradient.Probe.value (j : Probe L) (R : Reads W) : W :=
  diag (R.residual j.w j.test) j.z

private def UniformGradient.bundle {ι : Type*} (A : ι → Tri W) : Tri (ι → W) :=
  LinearMap.mk₂ ℂ (fun x y => LinearMap.pi (fun i => A i x y))
    (by intro x y z; apply LinearMap.ext; intro t; funext i; simp)
    (by intro c x z; apply LinearMap.ext; intro t; funext i; simp)
    (by intro x y z; apply LinearMap.ext; intro t; funext i; simp)
    (by intro c x z; apply LinearMap.ext; intro t; funext i; simp)

private def UniformGradient.universal (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Reads (Reads W → W) where
  field f := bundle (fun R => R.field f)
  add f g h a u z := by funext R; exact R.add f g h a u z
  prim w f := LinearMap.pi fun R => R.prim w f
  grad w f := bundle fun R => R.grad w f
  test w f u z v := by funext R; exact R.test w f u z v

private theorem UniformGradient.expansion (hc : Covered L) (z : Z) :
    (fun R : Reads W => R.curl shell z) ∈
      Submodule.span ℂ (Set.range (fun j : Probe L => fun R : Reads W => j.value R)) := by
  apply glue (universal W) _ L _ shell hc z
  intro c h
  have one (w : Momentum) (u : Z) (f : CompactTransfer) (hf : tsupport f.f ⊆ c.frame.patch)
      (hu : (w = c.frame.realLine.w ∧ Retained c.frame.x c.frame.y 1 u) ∨
        (w = c.frame.imagLine.w ∧ Retained c.frame.x c.frame.y Complex.I u)) :
      diag ((universal W).residual w f) u ∈
        Submodule.span ℂ (Set.range (fun j : Probe L => fun R : Reads W => j.value R)) :=
    Submodule.subset_span ⟨⟨c,h,w,u,hu,f,hf⟩,rfl⟩
  constructor
  · intro f hf
    refine ⟨one _ _ f hf ?_,one _ _ f hf ?_,one _ _ f hf ?_,one _ _ f hf ?_⟩ <;>
      exact Or.inl ⟨rfl,by simp [Retained]⟩
  · intro f hf
    refine ⟨one _ _ f hf ?_,one _ _ f hf ?_,one _ _ f hf ?_,one _ _ f hf ?_⟩ <;>
      exact Or.inr ⟨rfl,by simp [Retained]⟩

/-- Finite reconstruction with fixed multipliers and scalar coefficients
chosen before the reads. The proof uses the algebraic span, with no closure. -/
theorem UniformGradient.finite_formula (W : Type*) [AddCommGroup W] [Module ℂ W]
    (hc : Covered L) (z : Z) : ∃ (n : ℕ) (p : Fin n → Probe L) (b : Fin n → ℂ),
      ∀ R : Reads W, R.curl shell z = ∑ i, b i • (p i).value R := by
  classical
  obtain ⟨t,ht,he⟩ := Submodule.mem_span_finite_of_mem_span (expansion (W := W) hc z)
  have hp : ∀ i : ↥t, ∃ p : Probe L, (fun R : Reads W => p.value R) = i.val :=
    fun i => ht i.property
  choose p hp using hp
  let v := fun i : ↥t => i.val
  have hv : Set.range v = (t : Set (Reads W → W)) := Subtype.range_coe
  rw [← hv] at he
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he
  let d := (Fintype.equivFin ↥t).symm
  refine ⟨_, fun i => p (d i), fun i => b (d i), ?_⟩
  intro R
  have q := congrFun hb R
  rw [Finset.sum_apply] at q
  refine q.symm.trans ?_
  rw [← Equiv.sum_comp d (fun j => (b j • v j) R)]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun w => b (d i) • w) (congrFun (hp (d i)) R).symm

theorem UniformGradient.Probe.nonvanishing (p : Probe L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ tsupport p.test.f, δ ≤ ‖ray p.z k‖ := by
  by_cases ne : (tsupport p.test.f).Nonempty
  · have h := (symbol_smooth (bar p.z) p.z).continuous.norm
    obtain ⟨x,hx,hm⟩ := p.test.compact.exists_isMinOn ne h.continuousOn
    have hn : ray p.z x ≠ 0 := by
      rcases p.allowed with ⟨_,hz⟩|⟨_,hz⟩
      · exact (p.c.frame.admissible (p.support hx) (Or.inl rfl) hz).2
      · exact (p.c.frame.admissible (p.support hx) (Or.inr rfl) hz).2
    exact ⟨_, norm_pos_iff.mpr hn,fun _ hk => hm hk⟩
  · exact ⟨1,zero_lt_one,fun k hk => (ne ⟨k,hk⟩).elim⟩

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem UniformGradient.uniform_tests (hc : Covered L) (z : Z) :
    ∃ (n : ℕ) (p : Fin n → Probe L) (C : ℝ), 0 ≤ C ∧
      (∀ (R : Reads H) (M : ℝ), (∀ i, ‖(p i).value R‖ ≤ M) → ‖R.curl shell z‖ ≤ C * M) ∧
      (∀ (i : Fin n) (r : ℝ) (hr : r ≠ 0) (A : Momentum → H) (M : ℝ),
        (∀ x, ‖A x‖ ≤ M) → ‖offsetRead A 0 (dilate (p i).test r hr)‖ ≤ C * M) := by
  obtain ⟨n,p,b,e⟩ := finite_formula H hc z
  let k := fun i => ∫ x, ‖inverseKernel (p i).test.test x‖
  have hk (i) : 0 ≤ k i := integral_nonneg fun _ => norm_nonneg _
  have a := Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (b i))
  have d := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hk i)
  refine ⟨n,p,(∑ i, ‖b i‖) + ∑ i, k i,add_nonneg a d,?_,?_⟩
  · intro R M h
    by_cases hn : 0 ≤ M
    · rw [e]
      refine (norm_sum_le _ _).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d) hn)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (norm_smul _ _).le.trans
        (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
    · have he : IsEmpty (Fin n) := ⟨fun i => hn ((norm_nonneg _).trans (h i))⟩
      simp [e]
  · intro i r hr A M h
    refine (scaled_cost _ r hr A h).trans (mul_le_mul_of_nonneg_right ?_
      ((norm_nonneg _).trans (h 0)))
    exact (Finset.single_le_sum (f := k) (fun j _ => hk j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left a)

end FiniteTests

section Composition

variable {L : Finset Chart} {V G E H : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {D : Submodule ℂ G} {S : Superalgebra D} {τ : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem UniformGradient.Probe.positive (p : Probe L) : 0 < direction p.z 0 := by
  have h : p.c.center ∈ p.c.frame.patch := p.c.inside (by
    rw [p.c.bump.tsupport_eq]
    exact Metric.mem_closedBall_self p.c.bump.rOut_pos.le)
  rcases p.allowed with ⟨_,hz⟩|⟨_,hz⟩
  · exact (p.c.frame.admissible h (Or.inl rfl) hz).1
  · exact (p.c.frame.admissible h (Or.inr rfl) hz).1

def UniformGradient.Probe.factor (p : Probe L) : ℂ := ((Real.sqrt (direction p.z 0))⁻¹ : ℝ)

theorem UniformGradient.Probe.factor_ne (p : Probe L) : p.factor ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr p.positive).ne')

/-- Section 5 uses n⁰ = 1. The interpolation uses homogeneous representatives. -/
def UniformGradient.Probe.spinor (p : Probe L) := p.factor • p.z

theorem UniformGradient.Probe.normalized (p : Probe L) :
    direction p.spinor 0 = 1 ∧ ray p.spinor p.w = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ tsupport p.test.f, δ ≤ ‖ray p.spinor k‖ := by
  have b (k : Momentum) : ray p.spinor k = conj p.factor * p.factor * ray p.z k :=
    ray_scale _ _ _
  refine ⟨?_,?_,?_⟩
  · unfold direction
    rw [b, Probe.factor, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (Real.sqrt (direction p.z 0))⁻¹ * (Real.sqrt (direction p.z 0))⁻¹ *
      direction p.z 0 = 1
    rw [← mul_inv, ← sq, Real.sq_sqrt p.positive.le, inv_mul_cancel₀ p.positive.ne']
  · have e : ray p.z p.w = 0 := by
      rw [real_pairing]
      rcases p.allowed with ⟨h,hz⟩|⟨h,hz⟩
      · rw [h,p.c.frame.realLine.orthogonal hz,Complex.ofReal_zero]
      · rw [h,p.c.frame.imagLine.orthogonal hz,Complex.ofReal_zero]
    rw [b, e, mul_zero]
  · obtain ⟨a,ha,h⟩ := p.nonvanishing
    have hn : 0 < ‖conj p.factor * p.factor‖ :=
      norm_pos_iff.mpr (mul_ne_zero (by simpa using p.factor_ne) p.factor_ne)
    refine ⟨_,mul_pos hn ha,fun k hk => ?_⟩
    rw [b, norm_mul _ (ray p.z k)]
    exact mul_le_mul_of_nonneg_left (h k hk) hn.le

theorem UniformGradient.Probe.unscale (p : Probe L) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : Submodule ℂ W) (R : Reads W)
    (h : diag (R.residual p.w p.test) p.spinor ∈ B) : p.value R ∈ B := by
  have eq : bar p.spinor = conj p.factor • bar p.z := by simp [bar,Probe.spinor]
  have a : conj p.factor ≠ 0 := by simpa using p.factor_ne
  unfold diag at h
  rw [eq] at h
  simp only [Probe.spinor, map_smul, LinearMap.smul_apply] at h
  repeat first | rw [B.smul_mem_iff p.factor_ne] at h | rw [B.smul_mem_iff a] at h
  exact h

theorem UniformGradient.Probe.unit (p : Probe L) : ‖p.w‖ = 1 := by
  rcases p.allowed with ⟨h,_⟩|⟨h,_⟩
  · rw [h, p.c.frame.realLine.unit]
  · rw [h, p.c.frame.imagLine.unit]

private theorem UniformGradient.sufficient (W : Type*) [AddCommGroup W] [Module ℂ W] (hc : Covered L) (z : Z) :
    ∃ t : Finset (Probe L), ∀ (R : Reads W) (B : Submodule ℂ W),
      (∀ p ∈ t, p.value R ∈ B) → R.curl shell z ∈ B := by
  classical
  obtain ⟨n,p,b,e⟩ := finite_formula W hc z
  refine ⟨Finset.univ.image p,?_⟩
  intro R B h
  rw [e]
  exact B.sum_mem fun i _ => B.smul_mem _ (h _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))

theorem UniformGradient.finite_inputs (W : Type*) [AddCommGroup W] [Module ℂ W] (hc : Covered L) :
    ∃ t : Finset (Probe L), ∀ (R : Reads W) (B : Submodule ℂ W),
      (∀ p ∈ t, p.value R ∈ B) → ∀ z, sampled z → R.curl shell z ∈ B := by
  classical
  obtain ⟨a,ha⟩ := sufficient W hc north
  obtain ⟨b,hb⟩ := sufficient W hc south
  obtain ⟨c,hc'⟩ := sufficient W hc (1,1)
  obtain ⟨d,hd⟩ := sufficient W hc (1,-1)
  refine ⟨(a ∪ b) ∪ (c ∪ d),?_⟩
  intro R B h z hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ha R B fun p hp => h p (by simp [hp])
  · exact hb R B fun p hp => h p (by simp [hp])
  · exact hc' R B fun p hp => h p (by simp [hp])
  · exact hd R B fun p hp => h p (by simp [hp])

/-- The only size hypothesis in the operator theorem. The differentiated
primitive may be as large as the undifferentiated field being estimated.
Each probe may have its own constant and energy threshold. -/
def UniformGradient.Displacement (M : PointMultiplet S V τ) (T : Orbit V H) (U : Orbit E H)
    (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E) (p : Probe L) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (0:ℝ) 1, ∀ d : CompactTransfer,
    Inverse v p.w (atScale p.test e s) d →
    ‖offsetRead (T.raw e (diag (odd M) p.spinor)) 0 (atScale p.test e s) -
      U.read e (diff d (bar p.spinor) p.spinor) (Y p.w e s p.spinor)‖ ≤ C * scale e * Real.sqrt s

theorem UniformGradient.Displacement.bound {M : PointMultiplet S V τ} {T : Orbit V H} {U : Orbit E H}
    {v : ℂ} (hv : v ≠ 0) {Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E} {p : Probe L}
    (h : Displacement M T U v Y p) :
    p.value (data T (odd M) (fromCircle hv U Y)) ∈ coarse H := by
  refine p.unscale _ _ ?_
  obtain ⟨C,hC,r⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [r,undo_eventually hv p.unit p.test] with e he hg
  intro s hs
  change ‖error T (odd M) (fromCircle hv U Y) p.w p.spinor p.test e s‖ ≤ _
  rw [circle_error hv _ _ _ _ _ p.unit]
  exact he s hs _ (hg s hs)

/-- C7 from finitely many C6 estimates on admissible circles. The finite
atlas and all tests are fixed before the multiplet, its translated reads,
the nonzero condensate and the circle primitives are supplied. -/
theorem UniformGradient.displacement_to_shell (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∃ L : Finset Chart, Covered L ∧ ∃ t : Finset (Probe L),
      ∀ (M : PointMultiplet S V τ) (T : Orbit V H) (U : Orbit E H)
        (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E),
        v ≠ 0 → Covariant M T → (∀ p ∈ t, Displacement M T U v Y p) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, AllRadii T M C e := by
  obtain ⟨l,hl⟩ := finite_atlas
  obtain ⟨t,ht⟩ := finite_inputs (Family H) hl
  refine ⟨l,hl,t,?_⟩
  intro M T U v Y hv cov h
  exact combine_shells cov (P := fromCircle hv U Y)
    (ht (data T (odd M) (fromCircle hv U Y)) (coarse H) (fun p hp => (h p hp).bound hv))

/-- The C6 strict premise concerns a fixed relative radius and a
timelike vacuum orbit. Its representative only matters near e = 0. -/
def UniformGradient.StrictDisplacement (M : PointMultiplet S V τ) (T : Orbit V H) (U : Orbit E H)
    (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E) (p : Probe L) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∃ a : ℝ → H, a =o[𝓝[>] 0] scale ∧
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ d : CompactTransfer, Inverse v p.w (atScale p.test e s) d →
      a e = offsetRead (T.raw e (diag (odd M) p.spinor)) 0 (atScale p.test e s) -
        U.read e (diff d (bar p.spinor) p.spinor) (Y p.w e s p.spinor)

theorem UniformGradient.StrictDisplacement.bound {M : PointMultiplet S V τ} {T : Orbit V H} {U : Orbit E H}
    {v : ℂ} (hv : v ≠ 0) {Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E} {p : Probe L}
    (h : StrictDisplacement M T U v Y p) :
    p.value (data T (odd M) (fromCircle hv U Y)) ∈ strict H := by
  refine p.unscale _ _ ?_
  change ∀ s ∈ Ioc (0:ℝ) 1,
    (fun e => error T (odd M) (fromCircle hv U Y) p.w p.spinor p.test e s) =o[𝓝[>] 0] scale
  intro s hs
  obtain ⟨a,ha,g⟩ := h s hs
  refine ha.congr' ?_ EventuallyEq.rfl
  filter_upwards [g,undo_eventually hv p.unit p.test] with e he hd
  rw [circle_error hv _ _ _ _ _ p.unit]
  exact he _ (hd s hs)

theorem UniformGradient.displacement_to_timelike (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∃ L : Finset Chart, Covered L ∧ ∃ t : Finset (Probe L),
      ∀ (M : PointMultiplet S V τ) (T : Orbit V H) (U : Orbit E H)
        (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E),
        v ≠ 0 → Covariant M T → (∀ p ∈ t, StrictDisplacement M T U v Y p) →
        ∀ z, sampled z → ∀ s ∈ Ioc (0:ℝ) 1,
          (fun e => delta T unitCut (descended M z) e (e*s)) =o[𝓝[>] 0]
            (fun e : ℝ => e^4 * Real.sqrt e) := by
  obtain ⟨l,hl⟩ := finite_atlas
  obtain ⟨t,ht⟩ := finite_inputs (Family H) hl
  refine ⟨l,hl,t,?_⟩
  intro M T U v Y hv cov h z hz s hs
  let P := fromCircle hv U Y
  have b := ht (data T (odd M) P) (strict H) (fun p hp => (h p hp).bound hv) z hz
  refine (strict_gain b hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  rw [← shell_eq T _ he hs.1, cov.curl P, ratio_eq he hs.1]

end Composition

section Correspondence

variable {V : Type*} {G : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Submodule ℂ G}
  {S : Superalgebra D} {τ : Type*}

def UniformGradient.components (z : Z) (i : Fin 2) := if i = 0 then z.1 else z.2

/-- One-form evaluation at every sampled spinor in the fixed Pauli basis. -/
theorem UniformGradient.sample_field (M : PointMultiplet S V τ) (f : τ) (z : Z) :
    M.smear f true (diag (odd M) z) =
      (M.fz f).displacement (fun i => components (bar z) i.1 * components z i.2)
        (components z) := by
  simp [diag, odd, lin, FZ.displacement, FZ.c₁, components, M.common, M.hbar, M.hJ,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  module

theorem UniformGradient.Inverse.unique {v : ℂ} {w : Momentum} {g d d' : CompactTransfer}
    (a : Inverse v w g d) (b : Inverse v w g d') : d = d' :=
  test_ext fun k => (a.formula k).trans (b.formula k).symm

theorem UniformGradient.scale_support (f : CompactTransfer) (e s : ℝ) {k : Momentum}
    (hk : k ∈ tsupport (atScale f e s).f) : (ratio e s)⁻¹ • k ∈ tsupport f.f := by
  have h : Continuous (fun q : Momentum => (ratio e s)⁻¹ • q) :=
    continuous_const.smul continuous_id
  have a : Function.support (atScale f e s).f ⊆
      (fun q : Momentum => (ratio e s)⁻¹ • q) ⁻¹' tsupport f.f :=
    fun _ hx => subset_closure (s := Function.support f.f) hx
  exact closure_minimal a ((isClosed_tsupport _).preimage h) hk

/-- The boost denominator on physical supports, also after root division. -/
theorem UniformGradient.Probe.physical {L : Finset Chart} (p : Probe L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e s : ℝ, 0 < e → 0 < s → ∀ k ∈ tsupport (atScale p.test e s).f,
      e*s * δ ≤ ‖ray p.spinor k‖ := by
  obtain ⟨δ,hδ,h⟩ := p.normalized.2.2
  refine ⟨δ,hδ,?_⟩
  intro e s he hs k hk
  have a := h _ (scale_support p.test e s hk)
  unfold ray at a
  rw [symbol_scale, norm_mul, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg (ratio_pos _ _).le, ratio_eq he hs,
    ← div_eq_inv_mul, le_div_iff₀ (mul_pos he hs), mul_comm] at a
  exact a

theorem UniformGradient.Probe.spatial {L : Finset Chart} (p : Probe L) : p.w 0 = 0 := by
  rcases p.allowed with ⟨h,_⟩|⟨h,_⟩
  · rw [h,p.c.frame.realLine.spatial]
  · rw [h,p.c.frame.imagLine.spatial]

/-- One positive constant suffices for every selected circle and every
retained sample, including tests divided by the root at separation one. -/
theorem UniformGradient.admissible_circles {L : Finset Chart} (t : Finset (Probe L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ t,
      p.w 0 = 0 ∧ ‖p.w‖ = 1 ∧ direction p.spinor 0 = 1 ∧ ray p.spinor p.w = 0 ∧
      (direction p.spinor 0)^2 = (direction p.spinor 1)^2 +
        (direction p.spinor 2)^2 + (direction p.spinor 3)^2 ∧
      ∀ e s : ℝ, 0 < e → 0 < s → ∀ (v : ℂ) (d : CompactTransfer),
        Inverse v p.w (atScale p.test e s) d →
        ∀ k ∈ tsupport d.f, e*s * δ ≤ ‖ray p.spinor k‖ := by
  classical
  have aux (u : Finset (Probe L)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ u, ∀ e s : ℝ, 0 < e → 0 < s →
        ∀ k ∈ tsupport (atScale p.test e s).f, e*s * δ ≤ ‖ray p.spinor k‖ := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p u _ ih =>
      obtain ⟨a,ha,h⟩ := p.physical
      obtain ⟨b,hb,g⟩ := ih
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro j hj e s he hs k hk
      rcases Finset.mem_insert.mp hj with rfl|hm
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos he hs).le).trans
          (h e s he hs k hk)
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos he hs).le).trans
          (g j hm e s he hs k hk)
  obtain ⟨δ,hδ,h⟩ := aux t
  exact ⟨δ,hδ,fun p hp => ⟨p.spatial,p.unit,p.normalized.1,p.normalized.2.1,
    null_direction p.spinor,fun e s he hs _ _ hd k hk => h p hp e s he hs k (hd.support hk)⟩⟩

end Correspondence
end XuGap

-- Public theorem audit
#print axioms XuGap.UniformGradient.ray_real
#print axioms XuGap.UniformGradient.ray_perp
#print axioms XuGap.UniformGradient.det_perp
#print axioms XuGap.UniformGradient.symbol_smooth
#print axioms XuGap.UniformGradient.symbol_scale
#print axioms XuGap.UniformGradient.ray_scale
#print axioms XuGap.UniformGradient.ray_sum
#print axioms XuGap.UniformGradient.ray_cont
#print axioms XuGap.UniformGradient.some_ray
#print axioms XuGap.UniformGradient.poles
#print axioms XuGap.UniformGradient.meridian
#print axioms XuGap.UniformGradient.Frame.open_patch
#print axioms XuGap.UniformGradient.frame_at
#print axioms XuGap.UniformGradient.basis_span
#print axioms XuGap.UniformGradient.bar_basis
#print axioms XuGap.UniformGradient.interpolate
#print axioms XuGap.UniformGradient.diff_support
#print axioms XuGap.UniformGradient.diff_comm
#print axioms XuGap.UniformGradient.divide_ray
#print axioms XuGap.UniformGradient.test_cost
#print axioms XuGap.UniformGradient.common_gradient
#print axioms XuGap.UniformGradient.recover
#print axioms XuGap.UniformGradient.local_curl
#print axioms XuGap.UniformGradient.atlas
#print axioms XuGap.UniformGradient.Chart.split
#print axioms XuGap.UniformGradient.Reads.add_curl
#print axioms XuGap.UniformGradient.glue
#print axioms XuGap.UniformGradient.scaled_kernel
#print axioms XuGap.UniformGradient.scaled_read
#print axioms XuGap.UniformGradient.scaled_cost
#print axioms XuGap.UniformGradient.offset_add
#print axioms XuGap.UniformGradient.low_symbol
#print axioms XuGap.UniformGradient.low_read
#print axioms XuGap.UniformGradient.unit_real
#print axioms XuGap.UniformGradient.shell_off_origin
#print axioms XuGap.UniformGradient.annulus
#print axioms XuGap.UniformGradient.ratio_pos
#print axioms XuGap.UniformGradient.ratio_eq
#print axioms XuGap.UniformGradient.gain
#print axioms XuGap.UniformGradient.strict_gain
#print axioms XuGap.UniformGradient.kernel_derivative
#print axioms XuGap.UniformGradient.offset_derivative
#print axioms XuGap.UniformGradient.Orbit.raw_cont
#print axioms XuGap.UniformGradient.Orbit.raw_bound
#print axioms XuGap.UniformGradient.Orbit.add_test
#print axioms XuGap.UniformGradient.Orbit.smul_test
#print axioms XuGap.UniformGradient.Four.samples
#print axioms XuGap.UniformGradient.descended_eq
#print axioms XuGap.UniformGradient.north_field
#print axioms XuGap.UniformGradient.Covariant.coord
#print axioms XuGap.UniformGradient.Orbit.linear_test
#print axioms XuGap.UniformGradient.Covariant.spin
#print axioms XuGap.UniformGradient.Covariant.polar
#print axioms XuGap.UniformGradient.Covariant.radius
#print axioms XuGap.UniformGradient.Covariant.curl
#print axioms XuGap.UniformGradient.clip_support
#print axioms XuGap.UniformGradient.clip_eventually
#print axioms XuGap.UniformGradient.inverse_exists
#print axioms XuGap.UniformGradient.undo_spec
#print axioms XuGap.UniformGradient.undo_eventually
#print axioms XuGap.UniformGradient.undo_diff
#print axioms XuGap.UniformGradient.circle_error
#print axioms XuGap.UniformGradient.reverse_eq
#print axioms XuGap.UniformGradient.shell_eq
#print axioms XuGap.UniformGradient.finite_atlas
#print axioms XuGap.UniformGradient.eliminate
#print axioms XuGap.UniformGradient.one_bound
#print axioms XuGap.UniformGradient.uniform_gradient
#print axioms XuGap.UniformGradient.timelike
#print axioms XuGap.UniformGradient.zero_coordinate
#print axioms XuGap.UniformGradient.zero_transfer
#print axioms XuGap.UniformGradient.axis_eq
#print axioms XuGap.UniformGradient.block_covariant
#print axioms XuGap.UniformGradient.shell_input
#print axioms XuGap.UniformGradient.integrated_matches
#print axioms XuGap.UniformGradient.null_direction
#print axioms XuGap.UniformGradient.future
#print axioms XuGap.UniformGradient.real_pairing
#print axioms XuGap.UniformGradient.Meridian.orthogonal
#print axioms XuGap.UniformGradient.Frame.admissible
#print axioms XuGap.UniformGradient.Frame.distinct
#print axioms XuGap.UniformGradient.finite_formula
#print axioms XuGap.UniformGradient.Probe.nonvanishing
#print axioms XuGap.UniformGradient.uniform_tests
#print axioms XuGap.UniformGradient.Probe.positive
#print axioms XuGap.UniformGradient.Probe.factor_ne
#print axioms XuGap.UniformGradient.Probe.normalized
#print axioms XuGap.UniformGradient.Probe.unscale
#print axioms XuGap.UniformGradient.Probe.unit
#print axioms XuGap.UniformGradient.finite_inputs
#print axioms XuGap.UniformGradient.Displacement.bound
#print axioms XuGap.UniformGradient.displacement_to_shell
#print axioms XuGap.UniformGradient.StrictDisplacement.bound
#print axioms XuGap.UniformGradient.displacement_to_timelike
#print axioms XuGap.UniformGradient.sample_field
#print axioms XuGap.UniformGradient.Inverse.unique
#print axioms XuGap.UniformGradient.scale_support
#print axioms XuGap.UniformGradient.Probe.physical
#print axioms XuGap.UniformGradient.Probe.spatial
#print axioms XuGap.UniformGradient.admissible_circles
