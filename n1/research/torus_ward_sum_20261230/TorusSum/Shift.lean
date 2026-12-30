import TorusSum.Cube

/-! # The sum over periods

`wrap d F x = Σ F (x + k d)` over the periods that matter inside the cube. For `F` supported in the cube this is a periodic function there. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open Filter Metric SchwartzKernel

namespace TorusSum

variable {d : ℝ}

/-- The sum over periods. -/
def wrap (d : ℝ) (F : 𝓢(E, ℂ)) (x : E) : ℂ := ∑ k ∈ box, F (x + per d k)

theorem wrap_add (F G : 𝓢(E, ℂ)) (x : E) : wrap d (F + G) x = wrap d F x + wrap d G x := by
  simp only [wrap, SchwartzMap.add_apply, Finset.sum_add_distrib]

theorem per_add (j k : Fin 4 → ℤ) : per d (j + k) = per d j + per d k := by
  ext μ; simp [mul_add]

theorem per_neg (k : Fin 4 → ℤ) : per d (-k) = -per d k := by ext μ; simp

@[simp] theorem per_zero : per d 0 = 0 := by ext μ; simp

theorem zero_mem_box : (0 : Fin 4 → ℤ) ∈ box := Fintype.mem_piFinset.2 fun _ => by simp

theorem neg_mem_box {k : Fin 4 → ℤ} (h : k ∈ box) : -k ∈ box := Fintype.mem_piFinset.2 fun μ => by
  have := Fintype.mem_piFinset.1 h μ
  simp only [Finset.mem_insert, Finset.mem_singleton, Pi.neg_apply] at this ⊢
  omega

theorem apply_eq_zero {F : 𝓢(E, ℂ)} (hF : tsupport F ⊆ cube d) {x : E} (hx : x ∉ cube d) : F x = 0 :=
  image_eq_zero_of_nmem_tsupport fun h => hx (hF h)

theorem wrap_eq (hd : 0 < d) {F : 𝓢(E, ℂ)} (hF : tsupport F ⊆ cube d) {x : E} (hx : x ∈ cube d) :
    wrap d F x = ∑ᶠ k, F (x + per d k) := by
  refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
  by_contra h
  exact hk (apply_eq_zero hF fun q => h (mem_box hd hx q))

/-- Inside the cube the sum is periodic. -/
theorem wrap_periodic (hd : 0 < d) {F : 𝓢(E, ℂ)} (hF : tsupport F ⊆ cube d) {x : E} {k : Fin 4 → ℤ} (hx : x ∈ cube d)
    (hk : x + per d k ∈ cube d) : wrap d F (x + per d k) = wrap d F x := by
  rw [wrap_eq hd hF hx, wrap_eq hd hF hk]
  refine (finsum_congr fun j => ?_).trans (finsum_comp_equiv (f := fun j => F (x + per d j)) (Equiv.addLeft k))
  rw [Equiv.coe_addLeft, per_add, add_assoc]

theorem contDiff_wrap (F : 𝓢(E, ℂ)) : ContDiff ℝ ∞ (wrap d F) :=
  ContDiff.sum fun _ _ => (F.smooth ⊤).comp (contDiff_id.add contDiff_const)

/-- The derivative of the sum. -/
theorem wrap_pderiv (F : 𝓢(E, ℂ)) (v x : E) : wrap d (SchwartzMap.pderivCLM ℂ v F) x = fderiv ℝ (wrap d F) x v := by
  have h (k : Fin 4 → ℤ) : DifferentiableAt ℝ (fun x => F (x + per d k)) x :=
    F.differentiable.differentiableAt.comp x (differentiableAt_id.add_const _)
  have e : wrap d F = fun x => ∑ k ∈ box, F (x + per d k) := rfl
  rw [e, fderiv_sum fun k _ => h k, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_comp_add_right]; rfl

theorem wrap_pderiv_zero (F : 𝓢(E, ℂ)) (v : E) {x : E} {c : ℂ} (h : ∀ᶠ z in 𝓝 x, wrap d F z = c) :
    wrap d (SchwartzMap.pderivCLM ℂ v F) x = 0 := by
  have : wrap d F =ᶠ[𝓝 x] fun _ => c := h
  rw [wrap_pderiv, this.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- `x` and `y` are different on the torus. -/
def Off (d : ℝ) (x y : E) : Prop := ∀ k, x ≠ y + per d k

/-- All points of `A` differ from all points of `B` on the torus. -/
def Away (d : ℝ) (A B : Set E) : Prop := ∀ x ∈ A, ∀ y ∈ B, Off d x y

theorem Away.mono {A A' B B' : Set E} (h : Away d A B) (a : A' ⊆ A) (b : B' ⊆ B) : Away d A' B' :=
  fun x hx y hy => h x (a hx) y (b hy)

theorem Off.symm {x y : E} (h : Off d x y) : Off d y x := fun k e => h (-k) (by rw [e, per_neg]; abel)

theorem Away.symm {A B : Set E} (h : Away d A B) : Away d B A := fun x hx y hy => (h y hy x hx).symm

/-- Near a point of a set that is away from the support, the sum is zero. -/
theorem wrap_near_zero {F : 𝓢(E, ℂ)} {y : E} (h : ∀ k, y + per d k ∉ tsupport F) : ∀ᶠ z in 𝓝 y, wrap d F z = 0 := by
  have : ∀ k ∈ box, ∀ᶠ z in 𝓝 y, F (z + per d k) = 0 := fun k _ => by
    have c : ContinuousAt (fun z : E => z + per d k) y := by fun_prop
    filter_upwards [c.eventually ((isClosed_tsupport F).isOpen_compl.mem_nhds (h k))] with z hz
    exact image_eq_zero_of_nmem_tsupport hz
  filter_upwards [(eventually_all_finset box).2 this] with z hz
  exact Finset.sum_eq_zero hz

/-- Near a point where `F` is one and all translates are zero, the sum is one. -/
theorem wrap_near_one {F : 𝓢(E, ℂ)} {y : E} (h1 : ∀ᶠ z in 𝓝 y, F z = 1) (h : ∀ k, k ≠ 0 → y + per d k ∉ tsupport F) :
    ∀ᶠ z in 𝓝 y, wrap d F z = 1 := by
  have : ∀ k ∈ box, ∀ᶠ z in 𝓝 y, F (z + per d k) = if k = 0 then 1 else 0 := fun k _ => by
    by_cases k0 : k = 0
    · subst k0; simpa using h1
    · have c : ContinuousAt (fun z : E => z + per d k) y := by fun_prop
      filter_upwards [c.eventually ((isClosed_tsupport F).isOpen_compl.mem_nhds (h k k0))] with z hz
      rw [if_neg k0]; exact image_eq_zero_of_nmem_tsupport hz
  filter_upwards [(eventually_all_finset box).2 this] with z hz
  rw [wrap, Finset.sum_congr rfl hz, Finset.sum_ite_eq' box 0, if_pos zero_mem_box]

end TorusSum
