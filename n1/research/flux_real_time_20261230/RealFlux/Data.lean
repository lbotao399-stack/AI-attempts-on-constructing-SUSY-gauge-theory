import RealFlux.TwoPoint
import RealFlux.Smear

/-! # The current of the reconstructed theory

The two-point functions of `J̄` and `J` satisfy the hypotheses of `Core`: conservation, the two orders in the half planes, and the strip. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function Complex Matrix GoT LatticeGap LatticeDag.FieldNodes

namespace RealFlux

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- The coordinates as a linear map. -/
def e4L : Pt ≃L[ℝ] E4 := (Fin.consEquivL ℝ fun _ : Fin 4 => ℝ).trans (EuclideanSpace.equiv (Fin 4) ℝ).symm

theorem e4L_apply (p : Pt) : e4L p = e4 p := rfl

theorem e4_smooth : ContDiff ℝ ∞ e4 := e4L.contDiff
theorem e4_continuous : Continuous e4 := e4L.continuous

theorem e4_smul (t : ℝ) (p : Pt) : e4 (t • p) = t • e4 p := e4L.map_smul t p

/-- The directions: time and the three of space. -/
def dir : Fin 4 → Pt := Fin.cons et ek

theorem e4_dir (ν : Fin 4) : e4 (dir ν) = EuclideanSpace.single ν 1 := by
  refine Fin.cases ?_ (fun k => ?_) ν
  · ext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [dir, et]
    · simp [dir, et, Fin.succ_ne_zero]
  · ext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [dir, ek, (Fin.succ_ne_zero k).symm]
    · simp [dir, ek, Pi.single_apply]

theorem gg_smooth (hA : Axioms S G o) (P Q : Label) : ContDiffOn ℝ ∞ (gg G P Q) {p | p ≠ 0} := by
  refine (hA.points.smooth 2 ![P, Q]).comp (f := fun p : Pt => (![0, e4 p] : Fin 2 → E4)) (ContDiff.contDiffOn ?_) fun p hp => inj_e4 hp
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · exact contDiff_const
  · exact e4_smooth

/-- The derivative of the function is the function of the derivative. -/
theorem gg_deriv (hA : Axioms S G o) (P Q : Label) {p : Pt} (hp : p ≠ 0) (ν : Fin 4) :
    fderiv ℝ (gg G P Q) p (dir ν) = gg G P (o.der ν Q) p := by
  have d : DifferentiableAt ℝ (gg G P Q) p := ((gg_smooth hA P Q).contDiffAt (isOpen_ne.mem_nhds hp)).differentiableAt (by simp)
  have a := d.hasFDerivAt.hasLineDerivAt (dir ν)
  have b := hA.der 2 1 ![P, Q] ![0, e4 p] ν (inj_e4 hp)
  have e1 : ∀ t : ℝ, update (![0, e4 p] : Fin 2 → E4) 1 ((![0, e4 p] : Fin 2 → E4) 1 + t • EuclideanSpace.single ν (1 : ℝ)) =
      ![0, e4 (p + t • dir ν)] := fun t => by
    rw [e4_add, e4_smul, e4_dir]
    funext j; fin_cases j <;> rfl
  have e2 : update (![P, Q] : Fin 2 → Label) 1 (o.der ν ((![P, Q] : Fin 2 → Label) 1)) = ![P, o.der ν Q] := by
    funext j; fin_cases j <;> rfl
  simp only [e1, e2] at b
  exact HasDerivAt.unique a b

theorem gg_sum (G : Points) (P : Label) (Q : Fin 4 → Label) (p : Pt) : ∑ ν, gg G P (Q ν) p = gg G P (∑ ν, Q ν) p := by
  have e : ∀ Q, gg G P Q p = (G 2 ![0, e4 p]).toLinearMap ![P, 0] 1 Q := fun Q => by
    rw [MultilinearMap.toLinearMap_apply, gg]
    congr 1; funext j; fin_cases j <;> rfl
  simp only [e, map_sum]

/-- The current: `J` at the origin and the components of `J̄` at the point. -/
def cur (G : Points) (B : Label) (A : Fin 4 → Label) : Fin 4 → Pt → ℂ := fun ν => gg G B (A ν)

theorem cur_current (hA : Axioms S G o) (B : Label) (A : Fin 4 → Label) (hd : ∑ ν, o.der ν (A ν) ∈ null G) : Current (cur G B A) where
  smooth ν := gg_smooth hA B (A ν)
  div p hp := by
    have h : ∑ ν, fderiv ℝ (cur G B A ν) p (dir ν) = 0 := by
      simp only [cur, gg_deriv hA _ _ hp, gg_sum]
      have := null_pair (G := G) (inj_e4 hp) (P := B) (P' := B) (Q := ∑ ν, o.der ν (A ν)) (Q' := 0) (by simp) (by simpa using hd)
      rw [gg, this]
      exact (G 2 _).map_coord_zero 1 rfl
    rw [Fin.sum_univ_succ] at h
    exact h

/-- The order `J J̄`, for times in the upper half plane. -/
def up (M : Mixture) (B A : Label) (z : ℂ) (x : X3) : ℂ := M.W 2 ![B, A] (cp z fun k => (x k : ℂ))

/-- Minus the order `J̄ J`, for times in the lower half plane. -/
def down (M : Mixture) (B A : Label) (z : ℂ) (x : X3) : ℂ := -M.W 2 ![A, B] (cp (-z) fun k => ((-x k : ℝ) : ℂ))

theorem sides (hA : Axioms S G o) (hB : Built S G o M) {B : Label} {A : Fin 4 → Label} (oB : OddUp G o B) (oA : ∀ ν, OddUp G o (A ν)) :
    Sides (cur G B A) (up M B (A 0)) (down M B (A 0)) fun k => wide M o B (A k.succ) where
  wp_cont := (differentiable_tube hB _ _).continuousOn.comp (cp_continuous continuous_fst fun k => by fun_prop).continuousOn
    fun p hp => cp_real p.2 hp
  wm_cont := ((differentiable_tube hB _ _).continuousOn.comp
    (cp_continuous (a := fun p : ℂ × X3 => -p.1) (b := fun p k => ((-p.2 k : ℝ) : ℂ)) (by fun_prop) fun k => by fun_prop).continuousOn
    fun p hp => cp_real (fun k => -p.2 k) (by simpa using hp)).neg
  wp_holo x := (differentiable_tube hB _ _).comp
    (cp_differentiable (a := fun z => z) (b := fun _ k => (x k : ℂ)) differentiable_id fun k => differentiable_const _).differentiableOn
    fun z hz => cp_real x hz
  wm_holo x := ((differentiable_tube hB _ _).comp
    (cp_differentiable (a := fun z => -z) (b := fun _ k => ((-x k : ℝ) : ℂ)) differentiable_neg fun k => differentiable_const _).differentiableOn
    fun z hz => cp_real (fun k => -x k) (by simpa using hz)).neg
  wp_axis s x hs := axis hB B (A 0) hs x
  wm_axis s x hs := by
    have a := axis hB (A 0) B (s := -s) (by linarith) (-x)
    have e : (-(s * I) : ℂ) = ((-s : ℝ) : ℂ) * I := by push_cast; ring
    have b := exchange hA oB (oA 0) (p := (s, x)) (ne_of_time hs.ne)
    rw [down, e, show (fun k => ((-x k : ℝ) : ℂ)) = fun k => (((-x) k : ℝ) : ℂ) from rfl, a,
      show ((-s, -x) : Pt) = -(s, x) from rfl, b, neg_neg]
    rfl
  E_cont k := wide_continuous hA hB B (A k.succ)
  E_holo k x := wide_holo hB B (A k.succ) x
  E_axis k s x hx := wide_axis hA hB B (A k.succ) s hx

end RealFlux
