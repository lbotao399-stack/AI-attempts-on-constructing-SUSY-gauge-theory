import Recon.Compose.Fixed
import Recon.Compose.Points

/-! # The node `WedgeTotal`

An invariant vector `u` that is orthogonal to all words with wedge ordered supports is zero. The strip function of `u` for a wedge ordered word is
zero on the real axis, because the boosted supports are again wedge ordered. So it is zero at `iπ/2`, where the points `(i x³, x¹, x², i x⁰)` are
Euclidean up to a factor `i` in the third coordinate. Uniqueness at Euclidean points gives zero in the whole tube, hence for all words with compact
supports. These are dense. -/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.WedgeT
open Fixed

/-- `Fields` and the spectrum give `Core`. -/
theorem core {T : Theory} (h : Fields T) (sp : T.U.SpectrumIn forwardCone) : Core T :=
  ⟨h.vacuum_norm, h.vacuum_trans, ⟨h.field_bound, h.field_star, h.field_der, h.field_trans⟩, sp⟩

/-- A vector orthogonal to all words with compact supports. -/
theorem zero_of_words {T : Theory} (hF : Fields T) {u : T.H} (hu : u ∈ Inv T)
    (h : ∀ n (V : Fin n → T.L) (h : Fin n → Test), (∀ j, HasCompactSupport (h j)) → ⟪u, (wd T V h : T.H)⟫_ℂ = 0) : u = 0 := by
  have su : u ∈ T.U.smooth := by
    change ContDiff ℝ ∞ fun x => T.U.trans x u
    simp only [show ∀ x, T.U.trans x u = u from hu]
    exact contDiff_const
  have loc : ∀ w ∈ T.localVectors, ⟪u, (w : T.H)⟫_ℂ = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hw
    · rintro _ ⟨l, cl, rfl⟩
      have e : (l.map fun p => T.field p.1 p.2).prod T.Ω = wd T (fun j => (l.get j).1) fun j => (l.get j).2 := by
        rw [wd, ← List.ofFn_get (l.map fun p => T.field p.1 p.2)]
        conv_lhs => rw [List.ofFn_get]
        conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
        rfl
      rw [e]; exact h _ _ _ fun j => cl _ (l.get_mem j)
    · rw [Submodule.coe_add, inner_add_right, ha, hb, add_zero]
    · rw [Submodule.coe_smul, inner_smul_right, ha, mul_zero]
  by_contra n
  obtain ⟨w, hw, d⟩ := hF.cyclic ⟨u, su⟩ 0 ‖u‖ (norm_pos_iff.2 n)
  have d' : ‖u - (w : T.H)‖ < ‖u‖ := by simpa [PoincareRep.energy] using d
  have p : ‖u - (w : T.H)‖ ^ 2 = ‖u‖ ^ 2 + ‖(w : T.H)‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, loc w hw]; simp
  nlinarith [norm_nonneg (u - (w : T.H)), sq_nonneg ‖(w : T.H)‖]

/-- Boosts keep the wedge order. -/
theorem wedge_boost {n : ℕ} {h : Fin n → Test} (w : Wedge h) (s : ℝ) : Wedge fun j => GoT.pb (bz s) (h j) := by
  refine ⟨fun j => (w.1 j).comp_homeomorph (GoT.Lorentz.lorE (bz s)⁻¹).toHomeomorph, fun i j ij x hx y hy => ?_⟩
  have k := w.2 i j ij _ (pb_supp hx) _ (pb_supp hy)
  have b (x : E4) : lorentz (bz s) (lorentz (bz s)⁻¹ x) = x := by have := lorentz_inv (bz s)⁻¹ x; rwa [inv_inv] at this
  have c0 (x : E4) := Plane.lorentz_boost 2 s (bz s) (bz_boost s) (lorentz (bz s)⁻¹ x) 0
  have c3 (x : E4) := Plane.lorentz_boost 2 s (bz s) (bz_boost s) (lorentz (bz s)⁻¹ x) 3
  simp only [b, Plane.s3, if_true, show (3 : Fin 4) ≠ 0 by decide, if_false] at c0 c3
  rw [c0 x, c0 y, c3 x, c3 y]
  generalize lorentz (bz s)⁻¹ x = x' at *
  generalize lorentz (bz s)⁻¹ y = y' at *
  have p := Real.exp_pos s
  have m := Real.exp_pos (-s)
  rw [← Real.cosh_add_sinh] at p
  rw [← Real.cosh_sub_sinh] at m
  rw [abs_lt] at k ⊢
  constructor
  · nlinarith [mul_pos p (show 0 < (y' 3 - x' 3) + (y' 0 - x' 0) by linarith)]
  · nlinarith [mul_pos m (show 0 < (y' 3 - x' 3) - (y' 0 - x' 0) by linarith)]

/-- The open set of wedge ordered points. -/
def wset (n : ℕ) : Set (Fin n → E4) := {x | ∀ i j, i < j → |x j 0 - x i 0| < x j 3 - x i 3}

theorem wset_open (n : ℕ) : IsOpen (wset n) := by
  have e : wset n = ⋂ i, ⋂ j, {x | i < j → |x j 0 - x i 0| < x j 3 - x i 3} := by ext x; simp [wset]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simpa [h] using isOpen_lt (by fun_prop : Continuous fun x : Fin n → E4 => |x j 0 - x i 0|) (by fun_prop)
  · simp [h]

/-- The boost by `iπ/2` on real points. -/
theorem half_turn {n : ℕ} (x : Fin n → E4) : cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 x) =
    fun j μ => if μ = 0 then I * x j 3 else if μ = 3 then I * x j 0 else (x j μ : ℂ) := by
  have c : cosh ((Real.pi / 2 : ℝ) * I) = 0 := by rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]; rfl
  have s : sinh ((Real.pi / 2 : ℝ) * I) = I := by rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  funext j μ
  simp only [cboost, re4, c, s, Plane.s3]
  split_ifs <;> simp

theorem half_mem {n : ℕ} {x : Fin n → E4} (hx : x ∈ wset n) : cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 x) ∈ tube n := by
  rw [half_turn]
  intro i j ij
  have := hx i j (Fin.lt_def.2 (by omega))
  have q := sq_lt_sq' (abs_lt.1 this).1 (abs_lt.1 this).2
  refine ⟨?_, ?_⟩
  · simpa using (abs_nonneg _).trans_lt this
  · simpa [Fin.sum_univ_three, Plane.s1, Plane.s2, Plane.s3] using q

theorem half_cont (n : ℕ) : Continuous fun x : Fin n → E4 => cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 x) := by
  simp only [half_turn]
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  split_ifs <;> fun_prop

/-- The third coordinate times `i`. -/
def twist {n : ℕ} (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ := fun j μ => (if μ = 3 then I else 1) * z j μ

theorem twist_diff (n : ℕ) : Differentiable ℂ (twist : (Fin n → Fin 4 → ℂ) → _) := by
  unfold twist; fun_prop

/-- The coordinates 0 and 3 exchanged. -/
def sw {n : ℕ} (x : Fin n → E4) : Fin n → E4 := fun j =>
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 0 then x j 3 else if μ = 3 then x j 0 else x j μ

theorem sw_cont (n : ℕ) : Continuous (sw : (Fin n → E4) → _) := by
  refine continuous_pi fun j => (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun μ => ?_)
  split_ifs <;> fun_prop

theorem twist_euclid {n : ℕ} (y : Fin n → E4) : twist (euclid y) = cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 (sw y)) := by
  rw [half_turn]
  funext j μ
  fin_cases μ <;> simp [twist, euclid, sw, mul_comm]

/-- A holomorphic function on the tube that is zero at the points turned by `iπ/2` is zero. -/
theorem tube_zero {n : ℕ} {F : (Fin n → Fin 4 → ℂ) → ℂ} (dF : DifferentiableOn ℂ F (tube n))
    (h : ∀ x ∈ wset n, F (cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 x)) = 0) : ∀ z ∈ tube n, F z = 0 := by
  let N : Set (Fin n → Fin 4 → ℂ) := twist ⁻¹' tube n
  have oN : IsOpen N := tube_open.preimage (twist_diff n).continuous
  have cN : Convex ℝ N := fun p hp q hq a b ha hb hab => by
    have e : twist (a • p + b • q) = a • twist p + b • twist q := by
      funext j μ; simp only [twist, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
    change twist _ ∈ tube n
    rw [e]; exact tube_convex hp hq ha hb hab
  let y0 : Fin n → E4 := fun j => EuclideanSpace.single 0 (j.val : ℝ)
  have m0 : sw y0 ∈ wset n := fun i j ij => by simpa [sw, y0] using ij
  have hy0 : euclid y0 ∈ N := by change twist (euclid y0) ∈ tube n; rw [twist_euclid]; exact half_mem m0
  have E := euclidUnique n N oN cN (fun z => F (twist z)) (fun _ => 0)
    (dF.comp (twist_diff n).differentiableOn fun _ h => h) (differentiableOn_const _) y0 hy0 (by
    filter_upwards [(sw_cont n).continuousAt.eventually_mem ((wset_open n).mem_nhds m0)] with y hy
    rw [twist_euclid]; exact h _ hy)
  intro z hz
  let z' : Fin n → Fin 4 → ℂ := fun j μ => (if μ = 3 then -I else 1) * z j μ
  have e : twist z' = z := by
    funext j μ; simp only [twist, z']; split_ifs <;> simp [← mul_assoc]
  have := E (show z' ∈ N by change twist z' ∈ tube n; rwa [e])
  simpa only [e] using this

theorem lift_mem {n : ℕ} {ε : ℝ} (h : 0 < ε) (x : Fin n → E4) : Fixed.lift ε (re4 x) ∈ tube n := fun i j ij => by
  have e : (j.val : ℝ) = i.val + 1 := by rw [← ij]; push_cast; rfl
  have k : ε * j.val - ε * i.val = ε := by rw [e]; ring
  constructor
  · simp [Fixed.lift, re4]; linarith
  · simp [Fixed.lift, re4, Fin.succ_ne_zero, k]; positivity

end Recon.WedgeT

namespace Recon.Fixed
open WedgeT

/-- **The node `WedgeTotal`.** -/
theorem wedgeTotal_of (sw : StripWord) (sf : StripFacts) : WedgeTotal := by
  intro T hF sp u hu ort
  refine zero_of_words hF hu fun n V h ch => ?_
  obtain ⟨W, hW, hq⟩ := sw T (core hF sp) n V
  obtain ⟨dW, bW⟩ := hW u hu
  have pi2 : (Real.pi / 2 : ℝ) * I ∈ op := by
    constructor <;> simp <;> linarith [Real.pi_pos]
  have z : ∀ x ∈ wset n, W u (cboost 2 ((Real.pi / 2 : ℝ) * I) (re4 x)) = 0 := by
    refine zero_of_products (wset_open n) (dW.continuousOn.comp (half_cont n).continuousOn fun x hx => half_mem hx) fun f cf sf' => ?_
    by_cases ne : ∀ j, (tsupport (f j)).Nonempty
    swap
    · push_neg at ne
      obtain ⟨j, hj⟩ := ne
      have z (x : Fin n → E4) : ∏ j, f j (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (by rw [hj]; exact Set.not_mem_empty _))
      simp [z]
    choose a ha using ne
    have wf : Wedge f := ⟨cf, fun i j ij x hx y hy => by
      classical
      have m : Function.update (Function.update a i x) j y ∈ wset n := sf' fun k _ => by
        by_cases kj : k = j
        · subst kj; simpa using hy
        · by_cases ki : k = i
          · subst ki; simpa [kj] using hx
          · simpa [kj, ki] using ha k
      simpa [ij.ne] using m i j ij⟩
    obtain ⟨q, cq, hq⟩ := hq f wf
    obtain ⟨dq, iq, eq⟩ := hq u hu
    have := sf.1 (fun t => ⟪u, q t⟫_ℂ) (continuousOn_const.inner cq) dq (fun s => by
      dsimp only
      rw [eq s (edge_real s) _ (carried_real s f)]; exact ort _ _ _ (wedge_boost wf s)) _ ⟨pi2.1.le, pi2.2.le⟩
    dsimp only at this
    rw [iq _ pi2] at this
    simpa only [mul_comm] using this
  have z' := tube_zero dW z
  refine tendsto_nhds_unique (bW h ch) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [z' _ (lift_mem hε _), zero_mul, integral_zero]

example : StripWord → StripFacts → WedgeTotal := wedgeTotal_of

end Recon.Fixed
