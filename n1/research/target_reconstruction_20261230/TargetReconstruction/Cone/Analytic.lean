import TargetReconstruction.Cone.ClassConeSpan

/-! Taylor expansion from uniform factorial bounds for a curve in a normed space. -/

namespace TargetReconstruction.Cone.ClassSpace
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C R : ℝ}

lemma remainder (hf : ∀ n, Differentiable ℝ (iteratedDeriv n f))
    (h : ∀ n t, ‖iteratedDeriv n f t‖ ≤ n.factorial * (C * R ^ n)) (n : ℕ) (a b : ℝ) :
    ‖f b - taylorWithinEval f n univ a b‖ ≤ ((n+1:ℕ) : ℝ) * (‖b-a‖ * R) ^ (n+1) * C := by
  let g := fun y => taylorWithinEval f n univ y b
  let d := fun y => (((n.factorial : ℝ)⁻¹ * (b-y)^n) • iteratedDeriv (n+1) f y)
  have hd (y : ℝ) : HasDerivAt g (d y) y := by
    have cd : ContDiff ℝ n f := contDiff_of_differentiable_iteratedDeriv (n := n) fun m _ => hf m
    have p := hasDerivWithinAt_taylorWithinEval (y := y) (x := b) (s := univ) (s' := univ)
      uniqueDiffOn_univ univ_mem (mem_univ _) (Subset.refl _) cd.contDiffOn
      (by rw [iteratedDerivWithin_univ]; exact (hf n _).differentiableWithinAt)
    rwa [hasDerivWithinAt_univ,iteratedDerivWithin_univ] at p
  let B := ((n.factorial : ℝ)⁻¹ * ‖b-a‖ ^ n) * ((n+1).factorial * (C * R ^ (n+1)))
  have bd (y : ℝ) (hy : y ∈ Metric.closedBall b ‖b-a‖) : ‖d y‖ ≤ B := by
    have hy' : ‖b-y‖ ≤ ‖b-a‖ := by rwa [← dist_eq_norm,dist_comm,← Metric.mem_closedBall]
    simp only [d,B,norm_smul,norm_mul,norm_inv,Real.norm_natCast,norm_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' n) (by positivity))
      (h _ _) (norm_nonneg _) (by positivity)
  have p := (convex_closedBall b ‖b-a‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) bd (x := a) (y := b)
    (by rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]) (Metric.mem_closedBall_self (norm_nonneg _))
  simp only [g,taylorWithinEval_self] at p
  refine p.trans_eq ?_
  simp only [B,Nat.factorial_succ,Nat.cast_mul,mul_pow,pow_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- A single geometric majorant for all Taylor coefficients suffices at every centre. -/
lemma analytic_bound (hf : ∀ n, Differentiable ℝ (iteratedDeriv n f))
    (hR : 0 < R) (h : ∀ n t, ‖iteratedDeriv n f t‖ ≤ n.factorial * (C * R ^ n)) (a : ℝ) :
    AnalyticAt ℝ f a := by
  let p : FormalMultilinearSeries ℝ ℝ E := fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n)
    ((n.factorial : ℝ)⁻¹ • iteratedDeriv n f a)
  have e (n) : p.coeff n = (n.factorial : ℝ)⁻¹ • iteratedDeriv n f a := by
    simp [p,FormalMultilinearSeries.coeff]
  refine ⟨p,hasFPowerSeriesAt_iff'.mpr ?_⟩
  have near : ∀ᶠ b in 𝓝 a, ‖b-a‖ * R < 1 :=
    (show Continuous (fun b => ‖b-a‖ * R) by fun_prop).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [near] with b hb
  have hz : 0 ≤ ‖b-a‖ * R := by positivity
  have summ : Summable (fun n => ‖(b-a)^n • p.coeff n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_geometric_of_lt_one hz hb).mul_right C)
    intro n
    rw [e,norm_smul,norm_smul,norm_pow,norm_inv,Real.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h n a) (by positivity)) (by positivity)).trans_eq ?_
    rw [inv_mul_cancel_left₀ (by positivity : (n.factorial : ℝ) ≠ 0),mul_pow]
    ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm summ,← tendsto_add_atTop_iff_nat 1,
    tendsto_iff_norm_sub_tendsto_zero]
  have t := ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_nonneg hz] : |‖b-a‖ * R| < 1)).mul_const C)
  rw [zero_mul] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).mpr t)
  rw [norm_sub_rev]
  have he : ∑ i ∈ Finset.range (n+1), (b-a)^i • p.coeff i = taylorWithinEval f n univ a b := by
    simp only [taylor_within_apply,iteratedDerivWithin_univ,e,smul_smul,mul_comm]
  rw [he]
  exact remainder hf h n a b

end
end TargetReconstruction.Cone.ClassSpace

/-! Local time translations control all powers of the time generator. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

open Set

lemma compare_growth {s : ℝ} (hs : 0 ≤ s) {f g df dg : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 s, HasDerivAt f (df t) t) (hg : ∀ t ∈ Icc 0 s, HasDerivAt g (dg t) t)
    (h0 : f 0 ≤ g 0) (h : ∀ t ∈ Icc 0 s, df t ≤ dg t) : f s ≤ g s := by
  have hd (t) (ht : t ∈ Icc 0 s) := (hg t ht).sub (hf t ht)
  have p := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) s)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (h t (interior_subset ht)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (p (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs))

lemma grow {s : ℝ} (hs : 0 ≤ s) (g p : ℕ → ℝ → ℝ)
    (dg : ∀ n t, t ∈ Icc 0 s → HasDerivAt (g n) (p n t) t)
    (dp : ∀ n t, t ∈ Icc 0 s → HasDerivAt (p n) (4 * g (n+1) t) t)
    (z : ∀ n, p n 0 = 0) (pos : ∀ n t, 0 ≤ g n t) (j n : ℕ) :
    g (n+j) 0 * s^(2*j) ≤ (j.factorial : ℝ)^2 * g n s := by
  induction j generalizing s n with
  | zero =>
    simp only [Nat.add_zero,mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,one_mul]
    have hp (t) (ht : t ∈ Icc 0 s) : 0 ≤ p n t := by
      refine compare_growth ht.1 (fun u _ => hasDerivAt_const u (0:ℝ))
        (fun u hu => dp n u (Icc_subset_Icc_right ht.2 hu)) (z n).ge ?_
      exact fun u _ => mul_nonneg (by norm_num) (pos _ _)
    exact compare_growth hs (fun t _ => hasDerivAt_const t (g n 0)) (dg n) le_rfl hp
  | succ j ih =>
    let b := g (n+(j+1)) 0
    let c := ((j+1).factorial : ℝ)^2
    let k := 2*j
    have step (t) (ht : t ∈ Icc 0 s) :
        b * ((k+2 : ℕ) : ℝ) * t^(k+1) ≤ c * p n t := by
      refine compare_growth ht.1 (fun u _ => ((hasDerivAt_id' u).pow (k+1)).const_mul (b * ((k+2 : ℕ) : ℝ)))
        (fun u hu => (dp n u (Icc_subset_Icc_right ht.2 hu)).const_mul c) (by simp [z]) ?_
      intro u hu
      have bound : b * u^k ≤ (j.factorial : ℝ)^2 * g (n+1) u := by
        unfold b k
        rw [show n + (j + 1) = n + 1 + j by omega]
        exact ih hu.1 (fun m a ha => dg m a (Icc_subset_Icc_right (hu.2.trans ht.2) ha))
          (fun m a ha => dp m a (Icc_subset_Icc_right (hu.2.trans ht.2) ha)) (n+1)
      have coeff : ((k+2 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) ≤ 4 * ((j+1 : ℕ) : ℝ)^2 := by
        unfold k
        push_cast
        nlinarith
      simp only [Nat.add_sub_cancel,mul_one]
      calc
        _ = (((k+2 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ)) * (b * u^k) := by ring
        _ ≤ (4 * ((j+1 : ℕ) : ℝ)^2) * ((j.factorial : ℝ)^2 * g (n+1) u) :=
          mul_le_mul coeff bound (mul_nonneg (pos _ _) (pow_nonneg hu.1 _)) (by positivity)
        _ = _ := by simp only [c,Nat.factorial_succ,Nat.cast_mul]; ring
    rw [show 2*(j+1) = k+2 by unfold k; omega]
    refine compare_growth hs (fun t _ => ((hasDerivAt_id' t).pow (k+2)).const_mul b)
      (fun t ht => (dg n t ht).const_mul c) ?_ ?_
    · simpa using mul_nonneg (sq_nonneg ((j+1).factorial : ℝ)) (pos n 0)
    · intro t ht
      simpa only [show k+2-1=k+1 by omega,mul_one,mul_assoc] using step t ht

variable {M} (A : Generators M)

lemma energy (r : RightAngles o G) {f : ℝ → M.H} {U : Set ℝ}
    (h : Orbit M 3 U f) {s : ℝ} (hs : 0 < s) (hu : ∀ t ∈ Icc (-s) s, U ∈ 𝓝 t) (j : ℕ) :
    ‖(A.D 3 ^ j) (f 0)‖ ≤ j.factorial * ((‖f s‖ + ‖f (-s)‖) * (s⁻¹)^j) := by
  letI := InnerProductSpace.rclikeToReal ℂ M.H
  let a (n : ℕ) := fun t => (A.D 3 ^ n) (f t)
  let b (n : ℕ) := fun t => 2 * ⟪a n t,a (n+1) t⟫_ℝ
  have da (n : ℕ) (t) (ht : t ∈ Icc (-s) s) : HasDerivAt (a n) (a (n+1) t) t := by
    simpa only [a,pow_succ',Module.End.mul_apply] using ((h.power A 3 n).deriv A (hu t ht))
  have db (n : ℕ) (t) (ht : t ∈ Icc (-s) s) : HasDerivAt (b n) (4 * ‖a (n+1) t‖^2) t := by
    apply (((da n t ht).inner ℝ (da (n+1) t ht)).const_mul 2).congr_deriv
    have e : ⟪a n t,a (n+1+1) t⟫_ℝ = ⟪a (n+1) t,a (n+1) t⟫_ℝ := by
      rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
      have p := symmetry A r 3 ((h.power A 3 n).mem (mem_of_mem_nhds (hu t ht)))
        ((h.power A 3 (n+1)).mem (mem_of_mem_nhds (hu t ht)))
      simpa only [a,pow_succ',Module.End.mul_apply,dual,if_true] using! congrArg Complex.re p.symm
    rw [e,real_inner_self_eq_norm_sq]
    ring
  let g (n : ℕ) := fun t => ‖a n t‖^2 + ‖a n (-t)‖^2
  let p (n : ℕ) := fun t => b n t - b n (-t)
  have dg (n : ℕ) (t) (ht : t ∈ Icc 0 s) : HasDerivAt (g n) (p n t) t := by
    have e := (da n t ⟨by linarith [ht.1],ht.2⟩).norm_sq
    have u := (da n (0-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).norm_sq.comp_const_sub 0 t
    simpa only [g,p,b,zero_add,sub_eq_add_neg] using! e.fun_add u
  have dp (n : ℕ) (t) (ht : t ∈ Icc 0 s) : HasDerivAt (p n) (4 * g (n+1) t) t := by
    have e := db n t ⟨by linarith [ht.1],ht.2⟩
    have u := (db n (0-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).comp_const_sub 0 t
    simpa only [g,p,zero_sub,sub_neg_eq_add,mul_add] using! e.fun_sub u
  have e := grow hs.le g p dg dp (fun n => by simp [p]) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) j 0
  simp only [g,a,Nat.zero_add,neg_zero,pow_zero,Module.End.one_apply,pow_mul] at e
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm j 2,pow_mul]
  refine le_trans ?_ (e.trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (norm_nonneg (f s)) (norm_nonneg (f (-s)))]) (by positivity)

end ClassSpace
end
end TargetReconstruction.Cone

/-! Spatial analyticity on the class from the cone and the time available above each word. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

variable {M} (A : Generators M) {μ : Fin 4}

lemma power_mem (μ : Fin 4) (n : ℕ) {x : M.H} (hx : x ∈ domain M X) :
    (A.D μ ^ n) x ∈ domain M X := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact preserve A _ _ ih

lemma commute_power (r : RightAngles o G) (μ ν : Fin 4) (n : ℕ) {x : M.H} (hx : x ∈ domain M X) :
    A.D ν ((A.D μ ^ n) x) = (A.D μ ^ n) (A.D ν x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,commute A r ν μ (power_mem A μ n hx),ih]

lemma power_bound (r : RightAngles o G) (b : Bound A X) (hm : μ ≠ 3) (n : ℕ) {x : M.H} (hx : x ∈ domain M X) :
    ‖(A.D μ ^ n) x‖ ≤ ‖(A.D 3 ^ n) x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := power_mem A μ n hx
    let i : Fin 3 := ⟨μ.val,by have h3 : μ.val ≠ 3 := fun h => hm (Fin.ext h); omega⟩
    have e : ‖A.D μ ((A.D μ ^ n) x)‖ ^ 2 ≤ ‖A.D 3 ((A.D μ ^ n) x)‖ ^ 2 :=
      (Finset.single_le_sum (f := fun i : Fin 3 => ‖A.D i.castSucc ((A.D μ ^ n) x)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (b _ h)
    rw [commute_power A r μ 3 n hx] at e
    rw [pow_succ' (A.D μ),pow_succ (A.D 3),Module.End.mul_apply,Module.End.mul_apply]
    exact (le_of_sq_le_sq e (norm_nonneg _)).trans (ih (preserve A 3 _ hx))

include A in
lemma norm_const (r : RightAngles o G) (hm : μ ≠ 3) {f : ℝ → M.H} (h : Orbit M μ Set.univ f) (s : ℝ) :
    ‖f s‖ = ‖f 0‖ := by
  have hd (t : ℝ) : HasDerivAt (fun u => ⟪f u,f u⟫_ℂ) 0 t := by
    have p := h.deriv A (s := t) univ_mem
    have ht := h.mem (s := t) (Set.mem_univ _)
    have e := symmetry A r μ ht ht
    rw [dual,if_neg hm,LinearMap.neg_apply,inner_neg_right] at e
    exact (p.inner ℂ p).congr_deriv (by rw [e,add_neg_cancel])
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  have p := congrArg Complex.re e
  simp only [inner_self_eq_norm_sq_to_K] at p
  change ((‖f s‖ : ℂ) ^ 2).re = ((‖f 0‖ : ℂ) ^ 2).re at p
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at p
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp p

lemma iterated {f : ℝ → M.H} (h : Orbit M μ Set.univ f) (n : ℕ) :
    iteratedDeriv n f = fun t => (A.D μ ^ n) (f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,pow_succ']
    exact funext fun t => ((h.power A μ n).deriv A (s := t) univ_mem).deriv

include A in
lemma analytic_vector (r : RightAngles o G) (b : Bound A X) (hm : μ ≠ 3)
    {w : PWord V} (hw : InClass X w) (s : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => M.vec (shift (t • axis μ) w)) s := by
  let f := fun t : ℝ => M.vec (shift (t • axis μ) w)
  have h : Orbit M μ Set.univ f := .word w fun t _ => spatial hm t hw.1
  let g := fun t : ℝ => M.vec (shift (t • axis 3) w)
  let U := {t : ℝ | Ready (shift (t • axis 3) w)}
  have hg : Orbit M 3 U g := .word w fun _ ht => ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (show U ∈ 𝓝 0 from ready_near 3 hw.1)
  have hu : ∀ t ∈ Set.Icc (-(ε/2)) (ε/2), U ∈ 𝓝 t := by
    intro t ht
    apply mem_of_superset (Metric.isOpen_ball.mem_nhds (x := t) ?_) he
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have diffable (n) : Differentiable ℝ (iteratedDeriv n f) := by
    rw [iterated A h]
    exact fun t => ((h.power A μ n).deriv A (s := t) univ_mem).differentiableAt
  refine analytic_bound diffable (inv_pos.mpr (half_pos hε)) (C := ‖g (ε/2)‖ + ‖g (-(ε/2))‖) ?_ s
  intro n t
  rw [iterated A h]
  have hp := energy A r hg (half_pos hε) hu n
  have z : f 0 = M.vec w := by simp [f,shift_zero]
  have z' : g 0 = M.vec w := by simp [g,shift_zero]
  rw [z'] at hp
  refine (norm_const A r hm (h.power A μ n) t).le.trans ?_
  rw [z]
  exact (power_bound A r b hm n (gen M hw)).trans hp

end ClassSpace
open ClassSpace PointModel
attribute [local instance] Model.normed Model.inner Model.complete

/-- N15. The cone on either half of the correlation implies spatial analyticity. -/
theorem analyticNode : AnalyticNode := by
  intro V _ _ o G d r _ model X _ cone a b ha hb h μ hm
  obtain ⟨M⟩ := model
  obtain ⟨A⟩ := generators M r
  have B := (cone_iff A r).mp cone
  have e : (fun s : ℝ => corr G (refl o a ++ shift (s • axis μ) b)) =
      fun s : ℝ => ⟪M.vec a,M.vec (shift (s • axis μ) b)⟫_ℂ :=
    funext fun s => (M.vec_vec _ _ ha (spatial hm s hb)).symm
  rw [e]
  intro s _
  rcases h with h | h
  · have p : (fun t : ℝ => ⟪M.vec a,M.vec (shift (t • axis μ) b)⟫_ℂ) =
        fun t : ℝ => conj ⟪M.vec b,M.vec (shift (-t • axis μ) a)⟫_ℂ := by
      funext t
      rw [inner_conj_symm,space_pair M r hm _ ha hb,neg_neg]
    rw [p]
    exact (conjCLE.toContinuousLinearMap.analyticAt _).comp
      ((((innerSL ℂ (M.vec b)).restrictScalars ℝ).analyticAt _).comp
        ((analytic_vector A r B hm ⟨ha,h⟩ (-s)).comp (analyticAt_id.neg)))
  · exact (((innerSL ℂ (M.vec a)).restrictScalars ℝ).analyticAt _).comp
      (analytic_vector A r B hm ⟨hb,h⟩ s)

end
end TargetReconstruction.Cone
