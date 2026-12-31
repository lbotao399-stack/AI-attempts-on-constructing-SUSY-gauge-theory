import TargetReconstruction.Cone.Order
import TargetReconstruction.Cone.VarFlux
import TargetReconstruction.Cone.Times
import TargetReconstruction.Cone.Mass
import TargetReconstruction.Cone.Steps
import TargetReconstruction.Cone.PowerBoundForm
import TargetReconstruction.FluxInputs.JumpRamp
import TargetReconstruction.FluxInputs.JumpWeights

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

abbrev E := Fin 3 → ℝ
abbrev Site (R : ℕ) := Fin 3 → Fin R
abbrev Config (k : ℕ) := Fin k → Space
abbrev ramp := Flux.Jump.rise (-1/8) (1/8)
abbrev pulse := deriv ramp
abbrev core : E → ℝ := Mass.inner.normed volume
abbrev cover (R : ℕ) := wide core Mass.outer R
abbrev lattice {R : ℕ} (p : Site R) := Flux.Jump.mk 0 fun i => ((p i : ℕ) : ℝ)
abbrev move {R k : ℕ} (p : Site R) (x : Config k) := fun i => x i + lattice p
theorem pulseBump : TimeBump pulse := by
  refine ⟨⟨(contDiff_infty_iff_deriv.mp (Flux.Jump.rise_smooth _ _)).2, isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (Flux.Jump.rise_supp (by norm_num : (-1:ℝ)/8 < 1/8))⟩, fun s hs => ?_⟩
  obtain ⟨h,h'⟩ := Flux.Jump.rise_supp (by norm_num : (-1:ℝ)/8 < 1/8) hs
  rw [abs_lt]; constructor <;> linarith
theorem coreBump : Bump core := ⟨Mass.inner.contDiff_normed, Mass.inner.hasCompactSupport_normed⟩
theorem outerBump : Bump (⇑Mass.outer) := ⟨Mass.outer.contDiff, Mass.outer.hasCompactSupport⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {J : Fin 4 → V} {D : Module.End ℂ V}
  {k R : ℕ} {u : Fin k → V} {x : Config k} {t T : ℝ}
  {η : Fin k → ℝ → ℝ} {g : Fin k → E → ℝ}

def kernel (η : Fin k → ℝ → ℝ) (g : Fin k → E → ℝ) (t : ℝ) (x : Config k) : ℝ :=
  ∏ i, t⁻¹ * η i (x i 3 / t) * g i (Flux.Jump.sp (x i))

def face (G : Points V) (v : V) (u : Fin k → V) (R : ℕ) (t : ℝ) (x : Config k) (T : ℝ) :=
  ∫ y : Space, plate pulse t (cover R) (y - T • axis 3) * G (k+1) (Fin.cons y x) (Fin.cons v u)

def jump (G : Points V) (J : Fin 4 → V) (u : Fin k → V) (R : ℕ) (t : ℝ) (x : Config k) (T : ℝ) :=
  face G (J 3) u R t x T - face G (J 3) u R t x (-T)

def pair (G : Points V) (a b : FWord V) (T : ℝ) :=
  fcorr G (fmove ((T/2) • axis 3) a ++ fmove (Heat.back (T/2)) b)

abbrev plateWord (J : Fin 4 → V) := currentWord J pulse core Mass.outer

def mean (G : Points V) (J : Fin 4 → V) (u : Fin k → V) (η : Fin k → ℝ → ℝ) (g : Fin k → E → ℝ)
    (R : ℕ) (t T : ℝ) :=
  ((R:ℂ)^3)⁻¹ * ∑ p, (pair G (plateWord J R t ()) (thinWord u η g R t p) T +
    pair G (thinWord u η g R t p) (plateWord J R t ()) T)

def Pure (o : Ops V) (G : Points V) (D : Module.End ℂ V) :=
  ∀ k (u : Fin k → V) (x : Config k), Injective x → (∀ i, x i 3 = 0) → OddLabels o u → Words.total o G D x u = 0

def Near (f : Config k → ℂ) (z : ℂ) (K : Set (Config k)) (η : Fin k → ℝ → ℝ) (g : Fin k → E → ℝ) :=
  IsCompact K ∧ (∀ x ∈ K, Injective x) ∧ Profiles η g ∧
  ∃ a > (0:ℝ), ∀ t, 0 < t → t ≤ a →
    Integrable (kernel η g t) ∧ (∀ x, 0 ≤ kernel η g t x) ∧ (∫ x, kernel η g t x) = 1 ∧
    ∀ x, kernel η g t x ≠ 0 → x ∈ K ∧ (∀ i, |x i 3| < t/4) ∧ ‖f x - z‖ ≤ ‖z‖/2

def Faces (G : Points V) (J : Fin 4 → V) (u : Fin k → V) (f : Config k → ℂ) (K : Set (Config k)) :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, 0 < t → (1 + 4*((n+1:ℕ):ℝ))*t ≤ 1 →
    ∀ p : Site R, ∀ x ∈ K, (∀ i, |x i 3| < t/4) →
      ‖Times.L t (n+1) (jump G J u R t (move p x)) t - f x‖ ≤ C * R^3 * t^(n+1)

def Transfer (G : Points V) (J : Fin 4 → V) (u : Fin k → V) (η : Fin k → ℝ → ℝ) (g : Fin k → E → ℝ) :=
  ∀ R : ℕ, 1 ≤ R → ∀ t, 0 < t → ∀ T, t ≤ T → ∀ p : Site R,
    Integrable (fun x => kernel η g t x • jump G J u R t (move p x) T) ∧
    (∫ x, kernel η g t x • jump G J u R t (move p x) T) =
      pair G (plateWord J R t ()) (thinWord u η g R t p) T +
      pair G (thinWord u η g R t p) (plateWord J R t ()) T

abbrev A (o : Ops V) (G : Points V) (J : Fin 4 → V) (R : ℕ) (t : ℝ) :=
  gram o G (plateWord J R t)
abbrev B (o : Ops V) (G : Points V) (u : Fin k → V) (η : Fin k → ℝ → ℝ) (g : Fin k → E → ℝ)
    (R : ℕ) (t T : ℝ) := ((R:ℂ)^6)⁻¹ * gram o G (thinWord u η g R t) T

def Schwarz (a b m : ℕ → ℝ → ℝ → ℂ) :=
  ∀ R : ℕ, 1 ≤ R → ∀ t, 0 < t → ∀ T, t ≤ T → ‖m R t T‖ ≤ 2 * √(‖a R t t‖ * ‖b R t t‖)

def Lower (m : ℕ → ℝ → ℝ → ℂ) (z : ℂ) :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ a > (0:ℝ), ∀ᶠ R : ℕ in atTop, ∀ t, 0 < t → t ≤ a →
    ‖z‖/2 ≤ ‖Times.L t (n+1) (m R t) t‖ + C * R^3 * t^(n+1)

/-- The seven steps from the flux and the two estimates to the identity. -/
theorem assemble (W : WordsNode)
    (parity : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) d D,
      RightAngles o G → VarLaws o G d D → Pure o G D →
      ∀ w, Apart w → (∀ e ∈ w, e.2 3 = 0) → wardSum o G D w = 0)
    (near : ∀ (k : ℕ) (f : Config k → ℂ) (x : Config k), Injective x → (∀ i, x i 3 = 0) → ContinuousAt f x → f x ≠ 0 →
      ∃ K η g, Near f (f x) K η g)
    (faces : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) d J D,
      RightAngles o G → Derives G d → FarBounded G → Flows o G d J D →
      ∀ k (u : Fin k → V) K, IsCompact K → (∀ x ∈ K, Injective x) → Faces G J u (fun x => Words.total o G D x u) K)
    (transfer : WordsNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) d J D,
      RightAngles o G → Flows o G d J D → ∀ k (u : Fin k → V) η g, OddLabels o u → Profiles η g → Transfer G J u η g)
    (schwarz : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) J, RightAngles o G →
      ∀ k (u : Fin k → V) η g, Profiles η g → Schwarz (A o G J) (B o G u η g) (mean G J u η g))
    (lower : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (G : Points V) J k (u : Fin k → V) η g f K z,
      Near f z K η g → Faces G J u f K → Transfer G J u η g → Lower (mean G J u η g) z)
    (decay : ∀ a b m z, Small a 1 6 → Small b (-3) 0 → Schwarz a b m → Lower m z → z = 0) : ThinNode := by
  intro V _ _ o G d J D H hd hf F L hA hB
  apply parity V o G d D H L
  intro k u x hx hx0 hu
  by_cases hz : Words.total o G D x u = 0
  · exact hz
  obtain ⟨K,η,g,h⟩ := near k (fun y => Words.total o G D y u) x hx hx0
    (by unfold Words.total; exact tendsto_finsetSum _ fun i _ => (Words.cont H hx _).tendsto) hz
  have hp := h.2.2.1
  exact decay _ _ _ _ (hA _ _ _ pulseBump coreBump outerBump) (hB k u η g hu hp)
    (schwarz V o G J H k u η g hp) (lower V G J k u η g _ K _ h
      (faces V o G d J D H hd hf F k u K h.1 h.2.1) (transfer W V o G d J D H F k u η g hu hp))

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Words
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V}
  {k : ℕ} {u : Fin k → V} {x : Config k}

theorem even_zero (H : RightAngles o G) (L : VarLaws o G d D) (hx : Injective x)
    (e : Fin k → ℂ) (he : ∀ i, o.par (u i) = e i • u i) (h : ∏ i, e i = 1) :
    total o G D x u = 0 := by
  rw [← total_odd L hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  let v := Flux.hit o (oddPart o D) i u
  have hv : o.par ∘ v = fun j => e j • update v i (-v i) j := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [v,Flux.hit,oddPart_odd,he]
    rw [update_of_ne hj,comp_apply]
    by_cases hl : j < i
    · simp only [v,Flux.hit,hl,if_true]
      exact (congrArg o.par (he j)).trans (map_smul _ _ _)
    simp [v,Flux.hit,hj,hl,he]
  have E := parG H hx v
  rw [hv,MultilinearMap.map_smul_univ,h,one_smul,MultilinearMap.map_update_neg,update_eq_self] at E
  change G k x v = 0
  linear_combination -E / 2

/-- Split one label at a time and discard the words of even total parity. -/
theorem parity (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) d D
    (H : RightAngles o G) (L : VarLaws o G d D) (P : Pure o G D) :
    ∀ w, Apart w → (∀ e ∈ w, e.2 3 = 0) → wardSum o G D w = 0 := by
  intro w hw ht
  let x := fun i => (w.get i).2
  have hx : Injective x := inj w hw
  have aux (s : Finset (Fin w.length)) (u : Fin w.length → V)
      (h : ∀ i, i ∉ s → ∃ b, grade o b (u i)) : total o G D x u = 0 := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      choose b hb using fun i => h i (Finset.notMem_empty _)
      let e (i) : ℂ := if b i then -1 else 1
      have he (i) : (e i = 1 ∨ e i = -1) ∧ o.par (u i) = e i • u i := by
        have hi := hb i
        cases hi' : b i <;> simp [Words.grade,e,hi'] at hi ⊢ <;> exact hi
      have hs : (∏ i, e i)^2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun i _ => by rcases (he i).1 with hh|hh <;> simp [hh]
      rcases sq_eq_one_iff.mp hs with he'|he'
      · exact even_zero H L hx e (fun i => (he i).2) he'
      exact P _ u x hx (fun i => ht _ (List.get_mem _ _)) ⟨e,he,he'⟩
    | @insert i s hi ih =>
      suffices total o G D x (update u i (u i)) = 0 by simpa
      apply splitGrade o (fun a => total o G D x (update u i a)) (totalAdd o G D x u i)
      intro a b ha
      refine ih _ fun j hj => ?_
      by_cases e : j = i
      · exact ⟨b,by simpa [e] using ha⟩
      simpa [e] using h j (by simp [hj,e])
  exact aux Finset.univ _ (by simp)

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Metric Flux.Jump
open scoped Topology ContDiff
noncomputable section

theorem mass {k : ℕ} {η : Fin k → ℝ → ℝ} {g : Fin k → E → ℝ}
    (hη : ∀ i, (∫ s, η i s) = 1) (hg : ∀ i, (∫ y, g i y) = 1) {t : ℝ} (ht : 0 < t) :
    (∫ x, kernel η g t x) = 1 := by
  unfold kernel
  rw [volume_pi,integral_fintype_prod_eq_prod (fun i (y : Space) => t⁻¹ * η i (y 3 / t) * g i (sp y))]
  refine Finset.prod_eq_one fun i _ => ?_
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, split_integral _ 0]
  simp only [add_zero,mk_time,sp_mk,ofReal_mul]
  rw [show (volume : Measure (ℝ × E)) = volume.prod volume from rfl,
    integral_prod_mul (fun s => (↑t⁻¹:ℂ) * ↑(η i (s / t))) (fun y => (↑(g i y):ℂ)),integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,hg]
  have e := Measure.integral_comp_inv_smul_of_nonneg volume (η i) ht.le
  simp only [smul_eq_mul, Module.finrank_self, pow_one,hη,mul_one] at e
  simp [div_eq_inv_mul,e,ht.ne']

theorem timeFamily (k : ℕ) :
    ∃ η : Fin k → ℝ → ℝ, (∀ i, TimeBump (η i) ∧ (∫ s, η i s) = 1 ∧ ∀ s, 0 ≤ η i s) ∧
    ∀ i j, i < j → ∀ s ∈ tsupport (η i), ∀ s' ∈ tsupport (η j), s' < s := by
  let a := (32*((k:ℝ)+1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  let c (i : Fin k) := -4 * i.val * a
  let b (i : Fin k) : ContDiffBump (c i) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  have bound (i : Fin k) (s : ℝ) (hs : s ∈ tsupport ((b i).normed volume)) :
      |s - c i| ≤ a := by
    rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,Real.dist_eq] at hs
    exact hs
  refine ⟨fun i => (b i).normed volume, fun i =>
    ⟨⟨⟨(b i).contDiff_normed,(b i).hasCompactSupport_normed⟩,fun s hs => ?_⟩,
      (b i).integral_normed,(b i).nonneg_normed⟩, ?_⟩
  · obtain ⟨l,r⟩ := abs_le.mp (bound i s hs)
    have h : 32*((k:ℝ)+1)*a = 1 := mul_inv_cancel₀ (by positivity)
    have h' := mul_le_mul_of_nonneg_right (show (i.val:ℝ) ≤ k by exact_mod_cast i.isLt.le) ha.le
    dsimp [c] at l r
    rw [abs_lt]
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) ha.le]
  intro i j hij s hs s' hs'
  have l := (abs_le.mp (bound i s hs)).1
  have r := (abs_le.mp (bound j s' hs')).2
  have h := mul_le_mul_of_nonneg_right (show (i.val:ℝ)+1 ≤ j.val by exact_mod_cast (show i.val+1 ≤ j.val from hij)) ha.le
  dsimp [c] at l r
  linarith

theorem smallBox {k : ℕ} {x : Config k} (hx : Injective x) (h0 : ∀ i, x i 3 = 0)
    {δ : ℝ} (hd : 0 < δ) : ∃ a > (0:ℝ), (∀ i j, i ≠ j → 2*a < dist (sp (x i)) (sp (x j))) ∧
    ∀ y : Config k, (∀ i, |y i 3| ≤ a) → (∀ i, dist (sp (y i)) (sp (x i)) ≤ a) → dist y x ≤ δ := by
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*a < dist (sp (x i)) (sp (x j)) := by
    simp only [eventually_all]
    intro i j hij
    have ne : sp (x i) ≠ sp (x j) := by
      intro he
      apply hij
      apply hx
      rw [← mk_sp (x i),← mk_sp (x j),h0,h0,he]
    exact eventually_nhdsWithin_of_eventually_nhds ((continuous_const.mul continuous_id).continuousAt.eventually_lt
      continuousAt_const (by simpa using dist_pos.mpr ne))
  have r : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ∀ p : ℝ × E, dist p (0,sp (x i)) ≤ a → dist (mk p.1 p.2) (x i) ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨e,he,he'⟩ := Metric.continuousAt_iff.mp (mk_cont.continuousAt (x := (0,sp (x i)))) δ hd
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with a ha p hp
    have eq : mk 0 (sp (x i)) = x i := by simpa [h0] using mk_sp (x i)
    simpa [eq] using (he' (hp.trans_lt ha)).le
  obtain ⟨a,⟨ha',ha''⟩,ha⟩ := ((h.and r).and self_mem_nhdsWithin).exists
  refine ⟨a,ha,ha',fun y hy hy' => ?_⟩
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hd.le]
  intro i
  rw [Pi.sub_apply,← dist_eq_norm]
  simpa only [mk_sp] using ha'' i (y i 3,sp (y i)) (by simpa [Prod.dist_eq,Real.dist_eq] using And.intro (hy i) (hy' i))

/-- Choose independent probabilities with ordered times concentrated near the given points. -/
theorem near (k : ℕ) (f : Config k → ℂ) (x : Config k) (hx : Injective x)
    (h0 : ∀ i, x i 3 = 0) (hf : ContinuousAt f x) (hz : f x ≠ 0) : ∃ K η g, Near f (f x) K η g := by
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp ((Words.openInj hx).and
    (hf.eventually (ball_mem_nhds _ (half_pos (norm_pos_iff.mpr hz)))))
  obtain ⟨a,ha,hsep,hloc⟩ := smallBox hx h0 (half_pos hd)
  let b (i : Fin k) : ContDiffBump (sp (x i)) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let g i := (b i).normed volume
  obtain ⟨η,hη,hord⟩ := timeFamily k
  have hh (i) : Bump (g i) := ⟨(b i).contDiff_normed,(b i).hasCompactSupport_normed⟩
  have hd' (i y) (hy : y ∈ tsupport (g i)) : dist y (sp (x i)) ≤ a := by
    unfold g at hy
    rw [ContDiffBump.tsupport_normed_eq, mem_closedBall] at hy
    exact hy
  have hv (y : Config k) (hy : dist y x ≤ δ/2) : Injective y ∧ ‖f y - f x‖ ≤ ‖f x‖/2 := by
    obtain ⟨hy',hy''⟩ := h (mem_ball.mpr (hy.trans_lt (half_lt_self hd)))
    exact ⟨hy', by rw [← dist_eq_norm]; exact (mem_ball.mp hy'').le⟩
  refine ⟨closedBall x (δ/2),η,g,isCompact_closedBall _ _,fun y hy => (hv y hy).1,
    ⟨fun i => ⟨(hη i).1,hh i⟩,hord,?_⟩,a,ha,fun t ht ht' => ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun y hi hj => ?_
    linarith [hsep i j hij,hd' i y hi,hd' j y hj,dist_triangle_left (sp (x i)) (sp (x j)) y,
      dist_comm y (sp (x i)),dist_comm y (sp (x j))]
  have hs (y) (hy : kernel η g t y ≠ 0) : dist y x ≤ δ/2 ∧ ∀ i, |y i 3| < t/4 := by
    have hne (i) : t⁻¹ * η i (y i 3 / t) * g i (sp (y i)) ≠ 0 :=
      fun e => hy (Finset.prod_eq_zero (Finset.mem_univ i) e)
    have hb (i) := small_time (hη i).1 ht (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul (hne i))))
    exact ⟨hloc y (fun i => by linarith [hb i]) (fun i => hd' i _ (subset_tsupport _ (right_ne_zero_of_mul (hne i)))),hb⟩
  have hc : Continuous (kernel η g t) := by
    refine continuous_finsetProd _ fun i _ => (continuous_const.mul ((hη i).1.1.1.continuous.comp (by fun_prop))).mul
      ((hh i).1.continuous.comp (proj.continuous.comp (continuous_apply i)))
  exact ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x (δ/2)) (fun y hy => (hs y hy).1)), fun y => Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) ((hη i).2.2 _)) ((b i).nonneg_normed _),
    mass (fun i => (hη i).2.1) (fun i => (b i).integral_normed) ht,
    fun y hy => ⟨(hs y hy).1,(hs y hy).2,(hv y (hs y hy).1).2⟩⟩

end
end TargetReconstruction.Cone.Thin
