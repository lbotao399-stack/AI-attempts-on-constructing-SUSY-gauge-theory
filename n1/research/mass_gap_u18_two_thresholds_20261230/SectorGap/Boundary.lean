import LatticeGap.Checks.NotZero

/-!
# Finite differences inside a tube

A difference in each slot kills unknown sector means on the boundary.
Moving those differences from the analytic kernel to compact test
functions requires only a finite sum and real translations.
-/

noncomputable section

open scoped Topology InnerProductSpace
open Filter MeasureTheory Complex Set GoT LatticeGap

namespace SectorGap

abbrev ConfigR (k : ℕ) := Fin k → E4
abbrev ConfigC (k : ℕ) := Fin k → Fin 4 → ℂ
abbrev TubeFun (k : ℕ) := ConfigC k → ℂ
abbrev Tests (k : ℕ) := Fin k → Test

variable {k : ℕ} {F : TubeFun k} {h : Tests k}

def weigh (h : Tests k) (x : ConfigR k) : ℂ := ∏ j, h j (x j)

def probe (p : ConfigR k → ConfigC k) (F : TubeFun k) (h : Tests k) : ℂ :=
  ∫ x, F (p x) * weigh h x

def approach (ε : ℝ) (x : ConfigR k) := pt x (ε * I)

/-- Boundary on products of compactly supported test functions. -/
structure Boundary (F : TubeFun k) (L : Tests k → ℂ) : Prop where
  diff : DifferentiableOn ℂ F (tube k)
  lim : ∀ h : Tests k, (∀ j, HasCompactSupport (h j)) →
    Tendsto (fun ε => probe (approach ε) F h) (𝓝[>] 0) (𝓝 (L h))

variable {T : Theory}

def word (T : Theory) (V : Fin k → T.L) (h : Tests k) : ℂ :=
  ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω : T.H)⟫_ℂ

theorem boundary {V : Fin k → T.L} (c : Continues T V F) : Boundary F (word T V) := by
  refine ⟨c.1, fun g hg => ?_⟩
  have e (x : ConfigR k) (ε : ℝ) :
      (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) = approach ε x := by
    funext j μ
    by_cases a : μ = 0
    · simp [approach, pt, a]; ring
    · simp [approach, pt, a]
  simpa only [e, probe, weigh, word] using c.2 g hg

theorem weigh_cont (h : Tests k) : Continuous (weigh h) :=
  continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)

theorem weigh_supp (hh : ∀ j, HasCompactSupport (h j)) : HasCompactSupport (weigh h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun j => (hh j).isCompact) fun x hx j _ => subset_tsupport _ fun h' => hx ?_
  exact Finset.prod_eq_zero (Finset.mem_univ j) h'

theorem strip_int (d : DifferentiableOn ℂ F (tube k)) (hh : ∀ j, HasCompactSupport (h j))
    {ε : ℝ} (he : 0 < ε) : Integrable fun x => F (approach ε x) * weigh h x := by
  refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ (weigh_cont h))
    (HasCompactSupport.mul_left (weigh_supp hh))
  exact d.continuousOn.comp_continuous
    (pt_cont.comp (f := fun x : ConfigR k => (x, (ε * I : ℂ))) (by fun_prop))
    fun x => pt_mem x (by simpa [upper] using he)

theorem ordered_int (d : DifferentiableOn ℂ F (tube k)) (hh : TimeOrdered h) :
    Integrable fun x => F (euclid x) * weigh h x := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x => ?_)
    (HasCompactSupport.mul_left (weigh_supp hh.1))
  by_cases hx : ∀ j, x j ∈ tsupport (h j)
  · have hu := euclid_mem (x := x) (fun i j hij => hh.2 i j hij _ (hx i) _ (hx j))
    have c : Continuous (euclid (k := k)) := by
      refine continuous_pi fun j => continuous_pi fun μ => ?_
      by_cases hμ : μ = 0 <;> simp only [euclid, hμ, if_true, if_false] <;> fun_prop
    exact ((d.continuousOn.continuousAt (tube_open.mem_nhds hu)).comp c.continuousAt).mul
      (weigh_cont h).continuousAt
  · push_neg at hx
    obtain ⟨j, hj⟩ := hx
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(continuous_apply j (π := fun _ : Fin k => E4)).continuousAt
      ((isClosed_tsupport (h j)).isOpen_compl.mem_nhds hj)] with y hy
    have z : weigh h y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport hy)
    simp [z]

/-- Translations act on the real parts and may be different in every slot. -/
def shift (u : ConfigR k) (z : ConfigC k) : ConfigC k :=
  fun j μ => z j μ + (u j μ : ℂ)

theorem shift_mem (u : ConfigR k) {z : ConfigC k} (hz : z ∈ tube k) : shift u z ∈ tube k := by
  intro i j hij
  simpa [shift] using hz i j hij

def step (b : E4) (t : Bool) := if t then b else 0

def sign (t : Bool) : ℂ := if t then -1 else 1

def mix (b : E4) (F : TubeFun k) (z : ConfigC k) : ℂ :=
  ∑ s : Fin k → Bool, (∏ i, sign (s i)) * F (shift (step b ∘ s) z)

def delta (b : E4) (f : Test) : Test := f - LatticeGap.Zero.mv b f

theorem delta_val (b : E4) (f : Test) (x : E4) : delta b f x = f x - f (x - b) := rfl

theorem delta_supp (b : E4) {f : Test} (hf : HasCompactSupport f) :
    HasCompactSupport (delta b f) := by
  exact hf.comp₂_left (m := fun x y : ℂ => x - y) (LatticeGap.Zero.mv_supp b hf) (sub_self _)

theorem mix_diff (d : DifferentiableOn ℂ F (tube k)) (b : E4) :
    DifferentiableOn ℂ (mix b F) (tube k) := by
  unfold mix
  refine DifferentiableOn.sum fun s _ => DifferentiableOn.const_mul ?_ _
  have a : Differentiable ℂ (shift (step b ∘ s)) := by
    unfold shift
    fun_prop
  exact d.comp a.differentiableOn fun z hz => shift_mem _ hz

theorem weigh_delta (b : E4) (h : Tests k) (x : ConfigR k) :
    weigh (delta b ∘ h) x = ∑ s : Fin k → Bool,
      (∏ i, sign (s i)) * weigh (fun i => LatticeGap.Zero.mv (step b (s i)) (h i)) x := by
  have e (i) : delta b (h i) (x i) =
      ∑ t : Bool, sign t * LatticeGap.Zero.mv (step b t) (h i) (x i) := by
    simp [Fintype.sum_bool, delta_val, sign, step, LatticeGap.Zero.mv_apply, sub_eq_add_neg, add_comm]
  simp only [weigh, Function.comp_apply, e, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- A translation identity for real or Euclidean insertions. The required
integrability is explicit because the functions need only be defined in
the time-ordered region. -/
theorem move_differences (p : ConfigR k → ConfigC k) (b : E4)
    (cov : ∀ (s : Fin k → Bool) x, p (x + step b ∘ s) = shift (step b ∘ s) (p x))
    (l : ∀ s : Fin k → Bool, Integrable fun x =>
      F (shift (step b ∘ s) (p x)) * weigh h x)
    (r : ∀ s : Fin k → Bool, Integrable fun x =>
      F (p x) * weigh (fun i => LatticeGap.Zero.mv (step b (s i)) (h i)) x) :
    probe p (mix b F) h = probe p F (delta b ∘ h) := by
  let w (s : Fin k → Bool) := ∏ i, sign (s i)
  have rl (s : Fin k → Bool) :
      (∫ x, F (p x) * weigh (fun i => LatticeGap.Zero.mv (step b (s i)) (h i)) x) =
        ∫ x, F (shift (step b ∘ s) (p x)) * weigh h x := by
    rw [← integral_add_right_eq_self _ (step b ∘ s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [cov, weigh, LatticeGap.Zero.mv_apply]
  unfold probe mix
  simp_rw [weigh_delta, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [integral_finset_sum _ (fun s _ => (l s).const_mul (w s))]
  have sw (x : ConfigR k) (s : Fin k → Bool) (z : ℂ) :
      F (p x) * ((∏ i, sign (s i)) * z) = (∏ i, sign (s i)) * (F (p x) * z) := mul_left_comm _ _ _
  simp_rw [sw]
  rw [integral_finset_sum _ (fun s _ => (r s).const_mul (w s))]
  simp_rw [integral_const_mul, rl]

theorem shifted_support {f : Test} {b x : E4} (hx : x ∈ tsupport (LatticeGap.Zero.mv b f)) :
    x - b ∈ tsupport f :=
  closure_minimal (s := Function.support (LatticeGap.Zero.mv b f))
    (t := (fun u : E4 => u - b) ⁻¹' tsupport f)
    (fun _ hy => subset_tsupport f hy) ((isClosed_tsupport f).preimage (by fun_prop)) hx

theorem shifted_order (hh : TimeOrdered h) {u : ConfigR k} (hu : ∀ i, u i 0 = 0) :
    TimeOrdered (fun i => LatticeGap.Zero.mv (u i) (h i)) := by
  refine ⟨fun i => LatticeGap.Zero.mv_supp _ (hh.1 i), fun i j hlt x hx y hy => ?_⟩
  simpa [hu] using hh.2 i j hlt _ (shifted_support hx) _ (shifted_support hy)

theorem delta_order (hh : TimeOrdered h) {b : E4} (hb : b 0 = 0) : TimeOrdered (delta b ∘ h) := by
  have split {f : Test} {x : E4} (hx : x ∈ tsupport (delta b f)) :
      ∃ y ∈ tsupport f, y 0 = x 0 := by
    have e : x ∈ tsupport f ∪ tsupport (LatticeGap.Zero.mv b f) := by
      refine closure_minimal (s := Function.support (delta b f)) ?_
        ((isClosed_tsupport _).union (isClosed_tsupport _)) hx
      intro y hy
      by_cases h : f y = 0
      · refine Or.inr (subset_tsupport _ ?_)
        exact fun z => hy (by change f y - LatticeGap.Zero.mv b f y = 0; rw [h, z, sub_zero])
      · exact Or.inl (subset_tsupport _ h)
    rcases e with e | e
    · exact ⟨x, e, rfl⟩
    · exact ⟨x - b, shifted_support e, by simp [hb]⟩
  refine ⟨fun i => delta_supp _ (hh.1 i), fun i j hij x hx y hy => ?_⟩
  obtain ⟨x', hx', ex⟩ := split hx
  obtain ⟨y', hy', ey⟩ := split hy
  rw [← ex, ← ey]
  exact hh.2 i j hij _ hx' _ hy'

theorem probe_mix (d : DifferentiableOn ℂ F (tube k)) (hh : TimeOrdered h)
    {b : E4} (hb : b 0 = 0) :
    probe euclid (mix b F) h = probe euclid F (delta b ∘ h) := by
  have z (s : Fin k → Bool) (i) : (step b ∘ s) i 0 = 0 := by
    cases e : s i <;> simp [step, e, hb]
  refine move_differences euclid b (fun s x => ?_) (fun s => ?_) (fun s => ?_)
  · funext j μ
    by_cases hm : μ = 0
    · subst μ
      simp only [euclid, if_true, shift, Pi.add_apply, PiLp.add_apply, z, add_zero,
        Complex.ofReal_zero]
    · simp [euclid, shift, hm]
  · have dh : DifferentiableOn ℂ (fun z => F (shift (step b ∘ s) z)) (tube k) :=
      d.comp (show Differentiable ℂ (shift (step b ∘ s)) by unfold shift; fun_prop).differentiableOn
        (fun _ hz => shift_mem _ hz)
    exact ordered_int dh hh
  · exact ordered_int d (shifted_order hh (z s))

variable {L : Tests k → ℂ}

theorem Boundary.mix_boundary (a : Boundary F L) (b : E4) :
    Boundary (mix b F) (fun h => L (delta b ∘ h)) := by
  refine ⟨mix_diff a.diff b, fun g hg => ?_⟩
  refine (a.lim _ (fun j => delta_supp b (hg j))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  symm
  refine move_differences (approach ε) b (fun s x => ?_) (fun s => ?_) (fun s => ?_)
  · funext j μ
    simp [approach, pt, shift]; ring
  · have d : DifferentiableOn ℂ (fun z => F (shift (step b ∘ s) z)) (tube k) :=
      a.diff.comp (show Differentiable ℂ (shift (step b ∘ s)) by unfold shift; fun_prop).differentiableOn
        (fun _ hz => shift_mem _ hz)
    exact strip_int d hg he
  · exact strip_int a.diff (fun i => LatticeGap.Zero.mv_supp _ (hg i)) he

theorem Boundary.add {G : TubeFun k} {M : Tests k → ℂ} (a : Boundary F L) (b : Boundary G M) :
    Boundary (fun z => F z + G z) (fun h => L h + M h) := by
  refine ⟨a.diff.add b.diff, fun g hg => ((a.lim g hg).add (b.lim g hg)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε he
  simp only [probe, add_mul, integral_add (strip_int a.diff hg he) (strip_int b.diff hg he)]

theorem Boundary.unique {G : TubeFun k} (a : Boundary F L) (b : Boundary G L) :
    EqOn F G (tube k) := by
  intro z hz
  refine sub_eq_zero.mp (tube_unique (D := fun z => F z - G z)
    (a.diff.sub b.diff) (fun g hg => ?_) hz)
  have l := (a.lim g hg).sub (b.lim g hg)
  rw [sub_self] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  unfold probe
  rw [← integral_sub (strip_int a.diff hg he) (strip_int b.diff hg he)]
  exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)

end SectorGap
