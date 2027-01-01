import TargetReconstruction.Cone.PointsBump

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff ComplexConjugate
noncomputable section

namespace Smearing
open PointLimit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {k l : ℕ}


/-- Keep the first derivative near zero so second derivatives can be added. -/
def Twice (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ d : ℝ → ℂ, (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧ HasDerivAt d z 0

theorem Twice.eq {f z} (h : Twice f z) : iteratedDeriv 2 f 0 = z := by
  obtain ⟨d,hd,hz⟩ := h
  have e : deriv f =ᶠ[𝓝 0] d := hd.mono fun _ ht => ht.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq, hz.deriv]

theorem twice_sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℂ} {z : ι → ℂ}
    (h : ∀ i, Twice (f i) (z i)) : Twice (fun t => ∑ i, f i t) (∑ i, z i) := by
  unfold Twice at h
  choose d hd hz using h
  refine ⟨fun t => ∑ i, d i t, ?_, HasDerivAt.fun_sum fun i _ => hz i⟩
  filter_upwards [eventually_all.mpr hd] with t ht
  exact HasDerivAt.fun_sum fun i _ => ht i

theorem twice_mul {f z} (h : Twice f z) (b : ℂ) : Twice (fun t => b * f t) (b * z) := by
  obtain ⟨d,hd,hz⟩ := h
  exact ⟨fun t => b * d t, hd.mono fun _ ht => ht.const_mul b,hz.const_mul b⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {K : Set E} {F : ℝ → E → ℂ}

def D (F : ℝ → E → ℂ) (t : ℝ) (x : E) := deriv (fun s => F s x) t

omit [MeasurableSpace E] [BorelSpace E] in
theorem smooth_D {t : ℝ} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n+1) (Function.uncurry F) (t,x)) :
    ContDiffAt ℝ n (Function.uncurry (D F)) (t,x) := by
  let f := fun p : ℝ × E => fun s : ℝ => F s p.2
  have h : ContDiffAt ℝ (n+1) (Function.uncurry f) ((t,x),t) :=
    hf.comp (g := Function.uncurry F) (f := fun p : (ℝ × E) × ℝ => (p.2,p.1.2)) _ (by fun_prop)
  exact (h.fderiv (g := Prod.fst) (by fun_prop) le_rfl).clm_apply (contDiffAt_const (c := (1:ℝ)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice {t : ℝ} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n (Function.uncurry F) (t,x)) :
    ContDiffAt ℝ n (fun s => F s x) t :=
  hf.comp (g := Function.uncurry F) (f := fun s => (s,x)) _ (by fun_prop)

theorem deriv_integral (hK : IsCompact K) (t : ℝ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (t,x)) :
    HasDerivAt (fun u => ∫ x in K, F u x ∂ν) (∫ x in K, D F t x ∂ν) t := by
  let U := {p | ContDiffAt ℝ 1 (Function.uncurry F) p}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    ContDiffAt.eventually (show ContDiffAt ℝ 1 (Function.uncurry F) p from hp) (by simp)
  obtain ⟨u,v,hu,_,ht,hv,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) hK op
    (by rintro ⟨s,x⟩ ⟨hs,hx⟩; obtain rfl : s = t := hs; exact hf x hx)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (ht rfl))
  let B := Metric.closedBall t r
  have hb : B ∈ 𝓝 t := Metric.closedBall_mem_nhds _ hr
  have c (s) (hs : s ∈ B) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (Function.uncurry F) (s,x) :=
    sub (show (s,x) ∈ u ×ˢ v from ⟨hr' hs,hv hx⟩)
  have dc : ContinuousOn (Function.uncurry (D F)) (B ×ˢ K) :=
    fun p hp => (smooth_D (n := 0) (c _ hp.1 _ hp.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t r).prod hK).exists_bound_of_continuousOn dc
  have hi (s) (hs : s ∈ B) : IntegrableOn (F s) K ν := by
    apply ContinuousOn.integrableOn_compact hK
    exact fun x hx => (((c s hs x hx).continuousAt).comp
      (f := fun y => (s,y)) (by fun_prop)).continuousWithinAt
  have hi' : IntegrableOn (D F t) K ν := (dc.comp (f := fun x => (t,x))
    (by fun_prop) (fun _ hx => ⟨mem_of_mem_nhds hb,hx⟩)).integrableOn_compact hK
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D F)
    (bound := fun _ => C) hb ((eventually_mem_set.mpr hb).mono fun s hs => (hi s hs).1)
    (hi t (mem_of_mem_nhds hb)) hi'.1 ?_ (integrableOn_const hK.measure_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => hC (s,x) ⟨hs,hx⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => ((slice (n := 1) (c s hs x hx)).differentiableAt (by simp)).hasDerivAt

/-- Local smoothness along a compact set suffices to differentiate the integral twice. -/
theorem twice_integral (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 (Function.uncurry F) (0,x)) :
    Twice (fun u => ∫ x in K, F u x ∂ν) (∫ x in K, iteratedDeriv 2 (fun t => F t x) 0 ∂ν) ∧
    ContinuousOn (fun x => iteratedDeriv 2 (fun t => F t x) 0) K := by
  have d (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (Function.uncurry (D F)) (0,x) :=
    smooth_D (n := 1) (hf x hx)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  refine ⟨⟨_,?_,deriv_integral hK _ d⟩,fun x hx => ?_⟩
  · let U := {p | ContDiffAt ℝ 2 (Function.uncurry F) p}
    have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
      ContDiffAt.eventually (show ContDiffAt ℝ 2 (Function.uncurry F) p from hp) (by simp)
    obtain ⟨u,v,hu,_,ht,hv,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hK op
      (by rintro ⟨s,x⟩ ⟨hs,hx⟩; obtain rfl : s = 0 := hs; exact hf x hx)
    filter_upwards [hu.mem_nhds (ht rfl)] with t h
    exact deriv_integral hK t fun x hx =>
      (show ContDiffAt ℝ 2 (Function.uncurry F) (t,x) from sub ⟨h,hv hx⟩).of_le (by norm_num)
  · exact ((smooth_D (n := 0) (d x hx)).continuousAt.comp
      (f := fun y => ((0:ℝ),y)) (by fun_prop)).continuousWithinAt

end

section
variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

def massOf (ν : Measure E) (q : SimpleFunc E E) (x : E) : ℂ := (ν.real (q ⁻¹' {x}) : ℂ)

theorem sample_eq (ν : Measure E) [IsFiniteMeasure ν] (q : SimpleFunc E E) (f : E → ℂ) :
    (∫ x, f (q x) ∂ν) = ∑ x : q.range, massOf ν q x * f x := by
  classical
  have h : (fun x => f (q x)) = fun x =>
      ∑ y : q.range, (q ⁻¹' {(y:E)}).indicator (fun _ => f y) x := by
    funext x
    rw [Fintype.sum_eq_single (⟨q x,q.mem_range_self x⟩ : q.range)]
    · simp
    · intro y hy
      exact Set.indicator_of_notMem (fun he => hy (Subtype.ext (Eq.symm he))) _
  rw [h, integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => by rw [integral_indicator_const _ (q.measurableSet_preimage _),Complex.real_smul]; rfl
  · exact fun i _ => (integrable_const _).indicator (q.measurableSet_preimage _)

theorem sample_pair (ν : Measure E) (μ : Measure F) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (q : SimpleFunc E E) (p : SimpleFunc F F) (f : E × F → ℂ) :
    (∫ z, f (q z.1, p z.2) ∂ν.prod μ) =
      ∑ x : q.range, ∑ y : p.range, massOf ν q x * massOf μ p y * f (x,y) := by
  have hi : Integrable (fun z : E × F => f (q z.1,p z.2)) (ν.prod μ) :=
    (((q.comp Prod.fst measurable_fst).pair (p.comp Prod.snd measurable_snd)).map f).integrable_of_isFiniteMeasure
  rw [integral_prod _ hi, sample_eq ν q (fun x => ∫ y, f (x,p y) ∂μ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sample_eq μ p (fun y => f (x,y)), Finset.mul_sum]
  simp only [mul_assoc]

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [Zero E]
  [MetricSpace F] [BorelSpace F] [SecondCountableTopology F] [Zero F]

open Classical in
def sample (K : Set E) (m : ℕ) : SimpleFunc E E :=
  if h : K.Nonempty then SimpleFunc.approxOn id measurable_id K h.choose h.choose_spec m
  else SimpleFunc.const E 0

theorem sample_mem {K : Set E} {x : E} (hx : x ∈ K) (m : ℕ) : sample K m x ∈ K := by
  rw [sample,dif_pos (show K.Nonempty from ⟨x,hx⟩)]
  exact SimpleFunc.approxOn_mem ..

theorem sample_lim {K : Set E} {x : E} (hx : x ∈ K) : Tendsto (fun m => sample K m x) atTop (𝓝 x) := by
  have h : K.Nonempty := ⟨x,hx⟩
  simp only [sample,dif_pos h]
  exact SimpleFunc.tendsto_approxOn measurable_id h.choose_spec (x := x) (subset_closure hx)

/-- Use independent samples in each factor, with a common refinement index. -/
theorem quadrature (ν : Measure E) (μ : Measure F) [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    [SigmaFinite ν] [SigmaFinite μ] {K : Set E} {L : Set F} (hK : IsCompact K) (hL : IsCompact L)
    {f : E × F → ℂ} (hf : ContinuousOn f (K ×ˢ L)) :
    Tendsto (fun n => ∑ x : (sample K n).range, ∑ y : (sample L n).range,
      massOf (ν.restrict K) (sample K n) x * massOf (μ.restrict L) (sample L n) y * f (x,y))
      atTop (𝓝 (∫ z in K ×ˢ L, f z ∂ν.prod μ)) := by
  letI : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := ν)⟩
  letI : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hL.measure_lt_top (μ := μ)⟩
  have ck := hK.prod hL
  obtain ⟨C,hC⟩ := ck.exists_bound_of_continuousOn hf
  let q (n : ℕ) := ((sample K n).comp (@Prod.fst E F) measurable_fst).pair
    ((sample L n).comp Prod.snd measurable_snd)
  have hq (n) (z : E × F) (hz : z ∈ K ×ˢ L) : q n z ∈ K ×ˢ L := ⟨sample_mem hz.1 n,sample_mem hz.2 n⟩
  simp_rw [← sample_pair, Measure.prod_restrict]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((q n).map f).aestronglyMeasurable) (integrableOn_const ?_) ?_ ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hK.measure_lt_top.ne hL.measure_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem ck.measurableSet] with z hz
    exact hC _ (hq n z hz)
  · filter_upwards [ae_restrict_mem ck.measurableSet] with z hz
    apply (hf z hz).tendsto.comp (f := fun n => q n z)
    exact tendsto_nhdsWithin_iff.mpr ⟨(sample_lim hz.1).prodMk_nhds (sample_lim hz.2),
      Eventually.of_forall fun n => hq n z hz⟩

end

abbrev Letters (V : Type) (k : ℕ) := Fin k → V × Test
abbrev Config (k : ℕ) := Fin k → Space

def box (a : Letters V k) : Set (Config k) := Set.univ.pi fun i => tsupport (a i).2
def weight (a : Letters V k) (x : Config k) := ∏ i, (a i).2 (x i)
def point (a : Letters V k) (x : Config k) : PWord V := List.ofFn fun i => ((a i).1,x i)
def joint (x : Config k) (y : Config l) (u : Space) : Config (k+l) :=
  Fin.append (fun i => flip (x i.rev)) (fun i => y i + u)

variable {a : Letters V k} {b : Letters V l}

omit [AddCommGroup V] [Module ℂ V] in
theorem compact (ha : TargetReconstruction.Past (List.ofFn a)) : IsCompact (box a) :=
  isCompact_univ_pi fun i => ha.1.1 (a i) (List.mem_ofFn.mpr ⟨_,rfl⟩)

omit [AddCommGroup V] [Module ℂ V] in
theorem weight_zero {x : Config k} (hx : x ∉ box a) : weight a x = 0 := by
  by_contra h
  exact hx fun i _ => subset_tsupport _ fun e => h (Finset.prod_eq_zero (Finset.mem_univ i) e)

omit [AddCommGroup V] [Module ℂ V] in
theorem ready (ha : TargetReconstruction.Past (List.ofFn a)) {x : Config k} (hx : x ∈ box a) :
    Ready (point a x) := by
  have hi : StrictAnti (fun i => x i 3) := fun i j hij =>
    List.pairwise_ofFn.mp ha.1.2 hij _ (hx _ trivial) _ (hx _ trivial)
  refine ⟨?_,?_,List.pairwise_ofFn.mpr fun i j hij => (hi hij).le⟩
  · simp only [Apart,places,point,List.map_ofFn,List.nodup_ofFn,Function.comp_def]
    exact fun i j he => hi.injective (congrArg (fun v : Space => v 3) he)
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact ha.2 (a i) (List.mem_ofFn.mpr ⟨_,rfl⟩) _ (hx _ trivial)

end Smearing
end
end TargetReconstruction.Cone
