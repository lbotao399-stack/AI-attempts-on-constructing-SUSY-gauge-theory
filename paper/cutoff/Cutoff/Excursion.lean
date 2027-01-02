import Paper.Smooth
import Paper.Partition
import Paper.Variation
import Cutoff.Fiber

/-! # Real analyticity of the original massless determinant along link variations -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

section
open YM.CF
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

lemma slack_series :
    ContDiffOn ℝ ⊤ (fun B : Op n => ∑' k, SignScalar.c k • B^k) (Metric.eball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars (Op n) SignScalar.c
  have r : (1:ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound (r:=1) 1 fun k => by
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa using SignScalar.c_norm k
    simpa using this
  have a := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos r)).analyticOnNhd
  have f : p.sum = fun B : Op n => ∑' k, SignScalar.c k • B^k :=
    FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [f] at a
  exact (a.mono (Metric.eball_subset_eball r)).contDiffOn (Metric.isOpen_eball.uniqueDiffOn)

lemma analytic_projector (A : Op n) (h : ‖slack A‖ < 1) :
    ContDiffAt ℝ ⊤ projector A := by
  have d : ContDiff ℝ ⊤ (slack (n:=n)) := by unfold slack; fun_prop
  have g : ContDiffOn ℝ ⊤ (rsEval (n:=n)) {B : Op n | ‖slack B‖ < 1} := by
    refine slack_series.comp d.contDiffOn fun B q => ?_
    rw [Metric.mem_eball,edist_zero_right,← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr q
  unfold projector polarity
  exact (contDiffAt_const.add ((contDiffAt_id.const_smul (1/16:ℝ)).mul
    (g.contDiffAt (slack_open.mem_nhds h)))).const_smul (1/2:ℝ)
end

section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matrix_path {A : ℝ → Matrix n n ℂ}
    (h : ∀ p q, ContDiff ℝ ⊤ (fun t => A t p q)) : ContDiff ℝ ⊤ A := by
  have e : A = fun t => ∑ p, ∑ q, A t p q • Matrix.single p q (1:ℂ) := by
    funext t
    conv_lhs => rw [matrix_eq_sum_single (A t)]
    simp
  rw [e]
  exact ContDiff.sum fun p _ => ContDiff.sum fun q _ => (h p q).smul contDiff_const

omit [Fintype n] in
lemma product_path (s : Finset n) {f : n → ℝ → ℂ} {t : ℝ}
    (h : ∀ i, ContDiffAt ℝ ⊤ (f i) t) :
    ContDiffAt ℝ ⊤ (fun u => ∏ i ∈ s, f i u) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | @insert i s hs ih =>
    simp only [Finset.prod_insert hs]
    exact (h i).mul ih

lemma det_path {A : ℝ → Matrix n n ℂ} {t : ℝ} (h : ContDiffAt ℝ ⊤ A t) :
    AnalyticAt ℝ (fun u => det (A u)) t := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.analyticAt
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (product_path _ ?_)
  exact fun i => (Matrix.entryLinearMap ℝ ℂ (σ i) i).toContinuousLinearMap.contDiff.contDiffAt.comp t h
end

lemma arc_path (a : Fin 3) : ContDiff ℝ ⊤ (fun t => (arc a t).val) := by
  have c : ContDiff ℝ ⊤ (fun t => (Real.cos t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have s : ContDiff ℝ ⊤ (fun t => (Real.sin t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  exact (c.smul contDiff_const).add ((contDiff_const.mul s).smul contDiff_const)

lemma adjoint_path {g : ℝ → SU2} (h : ContDiff ℝ ⊤ (fun t => (g t).val)) (i j : Fin 3) :
    ContDiff ℝ ⊤ (fun t => adjoint (g t) i j) := by
  have c : ContDiff ℝ ⊤ (fun t => star (g t).val) :=
    (starL' ℝ).contDiff.comp h
  simp only [adjoint,of_apply]
  exact contDiff_const.mul ((traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
    (contDiff_const.mul ((h.mul contDiff_const).mul c)))

end Paper.FermionFiber
end

/-! ## The determinant cannot vanish identically on an open subinterval of a regular path from the free field -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable (cut : Lattice N) {V : ℝ → GaugeField N}
  (a : ∀ e, ContDiff ℝ ⊤ (fun t => (V t e).val))

include a in
lemma hop_path (i : Fin 4) :
    ContDiff ℝ ⊤ (fun t => hopping cut (V t) i) := by
  refine matrix_path fun p q => ?_
  simp only [hopping,of_apply]
  split
  · exact contDiff_const.mul (contDiff_const.mul (adjoint_path (a (p.1,i)) p.2.2 q.2.2))
  exact contDiff_const

include a in
lemma kernel_path : ContDiff ℝ ⊤ (fun t => hermitianWilson cut (V t)) := by
  unfold hermitianWilson wilson
  refine contDiff_const.mul (contDiff_const.add (ContDiff.sum fun i _ => ?_))
  have h := hop_path cut a i
  have g : ContDiff ℝ ⊤ (fun t => star (hopping cut (V t) i)) := (starL' ℝ).contDiff.comp h
  exact (contDiff_const.sub ((h.add g).const_smul _)).add
    (contDiff_const.mul ((h.sub g).const_smul _))

include a in
lemma overlap_path {t : ℝ} (r : ∀ᶠ u in 𝓝 t, Regular (V u)) :
    ContDiffAt ℝ ⊤ (fun u => overlap cut (V u)) t := by
  have c := (analytic_projector _ (regular_slack cut (V t) r.self_of_nhds)).comp t
    (kernel_path cut a).contDiffAt
  have k : ContDiffAt ℝ ⊤ (fun u =>
      (1/2:ℝ) • ((1:FieldOp N) - onSpin gammaFive) +
        onSpin gammaFive * YM.CF.projector (hermitianWilson cut (V u))) t :=
    contDiffAt_const.add (contDiffAt_const.mul c)
  refine k.congr_of_eventuallyEq (r.mono fun u q => ?_)
  dsimp only
  rw [← overlap_is cut _ q,overlap_split,hermitian_is]

include a in
theorem determinant_analytic {S : Set ℝ} (o : IsOpen S) (r : ∀ t ∈ S, Regular (V t)) :
    AnalyticOnNhd ℝ (fun t => det (overlap cut (V t))) S :=
  fun _ ht => det_path (overlap_path cut a ((o.eventually_mem ht).mono r))

lemma determinant_free : det (overlap cut (trivialField N)) ≠ 0 := by
  have e := gluino_sq cut (trivialField N) trivial_regular 0
  rw [massless] at e
  rw [←e]
  exact pow_ne_zero _ (gluino_free cut).ne'

include a in
theorem open_slice {S : Set ℝ} (o : IsOpen S) (c : IsPreconnected S)
    (r : ∀ t ∈ S, Regular (V t)) (z : 0 ∈ S) (v : V 0 = trivialField N)
    {t : ℝ} (h : t ∈ S) {P : ℝ → Prop} (p : ∀ᶠ u in 𝓝 t, P u) :
    ∃ u ∈ S, P u ∧ 0 < gluinoIntegral cut (V u) 0 0 := by
  by_contra! bad
  have e : (fun u => det (overlap cut (V u))) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [p,o.eventually_mem h] with u b l
    have f := gluino_sq cut _ (r u l) 0
    rw [massless,(eq_of_le_of_not_lt (gluino_nonneg cut _ (r u l)) (bad u l b)).symm,zero_pow (by decide)] at f
    exact f.symm
  have f := (determinant_analytic cut a o r).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) c h e z
  dsimp only at f
  rw [v] at f
  exact determinant_free cut f

end Paper.FermionFiber
end

/-! ## A single nonflat fermion plaquette at a size independent of the side -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

/-- The link direction is 0. The plaquette uses directions 0 and 1. -/
def turnFine (N : ℕ+) (t : ℝ) :=
  turnLink (fineSite (N:=N) 0,0) 0 t (trivialField (N*2))

def turnBase (N : ℕ+) (t : ℝ) :=
  turnLink ((0:Lattice N),0) 0 t (trivialField N)

lemma fine_base (t : ℝ) : fermionLinks (turnFine N t) = turnBase N t := by
  rw [turnFine,links_turn,links_trivial,turnBase]

lemma turn_zero : turnBase N 0 = trivialField N := turnLink_zero _ _ _

lemma turn_path (e : Lattice N × Fin 4) :
    ContDiff ℝ ⊤ (fun t => (turnBase N t e).val) := by
  by_cases h : e = (0,0)
  · simp only [turnBase,turnLink,h,Function.update_self,trivialField,mul_one]
    exact arc_path 0
  simp only [turnBase,turnLink,Function.update_of_ne h]
  exact contDiff_const

lemma square_turn (p : 1 < N.val) (t : ℝ) :
    plaquette (turnBase N t) 0 0 1 = arc 0 t := by
  haveI : Fact (1 < N.val) := ⟨p⟩
  have k : (unitStep (N:=N) 1, (0:Fin 4)) ≠ (0,0) := by
    intro h
    have e := congrFun (congrArg Prod.fst h) 1
    simp [unitStep] at e
  have l (x : Lattice N) : (x,(1:Fin 4)) ≠ (0,0) := by simp
  simp only [plaquette,turnBase,turnLink,zero_add,Function.update_self,Function.update_of_ne k,
    Function.update_of_ne (l _),trivialField,mul_one,inv_one]

lemma single_square (e : Lattice N × Fin 4) (x : Lattice N) {i j : Fin 4} (ij : i < j)
    (t : ℝ) :
    let g := plaquette (turnLink e 0 t (trivialField N)) x i j
    g = 1 ∨ g = arc 0 t ∨ g = (arc 0 t)⁻¹ := by
  have u (y : Lattice N) :
      turnLink e 0 t (trivialField N) (y,i) = 1 ∨
      turnLink e 0 t (trivialField N) (y,i) = arc 0 t := by
    by_cases h : (y,i) = e <;> simp [turnLink,h,trivialField]
  have v (y : Lattice N) :
      turnLink e 0 t (trivialField N) (y,j) = 1 ∨
      turnLink e 0 t (trivialField N) (y,j) = arc 0 t := by
    by_cases h : (y,j) = e <;> simp [turnLink,h,trivialField]
  dsimp only [plaquette]
  by_cases h : e.2 = i
  · have b (y : Lattice N) : turnLink e 0 t (trivialField N) (y,j) = 1 := by
      have a : (y,j) ≠ e := fun l => ij.ne (h.symm.trans (congrArg Prod.snd l).symm)
      simp [turnLink,a,trivialField]
    rw [b,b]
    rcases u x with a|a <;> rcases u (x+unitStep j) with c|c <;> simp [a,c]
  have b (y : Lattice N) : turnLink e 0 t (trivialField N) (y,i) = 1 := by
    have a : (y,i) ≠ e := fun l => h (congrArg Prod.snd l).symm
    simp [turnLink,a,trivialField]
  rw [b,b]
  rcases v x with a|a <;> rcases v (x+unitStep i) with c|c <;> simp [a,c]

lemma arc_size : Continuous (fun t => size (arc 0 t)) :=
  ((continuous_subtype_val.comp (arc_continuous 0)).sub continuous_const).norm

lemma arc_size_pos {t : ℝ} (h : 0 < t) (k : t < Real.pi) : 0 < size (arc 0 t) := by
  apply norm_pos_iff.mpr
  intro e
  have v := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) (sub_eq_zero.mp e)
  have b := (Real.sin_pos_of_pos_of_lt_pi h k).ne'
  simp [arc,pauli,Complex.I_ne_zero,-Complex.ofReal_sin,b] at v

end Paper.FermionFiber
end

/-! ## A uniform excursion in the support of the massless measure -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable {c : SU2 → ℝ} (h : IsCutoff c)

include h in
lemma positive_interval : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.ball (0:ℝ) δ,
    0 < c (arc 0 t) ∧ 0 < c (arc 0 t)⁻¹ := by
  have a : 0 < c (arc 0 0) := by rw [arc_zero]; exact h.one
  have b : 0 < c (arc 0 0)⁻¹ := by rw [arc_zero,inv_one]; exact h.one
  exact Metric.mem_nhds_iff.mp
    (((h.continuous.comp (arc_continuous 0)).continuousAt.eventually (lt_mem_nhds a)).and
      ((h.continuous.comp (arc_continuous 0).inv).continuousAt.eventually (lt_mem_nhds b)))

include h in
lemma fine_positive (β : ℝ) {t : ℝ} (q : 0 < c (arc 0 t) ∧ 0 < c (arc 0 t)⁻¹) :
    0 < wilsonWeight β c (turnFine N t) := by
  apply Finset.prod_pos
  rintro ⟨x,i,j⟩ _
  dsimp only
  split
  · next ij =>
      apply mul_pos (Real.exp_pos _)
      rcases single_square ((fineSite (N:=N) 0),0) x ij t with v|v|v
      · rw [turnFine,v]
        exact h.one
      · rw [turnFine,v]
        exact q.1
      · rw [turnFine,v]
        exact q.2
  exact zero_lt_one

lemma base_size_continuous : Continuous fun V : GaugeField N => size (plaquette V 0 0 1) :=
  ((continuous_subtype_val.comp (plaquette_continuous 0 0 1)).sub continuous_const).norm

/-- The same lower threshold works at every coupling and every side at
least two. The choice of a field may depend on the side. -/
theorem excursion (h : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ+, 1 < N.val → ∀ cut : Lattice N,
      ∃ V, r < size (plaquette V 0 0 1) ∧ 0 < gluinoIntegral cut V 0 0 ∧
        ∀ β, 0 < density (wilsonFamily N β h) V := by
  obtain ⟨δ,p,u⟩ := positive_interval h
  obtain ⟨t,l,b⟩ := exists_between (lt_min p Real.pi_pos)
  obtain ⟨d,k⟩ := lt_min_iff.mp b
  have m : t ∈ Metric.ball (0:ℝ) δ := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos l]
  have w := arc_size_pos l k
  refine ⟨size (arc 0 t)/2,half_pos w,fun N hN cut => ?_⟩
  have a (s) (q : s ∈ Metric.ball (0:ℝ) δ) (β : ℝ) :
      0 < density (wilsonFamily N β h) (turnBase N s) :=
    (density_pos _ _).mpr ⟨turnFine N s,fine_base s,fine_positive h β (u s q)⟩
  have g (s) (q : s ∈ Metric.ball (0:ℝ) δ) : Regular (turnBase N s) :=
    density_regular _ _ (a s q 0).ne'
  obtain ⟨s,hs,e,z⟩ := open_slice cut (turn_path (N:=N)) Metric.isOpen_ball
    (convex_ball (0:ℝ) δ).isPreconnected g (Metric.mem_ball_self p) turn_zero m
    (arc_size.continuousAt.eventually (lt_mem_nhds (half_lt_self w)))
  exact ⟨turnBase N s,by rw [square_turn hN]; exact e,z,a s hs⟩

end Paper.FermionFiber
end

/-! ## Why the shrinking cutoff needs an estimate even for the gauge marginal -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

/-- A continuous test of a fermion plaquette, with no change of gauge normalization. -/
def excess (r : ℝ) (V : GaugeField N) : ℝ := max 0 (size (plaquette V 0 0 1) - r)

lemma excess_continuous (r : ℝ) : Continuous (excess (N:=N) r) :=
  continuous_const.max (base_size_continuous.sub continuous_const)

lemma excess_nonneg (r : ℝ) (V : GaugeField N) : 0 ≤ excess r V := le_max_left _ _

lemma excess_zero {t r : ℝ} (a : t ≤ r) {V : GaugeField N}
    (h : size (plaquette V 0 0 1) ≤ t) : excess r V = 0 :=
  max_eq_left (sub_nonpos.mpr (h.trans a))

/-- The support of the test in the original massless vacuum contains
an open set. Both weights are undivided here. -/
lemma support_excess (w : Weight N) {V : GaugeField N} {r : ℝ}
    (d : r < size (plaquette V 0 0 1)) (p : 0 < density w V)
    (g : 0 < gluinoIntegral (opposite N) V 0 0) :
    {U | 0 < occupied w U ∧ r < size (plaquette U 0 0 1)} ∈ 𝓝 V := by
  have h : 0 < occupied w V := mul_pos p (Complex.lt_def.mp g).1
  exact ((occupied_continuous w p).eventually (lt_mem_nhds h)).and
    (base_size_continuous.continuousAt.eventually (lt_mem_nhds d))

lemma excess_integral (w : Weight N) {V : GaugeField N} {r : ℝ}
    (d : r < size (plaquette V 0 0 1)) (p : 0 < density w V)
    (g : 0 < gluinoIntegral (opposite N) V 0 0) :
    0 < ∫ U, excess r U * occupied w U ∂gaugeMeasure N := by
  have a : ContinuousOn (fun U => excess r U * occupied w U) {U | Regular U} :=
    (excess_continuous r).continuousOn.mul ((density_continuous w).continuousOn.mul
      (Complex.continuous_re.comp_continuousOn (integral_continuous (opposite N) 0 0)))
  have b : Integrable (fun U => excess r U * occupied w U) (gaugeMeasure N) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (a.integrableOn_compact regular_closed.isCompact)
    intro U h
    exact density_regular w U fun e => h (by simp [occupied,e])
  rw [integral_pos_iff_support_of_nonneg (fun U => mul_nonneg (excess_nonneg _ _) (occupied_nonneg _ _)) b]
  apply Measure.measure_pos_of_mem_nhds
  apply Filter.mem_of_superset (support_excess w d p g)
  exact fun U h => (mul_pos ((sub_pos.mpr h.2).trans_le (le_max_right _ _)) h.1).ne'

/-- Every measure supported in the indicated hard cutoff misses an
open subset of the massless law. No density with respect to that
measure can give the original law on all measurable events. -/
lemma singular_part (w : Weight N) {V : GaugeField N} {r : ℝ}
    (d : r < size (plaquette V 0 0 1)) (p : 0 < density w V)
    (g : 0 < gluinoIntegral (opposite N) V 0 0) {t : ℝ} (a : t ≤ r)
    (μ : Measure (GaugeField N)) (h : ∀ᵐ U ∂μ, size (plaquette U 0 0 1) ≤ t) :
    ¬ (gaugeMeasure N).withDensity (fun U => ENNReal.ofReal (occupied w U)) ≪ μ := by
  intro q
  have l := q.ae_le h
  have b := (occupied_integrable w).aemeasurable.ennreal_ofReal
  have k := (withDensity_apply_eq_zero' b).mp (ae_iff.mp l)
  apply ne_of_gt _ k
  apply Measure.measure_pos_of_mem_nhds
  apply Filter.mem_of_superset (support_excess w d p g)
  exact fun U v => ⟨(ENNReal.ofReal_pos.mpr v.1).ne',not_le.mpr (a.trans_lt v.2)⟩

/-- For every sufficiently small hard cutoff, one gauge-invariant test
separates the two laws. Its threshold is fixed before the coupling and
side. Strict positivity at each side gives no uniform lower margin. -/
theorem obstruction {c : SU2 → ℝ} (h : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ+, 1 < N.val → ∀ β : ℝ,
      0 < expectation β c (fun U => (excess r (fermionLinks U):ℂ) • (1:Grassmann N)) ∧
      ∀ t : ℝ, t ≤ r → ∀ μ : Measure (GaugeField N),
        (∀ᵐ V ∂μ, size (plaquette V 0 0 1) ≤ t) →
        (∫ V, excess r V ∂μ) = 0 ∧
        ¬ (gaugeMeasure N).withDensity
          (fun V => ENNReal.ofReal (occupied (wilsonFamily N β h) V)) ≪ μ := by
  obtain ⟨r,p,e⟩ := excursion h
  refine ⟨r,p,fun N b β => ?_⟩
  obtain ⟨V,d,g,u⟩ := e N b (opposite N)
  constructor
  · rw [gauge_expectation β h _ (excess_continuous r)]
    exact_mod_cast div_pos (excess_integral _ d (u β) g) (occupied_pos β h)
  intro t a μ v
  refine ⟨?_,singular_part _ d (u β) g a μ v⟩
  exact (integral_congr_ae (v.mono fun _ j => excess_zero a j)).trans (integral_zero _ _)

end Paper.FermionFiber
end

/-! ## Exact comparison with the plaquette chord used in the running coupling proof -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open YM.CF

lemma adjugate_eq (g : SU2) : star g.val = g.val.adjugate := by
  have d : g.val * g.val.adjugate = 1 := by
    rw [mul_adjugate,(mem_specialUnitaryGroup_iff.mp g.property).2,one_smul]
  have u : star g.val * g.val = 1 := (unitary_su g).1
  calc
    _ = star g.val * (g.val * g.val.adjugate) := by rw [d,mul_one]
    _ = _ := by rw [←Matrix.mul_assoc,u,Matrix.one_mul]

lemma trace_real (g : SU2) : ((trace g.val).re : ℂ) = trace g.val := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace g.val) = _
  rw [←trace_conjTranspose,←star_eq_conjTranspose,adjugate_eq,adjugate_fin_two]
  simp [trace_fin_two,add_comm]

lemma sum_star (g : SU2) :
    star g.val + g.val = trace g.val • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [adjugate_eq,adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

lemma chord_square (g : SU2) :
    SU.group.chord (toE g) ^ 2 = 2 - (trace g.val).re := by
  rw [YM.Gauge.chord_price]
  change 2 * (1 - (trace g.val).re / ((2:ℕ):ℝ)) = _
  push_cast
  ring

/-- For this representation of SU(2), the operator norm in the
smooth cutoff equals the normalized Hilbert–Schmidt chord in the flow. -/
theorem size_eq_chord (g : SU2) : size g = SU.group.chord (toE g) := by
  letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := opCStarAlgebra
  have k : star (g.val-1) * (g.val-1) =
      (((2 - (trace g.val).re : ℝ):ℂ)) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [star_sub,star_one,sub_mul,mul_sub,(unitary_su g).1,mul_one,one_mul,
      Complex.ofReal_sub,trace_real,sub_smul,Complex.ofReal_ofNat,two_smul,←sum_star]
    abel
  have p : 0 ≤ 2 - (trace g.val).re := (chord_square g) ▸ (sq_nonneg _)
  rw [←sq_eq_sq₀ (show 0 ≤ size g from norm_nonneg _) (YM.Gauge.chord_nonneg _ _),
    size,pow_two,←CStarRing.norm_star_mul_self,k,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg p,chord_square]

theorem flow_face (V : GaugeField N) (x : Lattice N) (i j : Fin 4) (h : i < j) :
    SU.group.chord (YM.Lattice.faceValue (fun e => toE (V e)) (x,⟨(i,j),h⟩)) =
      size (plaquette V x i j) := by
  rw [YM.Lattice.faceValue,around,size_eq_chord,plaquette,map_mul,map_mul,map_inv,map_mul]

theorem all_faces (V : GaugeField N) (t : ℝ) :
    (∀ p, SU.group.chord (YM.Lattice.faceValue (fun e => toE (V e)) p) ≤ t) ↔
      ∀ x i j, i < j → size (plaquette V x i j) ≤ t := by
  constructor
  · intro h x i j a
    rw [←flow_face V x i j a]
    exact h _
  rintro h ⟨x,⟨⟨i,j⟩,a⟩⟩
  rw [flow_face V x i j a]
  exact h x i j a

end Paper.FermionFiber
end
