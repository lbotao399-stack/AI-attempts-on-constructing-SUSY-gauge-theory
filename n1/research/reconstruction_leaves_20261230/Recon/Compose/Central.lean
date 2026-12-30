import Recon.Stmt.Central

/-! # `CentralMeasure` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.Cen

variable {T : Theory}

theorem fix_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) : IsClosed (Fix U : Set H) := by
  have : (Fix U : Set H) = ⋂ x, {v | U.trans x v = v} := by ext v; simp [Fix]
  rw [this]; exact isClosed_iInter fun x => isClosed_eq (U.trans x).continuous continuous_id

instance : CompleteSpace (Fix T.U) := (fix_closed T.U).completeSpace_coe

/-- An invariant vector as a smooth vector. -/
def sm (v : Fix T.U) : T.U.smooth := ⟨v, fixed_smooth v.2⟩

/-- A mean of scalar products. -/
theorem mean_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} {u : ℝ → E4 → H} {v : H}
    (hu : ∀ R, IntegrableOn (u R) farBox) (h : Tendsto (fun R : ℝ => ∫ y in farBox, u R y) atTop (𝓝 (P v))) (w : H) :
    Tendsto (fun R : ℝ => ∫ y in farBox, ⟪w, u R y⟫_ℂ) atTop (𝓝 ⟪w, P v⟫_ℂ) := by
  have : ∀ R, ∫ y in farBox, ⟪w, u R y⟫_ℂ = ⟪w, ∫ y in farBox, u R y⟫_ℂ := fun R => integral_inner (hu R) w
  simp only [this]
  exact ((innerSL ℂ w).continuous.tendsto _).comp h

theorem box_finite : volume farBox < ⊤ := by
  refine (Metric.isBounded_closedBall (x := (0 : E4)) (r := 5)).subset (fun y hy => ?_) |>.measure_lt_top
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hy
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

theorem box_meas : MeasurableSet farBox := by
  have c (i : Fin 4) : Continuous fun y : E4 => y i := by fun_prop
  have : IsClosed farBox := by
    simp only [farBox, Set.setOf_and]
    refine (isClosed_le continuous_const (c 0)).inter <| (isClosed_le (c 0) continuous_const).inter <| (isClosed_le continuous_const (c 1)).inter <|
      (isClosed_le (c 1) continuous_const).inter <| (isClosed_le continuous_const (c 2)).inter <| (isClosed_le (c 2) continuous_const).inter <|
      (isClosed_le continuous_const (c 3)).inter (isClosed_le (c 3) continuous_const)
  exact this.measurableSet

theorem box_int {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (r : ℝ) (v : H) :
    IntegrableOn (fun y => U.trans (r • y) v) farBox := by
  have c : Continuous fun y : E4 => U.trans (r • y) v := (U.trans_continuous v).comp (continuous_const_smul r)
  exact Measure.integrableOn_of_bounded box_finite.ne c.aestronglyMeasurable (M := ‖v‖) (Eventually.of_forall fun y => (LinearIsometryEquiv.norm_map _ _).le)

/-- The compressions commute, on graded operators up to the sign. -/
theorem graded (hA : AlgFacts T) {P : T.H →L[ℂ] T.H}
    (mean : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v, Tendsto (fun R : ℝ => ∫ y in farBox, T.U.trans ((s * R) • y) v) atTop (𝓝 (P v)))
    {A B : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) (mB : B ∈ Alg T) {ε : ℂ} {v w : T.U.smooth} (Pv : P (B v) ∈ T.U.smooth) (Pv' : P (A v) ∈ T.U.smooth)
    (h : ∀ᶠ R : ℝ in atTop, ∀ y ∈ farBox, ⟪(w : T.H), (A ⟨T.U.trans (R • y) (B v), PoincareRep.trans_mem (B v).2 _⟩ : T.H)⟫_ℂ =
        ε * ⟪(w : T.H), (B ⟨T.U.trans (-(R • y)) (A v), PoincareRep.trans_mem (A v).2 _⟩ : T.H)⟫_ℂ) :
    ⟪(w : T.H), (A ⟨P (B v), Pv⟩ : T.H)⟫_ℂ = ε * ⟪(w : T.H), (B ⟨P (A v), Pv'⟩ : T.H)⟫_ℂ := by
  obtain ⟨A', -, hA'⟩ := hA.adj A mA
  obtain ⟨B', -, hB'⟩ := hA.adj B mB
  rw [hA', hB']
  have l1 := mean_inner (fun R => box_int T.U (1 * R) (B v)) (mean 1 (Or.inl rfl) (B v)) (A' w)
  have l2 := (mean_inner (fun R => box_int T.U (-1 * R) (A v)) (mean (-1) (Or.inr rfl) (A v)) (B' w)).const_mul ε
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [h] with R hR
  rw [← integral_const_mul]
  refine setIntegral_congr_fun box_meas fun y hy => ?_
  have := hR y hy
  rw [hA', hB'] at this
  simp only [one_mul, neg_mul, neg_smul]
  exact this.symm

/-- The compression of a local operator to the invariant vectors. -/
theorem exists_compression (hA : AlgFacts T) {P : T.H →L[ℂ] T.H} (hP : ∀ v, P v ∈ Fix T.U) (A : Module.End ℂ T.U.smooth) (mA : A ∈ Alg T) :
    ∃ c : Fix T.U →L[ℂ] Fix T.U, ∀ v, (c v : T.H) = P (A (sm v)) := by
  obtain ⟨C, hC⟩ := hA.bound A mA
  let f : Fix T.U →ₗ[ℂ] Fix T.U :=
    { toFun := fun v => ⟨P (A (sm v)), hP _⟩
      map_add' := fun v w => by
        ext; change P (A (sm (v + w)) : T.H) = P (A (sm v)) + P (A (sm w))
        rw [show sm (v + w) = sm v + sm w from rfl, map_add, Submodule.coe_add, map_add]
      map_smul' := fun a v => by
        ext; change P (A (sm (a • v)) : T.H) = a • P (A (sm v))
        rw [show sm (a • v) = a • sm v from rfl, map_smul, Submodule.coe_smul, map_smul] }
  refine ⟨f.mkContinuous (‖P‖ * C) fun v => ?_, fun v => rfl⟩
  calc ‖f v‖ = ‖P (A (sm v))‖ := rfl
    _ ≤ ‖P‖ * ‖(A (sm v) : T.H)‖ := P.le_opNorm _
    _ ≤ ‖P‖ * (C * ‖(v : T.H)‖) := by gcongr; exact hC (sm v) v.2
    _ = _ := by rw [mul_assoc]; rfl

/-- `c² = 0`, `c* = e + o`, `e` commutes with `c` and `o` anticommutes. Then `c = 0`. -/
theorem odd_zero {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {c e o : K →L[ℂ] K}
    (h1 : c * c = -(c * c)) (h2 : c * e = e * c) (h3 : c * o = -(o * c)) (h4 : ContinuousLinearMap.adjoint c = e + o) : c = 0 := by
  have z : c * c = 0 := by
    have : (2 : ℂ) • (c * c) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have k : c * ContinuousLinearMap.adjoint c * c = 0 := by
    have a : c * e * c = 0 := by rw [h2, mul_assoc, z, mul_zero]
    have b : c * o * c = 0 := by rw [h3, neg_mul, mul_assoc, z, mul_zero, neg_zero]
    rw [h4, mul_add, add_mul, a, b, add_zero]
  have k2 (v : K) : ContinuousLinearMap.adjoint c (c v) = 0 := by
    have : ‖ContinuousLinearMap.adjoint c (c v)‖ ^ 2 = 0 := by
      have q : ⟪ContinuousLinearMap.adjoint c (c v), ContinuousLinearMap.adjoint c (c v)⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        have : c (ContinuousLinearMap.adjoint c (c v)) = 0 := congrArg (fun f : K →L[ℂ] K => f v) k
        rw [this, inner_zero_right]
      rw [inner_self_eq_zero] at q; rw [q]; simp
    simpa using this
  ext v
  have : ⟪c v, c v⟫_ℂ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_left, k2, inner_zero_left]
  simpa using this

variable {P : T.H →L[ℂ] T.H}

/-- The matrix elements of a compression. -/
theorem comp_inner (P1 : ∀ v ∈ Fix T.U, P v = v) (Ps : ∀ v w, ⟪w, P v⟫_ℂ = ⟪P w, v⟫_ℂ)
    {A : Module.End ℂ T.U.smooth} {c : Fix T.U →L[ℂ] Fix T.U} (hc : ∀ v, (c v : T.H) = P (A (sm v))) (v w : Fix T.U) :
    ⟪w, c v⟫_ℂ = ⟪(w : T.H), (A (sm v) : T.H)⟫_ℂ := by
  rw [Submodule.coe_inner, hc, Ps, P1 _ w.2]

/-- All compressions commute. -/
theorem commute (hA : AlgFacts T) (hP : ∀ v, P v ∈ Fix T.U) (P1 : ∀ v ∈ Fix T.U, P v = v) (Ps : ∀ v w, ⟪w, P v⟫_ℂ = ⟪P w, v⟫_ℂ)
    (mean : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v, Tendsto (fun R : ℝ => ∫ y in farBox, T.U.trans ((s * R) • y) v) atTop (𝓝 (P v)))
    {G : Fin 2 → Set (Module.End ℂ T.U.smooth)} (G1 : ∀ i, G i ⊆ Alg T) (G2 : ∀ A ∈ Alg T, ∃ a ∈ G 0, ∃ b ∈ G 1, A = a + b)
    (G3 : ∀ i j, ∀ A ∈ G i, ∀ B ∈ G j, ∀ᶠ R : ℝ in atTop, ∀ y ∈ farBox, ∀ v w : T.U.smooth, (v : T.H) ∈ Fix T.U → (w : T.H) ∈ Fix T.U →
      ⟪(w : T.H), (A ⟨T.U.trans (R • y) (B v), PoincareRep.trans_mem (B v).2 _⟩ : T.H)⟫_ℂ =
        (if i = 1 ∧ j = 1 then -1 else 1) * ⟪(w : T.H), (B ⟨T.U.trans (-(R • y)) (A v), PoincareRep.trans_mem (A v).2 _⟩ : T.H)⟫_ℂ)
    (A B : Module.End ℂ T.U.smooth) (mA : A ∈ Alg T) (mB : B ∈ Alg T) {cA cB : Fix T.U →L[ℂ] Fix T.U}
    (hcA : ∀ v, (cA v : T.H) = P (A (sm v))) (hcB : ∀ v, (cB v : T.H) = P (B (sm v))) : cA * cB = cB * cA := by
  have ci := @comp_inner T P P1 Ps
  have uniq {A : Module.End ℂ T.U.smooth} {c c' : Fix T.U →L[ℂ] Fix T.U} (h : ∀ v, (c v : T.H) = P (A (sm v)))
      (h' : ∀ v, (c' v : T.H) = P (A (sm v))) : c = c' := by ext v; rw [h, h']
  have gr (i j) (A) (mA : A ∈ G i) (B) (mB : B ∈ G j) (cA cB : Fix T.U →L[ℂ] Fix T.U)
      (hcA : ∀ v, (cA v : T.H) = P (A (sm v))) (hcB : ∀ v, (cB v : T.H) = P (B (sm v))) :
      cA * cB = (if i = 1 ∧ j = 1 then -1 else 1 : ℂ) • (cB * cA) := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    have g := graded hA mean (G1 i mA) (G1 j mB) (v := sm v) (w := sm w) (fixed_smooth (hP _)) (fixed_smooth (hP _))
      ((G3 i j A mA B mB).mono fun R h y hy => h y hy _ _ v.2 w.2)
    have a1 : sm (cB v) = ⟨P (B (sm v)), fixed_smooth (hP _)⟩ := Subtype.ext (hcB v)
    have a2 : sm (cA v) = ⟨P (A (sm v)), fixed_smooth (hP _)⟩ := Subtype.ext (hcA v)
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ci hcA, ci hcB, a1, a2]
    exact g
  have odd (A) (mA : A ∈ G 1) (cA : Fix T.U →L[ℂ] Fix T.U) (hcA : ∀ v, (cA v : T.H) = P (A (sm v))) : cA = 0 := by
    obtain ⟨A', mA', hA'⟩ := hA.adj A (G1 1 mA)
    obtain ⟨a, ma, b, mb, rfl⟩ := G2 A' mA'
    obtain ⟨e, he⟩ := exists_compression hA hP a (G1 0 ma)
    obtain ⟨o, ho⟩ := exists_compression hA hP b (G1 1 mb)
    refine odd_zero (e := e) (o := o) ?_ ?_ ?_ ?_
    · have := gr 1 1 A mA A mA cA cA hcA hcA; rw [if_pos ⟨rfl, rfl⟩] at this; exact this.trans (by ext v; simp)
    · simpa using gr 1 0 A mA a ma cA e hcA he
    · have := gr 1 1 A mA b mb cA o hcA ho; rw [if_pos ⟨rfl, rfl⟩] at this; exact this.trans (by ext v; simp)
    · refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ci hcA, ContinuousLinearMap.add_apply]
      have : (⟪e v + o v, w⟫_ℂ : ℂ) = ⟪(((a + b) (sm v) : T.U.smooth) : T.H), (w : T.H)⟫_ℂ := by
        rw [Submodule.coe_inner, Submodule.coe_add, he, ho, ← map_add, ← Ps, P1 _ w.2, LinearMap.add_apply, Submodule.coe_add]
      rw [this]
      exact hA' (sm w) (sm v)
  obtain ⟨a, ma, b, mb, rfl⟩ := G2 A mA
  obtain ⟨a', ma', b', mb', rfl⟩ := G2 B mB
  obtain ⟨ca, ha⟩ := exists_compression hA hP a (G1 0 ma)
  obtain ⟨cb, hb⟩ := exists_compression hA hP b (G1 1 mb)
  obtain ⟨ca', ha'⟩ := exists_compression hA hP a' (G1 0 ma')
  obtain ⟨cb', hb'⟩ := exists_compression hA hP b' (G1 1 mb')
  have s {a b : Module.End ℂ T.U.smooth} {ca cb : Fix T.U →L[ℂ] Fix T.U} (ha : ∀ v, (ca v : T.H) = P (a (sm v)))
      (hb : ∀ v, (cb v : T.H) = P (b (sm v))) (v) : ((ca + cb) v : T.H) = P ((a + b) (sm v)) := by
    rw [ContinuousLinearMap.add_apply, Submodule.coe_add, ha, hb, ← map_add]; rfl
  rw [uniq hcA (s ha hb), uniq hcB (s ha' hb'), odd b mb cb hb, odd b' mb' cb' hb', add_zero, add_zero]
  simpa using gr 0 0 a ma a' ma' ca ca' ha ha'

/-! ## From the invariant vectors to the whole space -/

/-- `Z` commutes with the whole algebra. -/
theorem lift_alg {Z : T.H →L[ℂ] T.H} (h : ∀ V f (v w : T.U.smooth), (w : T.H) = Z v → (T.field V f w : T.H) = Z (T.field V f v))
    {A : Module.End ℂ T.U.smooth} (hA : A ∈ Alg T) : ∀ v w : T.U.smooth, (w : T.H) = Z v → (A w : T.H) = Z (A v) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA => obtain ⟨V, f, -, rfl⟩ := hA; exact h V f
  | algebraMap r => intro v w e; change r • (w : T.H) = Z (r • (v : T.H)); rw [map_smul, e]
  | add A B _ _ a b => intro v w e; simp only [LinearMap.add_apply, Submodule.coe_add, map_add, a v w e, b v w e]
  | mul A B _ _ a b => intro v w e; exact a _ _ (b v w e)

/-- A symmetric idempotent operator is a contraction. -/
theorem contraction {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : H →L[ℂ] H} (h : ∀ v w, ⟪w, S v⟫_ℂ = ⟪S w, v⟫_ℂ)
    (i : ∀ v, S (S v) = S v) (v : H) : ‖S v‖ ≤ ‖v‖ := by
  have a : ‖S v‖ * ‖S v‖ ≤ ‖S v‖ * ‖v‖ := by
    have : ⟪S v, S v⟫_ℂ = ⟪S v, v⟫_ℂ := by rw [h, i]
    calc ‖S v‖ * ‖S v‖ = ‖⟪S v, S v⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [pow_two]
      _ ≤ _ := by rw [this]; exact norm_inner_le_norm _ _
  rcases (norm_nonneg (S v)).eq_or_lt with e | e
  · rw [← e]; exact norm_nonneg v
  · exact le_of_mul_le_mul_left a e

/-- Convergence of contractions on a dense set is enough. -/
theorem tendsto_dense {H α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {l : Filter α} {S : α → H →L[ℂ] H} {L : H →L[ℂ] H}
    (hS : ∀ a v, ‖S a v‖ ≤ ‖v‖) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {D : Set H} (hD : Dense D) (h : ∀ v ∈ D, Tendsto (fun a => S a v) l (𝓝 (L v))) (v : H) :
    Tendsto (fun a => S a v) l (𝓝 (L v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, d⟩ := Metric.dense_iff.mp hD v (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h u d) (ε / 3) (by positivity)] with a ha
  rw [Metric.mem_ball, dist_eq_norm] at hu
  rw [dist_eq_norm] at ha ⊢
  have e : S a v - L v = S a (v - u) + (S a u - L u) + L (u - v) := by rw [map_sub, map_sub]; abel
  have x := hS a (v - u)
  have y := hL (u - v)
  rw [norm_sub_rev] at x
  calc ‖S a v - L v‖ ≤ ‖S a (v - u)‖ + ‖S a u - L u‖ + ‖L (u - v)‖ := by rw [e]; exact norm_add₃_le
    _ < ε := by linarith

theorem centralMeasure_of_nodes (me : MeanErgodic) (al : AlgLaws) (fc : FarCommute) (spm : SpectralMeasure) (le : LiftExists) (ll : LiftLaws) :
    CentralMeasure := by
  intro T hL hF loc _
  have hA := al T hL hF
  obtain ⟨P, hP, P1, Ps, mean⟩ := me T.H T.U
  obtain ⟨G, G1, G2, G3⟩ := fc T hF loc
  have com := @commute T P hA hP P1 Ps mean G G1 G2 G3
  choose c hc using fun A : Alg T => exists_compression hA hP A.1 A.2
  obtain ⟨A, mA, dA⟩ := hA.countable
  have Ωf : (T.Ω : T.H) ∈ Fix T.U := hF.vacuum_trans
  let Ω : Fix T.U := ⟨T.Ω, Ωf⟩
  have adj (B : Alg T) : ∃ B' : Alg T, ContinuousLinearMap.adjoint (c B) = c B' := by
    obtain ⟨B', m, h⟩ := hA.adj B.1 B.2
    refine ⟨⟨B', m⟩, ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, comp_inner P1 Ps (hc B)]
    have := (h (sm w) (sm v)).trans (by rw [Submodule.coe_inner, hc, ← Ps, P1 _ w.2]; rfl : _ = ⟪c ⟨B', m⟩ v, w⟫_ℂ)
    exact this
  have cc (B C : Alg T) : c B * c C = c C * c B := com B.1 C.1 B.2 C.2 (hc B) (hc C)
  have dK : Dense (Submodule.span ℂ (Set.range fun n => c ⟨A n, mA n⟩ Ω) : Set (Fix T.U)) := by
    refine Dense.mono Submodule.subset_span ?_
    let π : T.H → Fix T.U := fun v => ⟨P v, hP v⟩
    have cπ : Continuous π := P.continuous.subtype_mk _
    have sπ : Function.Surjective π := fun v => ⟨v, Subtype.ext (P1 _ v.2)⟩
    have := sπ.denseRange.comp dA cπ
    refine this.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, Subtype.ext (hc _ _)⟩
  obtain ⟨Λ, m1, m2, μ, p, pr, symm, mul, univ, union, vac, bic, tot⟩ := spm (Fix T.U) Ω (fun n => c ⟨A n, mA n⟩) hF.vacuum_norm
    (fun n m => cc _ _) (fun n m => by obtain ⟨B', h⟩ := adj ⟨A n, mA n⟩; rw [h]; exact cc _ _) dK
  let π : T.H →L[ℂ] Fix T.U := P.codRestrict (Fix T.U) hP
  let q (E : Set Λ) : T.H →L[ℂ] T.H := (Fix T.U).subtypeL ∘L p E ∘L π
  have q1 (E) (v : Fix T.U) : q E v = p E v := congrArg (fun x : Fix T.U => ((p E x : Fix T.U) : T.H)) (Subtype.ext (P1 _ v.2) : π v = v)
  have cen (E) (hE : MeasurableSet E) : Central0 T (q E) := by
    refine ⟨fun v w => ?_, fun v => ?_, fun v => (p E (π v)).2, fun B mB v w v' w' hv hw e e' => ?_⟩
    · have a : ⟪w, q E v⟫_ℂ = ⟪π w, p E (π v)⟫_ℂ := by
        rw [Submodule.coe_inner]; change _ = ⟪P w, _⟫_ℂ; rw [← Ps, P1 _ (p E (π v)).2]; rfl
      have b : ⟪q E w, v⟫_ℂ = ⟪p E (π w), π v⟫_ℂ := by
        rw [Submodule.coe_inner]; change _ = ⟪_, P v⟫_ℂ; rw [Ps, P1 _ (p E (π w)).2]; rfl
      rw [a, b, symm E hE]
    · change q E (p E (π v) : Fix T.U) = _
      rw [q1, mul E E hE hE, Set.inter_self]; rfl
    · have k := bic E hE (c ⟨B, mB⟩) (fun n => cc _ _) (fun n => by obtain ⟨B', h⟩ := adj ⟨A n, mA n⟩; rw [h]; exact cc _ _)
      have k' := congrArg (fun f : Fix T.U →L[ℂ] Fix T.U => ⟪(⟨w, hw⟩ : Fix T.U), f ⟨v, hv⟩⟫_ℂ) k
      simp only [ContinuousLinearMap.mul_apply] at k'
      rw [comp_inner P1 Ps (hc _), symm E hE, comp_inner P1 Ps (hc _)] at k'
      have x : v' = sm (p E ⟨v, hv⟩) := Subtype.ext (e.trans (q1 E ⟨v, hv⟩))
      have y : (w' : T.H) = p E ⟨w, hw⟩ := e'.trans (q1 E ⟨w, hw⟩)
      rw [x, y]; exact k'
  choose Z hZ Zn using fun E : {E : Set Λ // MeasurableSet E} => le T hL hF hA (q E.1) (cen E.1 E.2)
  classical
  let R (E : Set Λ) : T.H →L[ℂ] T.H := if h : MeasurableSet E then Z ⟨E, h⟩ else 0
  have Rd {E} (h : MeasurableSet E) : R E = Z ⟨E, h⟩ := dif_pos h
  have Rl {E} (h : MeasurableSet E) := ll T hL hF hA (q E) (R E) (cen E h) (by rw [Rd h]; exact hZ ⟨E, h⟩)
  have Rn {E} (h : MeasurableSet E) (v) : ‖R E v‖ ≤ ‖v‖ := by rw [Rd h]; exact Zn _ v
  have RΩ {E} (h : MeasurableSet E) (v : Fix T.U) : R E v = p E v := ((Rl h).2.2.2 v v.2).trans (q1 E v)
  have RA {E} (h : MeasurableSet E) {B} (mB : B ∈ Alg T) (v : Fix T.U) : R E (B (sm v)) = B (sm (p E v)) :=
    (lift_alg (Rl h).2.2.1 mB (sm v) (sm (p E v)) (RΩ h v).symm).symm
  have dΩ : Dense (Set.range fun n => (A n (sm Ω) : T.H)) := dA
  have eqd {S S' : T.H →L[ℂ] T.H} (h : ∀ n, S (A n (sm Ω)) = S' (A n (sm Ω))) (v) : S v = S' v :=
    congrFun (Continuous.ext_on dΩ S.continuous S'.continuous (by rintro _ ⟨n, rfl⟩; exact h n)) v
  have Rmul (E E' : Set Λ) (h : MeasurableSet E) (h' : MeasurableSet E') (v) : R E (R E' v) = R (E ∩ E') v :=
    eqd (S := R E ∘L R E') (fun n => by
      rw [ContinuousLinearMap.comp_apply, RA h' (mA n), RA h (mA n), RA (h.inter h') (mA n), mul E E' h h']) v
  have p0 (v) : p ∅ v = 0 := by
    have := (union (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => by simp [Function.onFun]) v).summable
    exact tendsto_nhds_unique tendsto_const_nhds this.tendsto_atTop_zero
  have R0 (v) : R ∅ v = 0 := eqd (S' := 0) (fun n => by
    rw [RA MeasurableSet.empty (mA n), p0, ContinuousLinearMap.zero_apply]; exact congrArg Subtype.val (map_zero (A n))) v
  refine ⟨{
    Λ := Λ
    μ := μ
    prob := pr
    R := R
    symm := fun E h => (Rl h).1
    mul := Rmul
    univ := ?_
    union := ?_
    vacuum := ?_
    trans := fun E h => (Rl h).2.1
    field := fun E h => (Rl h).2.2.1
    total := ?_ }⟩
  · exact eqd (S' := ContinuousLinearMap.id ℂ T.H) fun n => by rw [RA MeasurableSet.univ (mA n), univ]; rfl
  · intro E hE dE
    have key := tendsto_dense (l := atTop) (S := fun s : Finset ℕ => ∑ n ∈ s, R (E n)) (L := R (⋃ n, E n)) (fun s v => ?_)
      (Rn (MeasurableSet.iUnion hE)) dΩ ?_
    · intro v; simpa [HasSum, ContinuousLinearMap.sum_apply] using key v
    · refine contraction (fun v w => ?_) (fun v => ?_) v
      · simp only [ContinuousLinearMap.sum_apply, inner_sum, sum_inner]
        exact Finset.sum_congr rfl fun n _ => (Rl (hE n)).1 v w
      · simp only [ContinuousLinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => ?_, Rmul _ _ (hE n) (hE n), Set.inter_self]
        rw [Rmul _ _ (hE m) (hE n), Set.disjoint_iff_inter_eq_empty.mp (dE hm), R0]
    · rintro _ ⟨n, rfl⟩
      obtain ⟨C, hC⟩ := hA.bound (A n) (mA n)
      let f : Fix T.U →ₗ[ℂ] T.H := T.U.smooth.subtype ∘ₗ A n ∘ₗ
        { toFun := sm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let g : Fix T.U →L[ℂ] T.H := f.mkContinuous C fun v => hC (sm v) v.2
      have := (union E hE dE Ω).mapL g
      simp only [ContinuousLinearMap.sum_apply]
      rw [RA (MeasurableSet.iUnion hE) (mA n)]
      refine Tendsto.congr (fun s => Finset.sum_congr rfl fun k _ => ?_) this
      exact (RA (hE k) (mA n) Ω).symm
  · intro E h
    exact (congrArg (fun x => ⟪(T.Ω : T.H), x⟫_ℂ) (RΩ h Ω)).trans (vac E h)
  · intro v hv
    have : (⟨v, hv⟩ : Fix T.U) ∈ closure (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = p E Ω} : Set (Fix T.U)) := tot _
    have i := image_closure_subset_closure_image (Fix T.U).subtypeL.continuous (Set.mem_image_of_mem _ this)
    refine closure_mono ?_ i
    rintro _ ⟨x, hx, rfl⟩
    have := Submodule.mem_map_of_mem (f := (Fix T.U).subtype) hx
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨E, h, rfl⟩, rfl⟩
    exact ⟨E, h, (RΩ h Ω).symm⟩

end Recon.Cen
