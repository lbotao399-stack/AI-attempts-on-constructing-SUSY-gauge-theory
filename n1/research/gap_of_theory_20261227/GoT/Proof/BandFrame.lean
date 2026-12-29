import GoT.Compat
import GoT.Stmt.BandFrame
import GoT.Lib.Deriv
import GoT.Lib.Energy

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.BandFrame

open PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

/-! ## The projection -/

theorem cut_mem (E : ℝ) (v : H) : U.cut E v ∈ U.low E := Submodule.starProjection_apply_mem _ _

theorem cut_self {E : ℝ} {v : H} (h : v ∈ U.low E) : U.cut E v = v :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem cut_cut (E : ℝ) : (U.cut E).comp (U.cut E) = U.cut E :=
  ContinuousLinearMap.ext fun v => cut_self U (cut_mem U E v)

theorem cut_perp (E : ℝ) (v w : H) (hw : w ∈ U.low E) : ⟪w, v - U.cut E v⟫_ℂ = 0 := by
  rw [← inner_conj_symm]
  exact (congrArg conj (Submodule.starProjection_inner_eq_zero (K := U.low E) v w hw)).trans
    (map_zero _)

omit [CompleteSpace H] in
theorem tr_apply (x : E4) (v : H) : U.tr x v = U.trans x v := rfl

omit [CompleteSpace H] in
theorem tr_add (x y : E4) : U.tr (x + y) = (U.tr x).comp (U.tr y) :=
  ContinuousLinearMap.ext fun v => U.trans_add x y v

omit [CompleteSpace H] in
theorem tr_zero : U.tr 0 = 1 := ContinuousLinearMap.ext fun v => Move.trans_zero U v

theorem cut_tr (E : ℝ) (x : E4) (v : H) : U.trans x (U.cut E v) = U.cut E (U.trans x v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Band.trans_mem_low U (cut_mem U E v) x) fun w hw => ?_).symm
  rw [← map_sub, ← inner_conj_symm, Move.inner_trans,
    cut_perp U E v _ (Band.trans_mem_low U hw _), map_zero]

theorem tr_comm (E : ℝ) (x : E4) : (U.tr x).comp (U.cut E) = (U.cut E).comp (U.tr x) :=
  ContinuousLinearMap.ext fun v => cut_tr U E x v

/-! ## Invariant vectors -/

theorem invariant_low {E : ℝ} (hE : 0 ≤ E) {v : H} (h : ∀ x, U.trans x v = v) : v ∈ U.low E := by
  intro f hf
  have z : symbol f 0 = 0 := by
    by_contra n
    exact Set.disjoint_left.mp hf (subset_tsupport _ n) (by simpa using hE)
  have e : ∫ x, f x = 0 := by simpa [symbol] using z
  simp only [h]
  rw [integral_smul_const, e, zero_smul]

/-! ## The energy on a band -/

variable (low : Stmt.LowEnergy) (den : Stmt.EnergyDense) (sp : U.SpectrumIn forwardCone)

/-- The projection with values in the smooth vectors. -/
def scut (E : ℝ) : H →ₗ[ℂ] U.smooth where
  toFun v := ⟨U.cut E v, Band.low_le_smooth U sp E (cut_mem U E v)⟩
  map_add' v w := Subtype.ext (by simp)
  map_smul' c v := Subtype.ext (by simp)

include low sp in
theorem exists_hp {E : ℝ} (hE : 0 ≤ E) : ∃ A, U.IsHP E A := by
  refine ⟨(U.smooth.subtype ∘ₗ U.P 0 ∘ₗ scut U sp E).mkContinuous E fun v => ?_, ?_, ?_⟩
  · refine ((low H U sp E hE).2.2.2 0 (scut U sp E v) (cut_mem U E v)).2.trans ?_
    exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) hE
  · ext v
    change (U.P 0 (scut U sp E v) : H) = U.P 0 (scut U sp E (U.cut E v))
    congr 2
    exact Subtype.ext (cut_self U (cut_mem U E v)).symm
  · intro v hv
    change (U.P 0 (scut U sp E v) : H) = U.P 0 v
    congr 2
    exact Subtype.ext (cut_self U hv)

/-! ## The kernel of the energy -/

include low den sp in
/-- A smooth vector of energy zero has arbitrarily small energy. -/
theorem kernel_low (u : U.smooth) (h : U.P 0 u = 0) {E : ℝ} (hE : 0 < E) : (u : H) ∈ U.low E := by
  set p := scut U sp E u
  have hp : (p : H) ∈ U.low E := cut_mem U E u
  have perp : ∀ w ∈ U.low E, ⟪w, ((u - p : U.smooth) : H)⟫_ℂ = 0 := cut_perp U E u
  have k := (den H U sp).2.2.1 E hE.le (u - p) perp
  have z : ⟪((u - p : U.smooth) : H), (U.P 0 (u - p) : H)⟫_ℂ = 0 := by
    rw [map_sub, h, zero_sub, Submodule.coe_neg, inner_neg_right, neg_eq_zero, ← inner_conj_symm,
      perp _ ((low H U sp E hE.le).2.2.2 0 p hp).1, map_zero]
  rw [z, zero_re] at k
  have n : ‖((u - p : U.smooth) : H)‖ = 0 := by
    have := norm_nonneg ((u - p : U.smooth) : H)
    by_contra c
    have : 0 < ‖((u - p : U.smooth) : H)‖ ^ 2 := by positivity
    nlinarith
  have e : (u : H) = p := by simpa [sub_eq_zero] using n
  rw [e]
  exact hp

omit [CompleteSpace H] in
/-- A smooth vector killed by all generators is invariant. -/
theorem invariant_of_gen (u : U.smooth) (h : ∀ μ, U.P μ u = 0) (x : E4) : U.trans x (u : H) = u := by
  have g (μ : Fin 4) : fderiv ℝ (fun x => U.trans x (u : H)) 0 (EuclideanSpace.single μ 1) = 0 := by
    have := congrArg Subtype.val (h μ)
    change (if μ = 0 then -I else I : ℂ) •
      fderiv ℝ (fun x => U.trans x (u : H)) 0 (EuclideanSpace.single μ 1) = 0 at this
    refine (smul_eq_zero.mp this).resolve_left ?_
    split_ifs <;> simp
  have z : fderiv ℝ (fun x => U.trans x (u : H)) 0 = 0 := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun μ => ?_)
    simpa using g μ
  have d (y : E4) : HasFDerivAt (fun x => U.trans x (u : H)) (0 : E4 →L[ℝ] H) y := by
    have a := Energy.gen_hasFDerivAt U u
    rw [z, ← sub_self y] at a
    have b := HasFDerivAt.comp (f := fun x : E4 => x - y) y a ((hasFDerivAt_id y).sub_const y)
    have c := ((U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt.comp y b
    refine (c.congr_fderiv (by ext; simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    change U.trans x (u : H) = U.trans y (U.trans (x - y) (u : H))
    rw [← U.trans_add, add_sub_cancel]
  have := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (d y).differentiableAt)
    (fun y => (d y).fderiv) x 0
  rwa [Move.trans_zero] at this

include low den sp in
theorem kernel {E : ℝ} {A : H →L[ℂ] H} (hA : U.IsHP E A) (v : H) (h : A v = 0) (x : E4) :
    U.trans x (U.cut E v) = U.cut E v := by
  have p0 : U.P 0 (scut U sp E v) = 0 := Subtype.ext (by
    have a := hA.2 (scut U sp E v) (cut_mem U E v)
    rw [← a]
    change A (U.cut E v) = 0
    rw [← h]
    exact (congrArg (fun B : H →L[ℂ] H => B v) hA.1).symm)
  refine invariant_of_gen U (scut U sp E v) (fun μ => Subtype.ext ?_) x
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun s s0 => ?_)
  set u := scut U sp E v
  have b := ((low H U sp (s / (‖(u : H)‖ + 1)) (by positivity)).2.2.2 μ u
    (kernel_low U low den sp u p0 (by positivity))).2
  refine b.trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (u : H)]

/-! ## Norm differentiability -/

omit [CompleteSpace H] in
theorem smear_norm (f : Test) : ‖Band.smear U f‖ ≤ ∫ x, ‖f x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

theorem int_le : ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), ∀ f : Test,
    ∫ x, ‖f x‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  let N := (volume : Measure E4).integrablePower
  let D : ℝ := 2 ^ N * ∫ x : E4, (1 + ‖x‖) ^ (-(N : ℝ))
  have D0 : 0 ≤ D := mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  refine ⟨D * 2, {(0, 0), (N, 0)}, fun f => ?_⟩
  have a := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℂ (volume : Measure E4) f 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add] at a
  refine a.trans ?_
  rw [mul_assoc D]
  refine mul_le_mul_of_nonneg_left ?_ D0
  have l (i) (hi : i ∈ ({(0, 0), (N, 0)} : Finset (ℕ × ℕ))) :=
    Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E4 ℂ) (x := f) hi
  have l1 := l (0, 0) (by simp)
  have l2 := l (N, 0) (by simp)
  rw [two_mul]
  exact add_le_add l1 l2

/-- On a band, translation is a smear with a translated test. -/
theorem tr_cut (E : ℝ) : ∃ f : Test, U.SpectrumIn forwardCone → ∀ x,
    (U.tr x).comp (U.cut E) = (Band.smear U (Deriv.tr x f)).comp (U.cut E) := by
  obtain ⟨f, -, -, f1, -⟩ := Band.exists_low_cutoff (lt_add_one E)
  refine ⟨f, fun sp x => ContinuousLinearMap.ext fun v => ?_⟩
  change U.trans x (U.cut E v) = Band.smear U (Deriv.tr x f) (U.cut E v)
  conv_lhs => rw [← Band.smear_low_eq_self U Band.isClosed_forwardCone subset_rfl sp
    (cut_mem U E v) f f1, Band.trans_smear]
  rfl

include sp in
theorem line_diff (E : ℝ) (e : E4) :
    DifferentiableAt ℝ (fun r : ℝ => (U.tr (r • e)).comp (U.cut E)) 0 := by
  obtain ⟨f, hf⟩ := tr_cut U E
  obtain ⟨C, S, b⟩ := int_le
  let L : Test →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun f => Band.smear U f
      map_add' := fun f g => ContinuousLinearMap.ext fun v => Band.smear_add U f g v
      map_smul' := fun c f => ContinuousLinearMap.ext fun v => Band.smear_smul U c f v }
  have d := (Deriv.hasDerivAt_tr L S C (fun g => (smear_norm U g).trans (b g)) f e).differentiableAt
  simp only [hf sp]
  exact d.mul_const (U.cut E)

/-- Translations of the band, extended by one. -/
def L (E : ℝ) (x : E4) : H →L[ℂ] H := (U.tr x).comp (U.cut E) + (1 - U.cut E)

theorem L_zero (E : ℝ) : L U E 0 = 1 := by
  rw [L, tr_zero]
  ext v; simp

theorem L_add (E : ℝ) (x y : E4) : L U E (x + y) = L U E x * L U E y := by
  ext v
  have a : U.cut E (U.trans y (U.cut E v)) = U.trans y (U.cut E v) :=
    cut_self U (Band.trans_mem_low U (cut_mem U E v) y)
  have b : U.cut E (U.cut E v) = U.cut E v := cut_self U (cut_mem U E v)
  simp only [L, GoT.mul_apply_eq_comp, GoT.add_apply, GoT.sub_apply,
    ContinuousLinearMap.comp_apply, tr_apply, GoT.one_apply_eq_self, map_add, map_sub, a, b,
    U.trans_add]
  simp

theorem L_norm (E : ℝ) (x : E4) : ‖L U E x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
  have a : ⟪U.trans x (U.cut E v), v - U.cut E v⟫_ℂ = 0 :=
    cut_perp U E v _ (Band.trans_mem_low U (cut_mem U E v) x)
  have b : ⟪U.cut E v, v - U.cut E v⟫_ℂ = 0 := cut_perp U E v _ (cut_mem U E v)
  have p := norm_add_sq (𝕜 := ℂ) (U.trans x (U.cut E v)) (v - U.cut E v)
  have q := norm_add_sq (𝕜 := ℂ) (U.cut E v) (v - U.cut E v)
  rw [add_sub_cancel] at q
  change ‖U.trans x (U.cut E v) + (v - U.cut E v)‖ ^ 2 = _
  rw [p, q, a, b, LinearIsometryEquiv.norm_map]

include sp in
theorem L_line (E : ℝ) (e : E4) : Differentiable ℝ fun r : ℝ => L U E (r • e) := by
  have z : DifferentiableAt ℝ (fun r : ℝ => L U E (r • e)) 0 := (line_diff U sp E e).add_const _
  intro s
  have k : DifferentiableAt ℝ (fun r : ℝ => L U E ((r - s) • e)) s :=
    DifferentiableAt.comp (g := fun r : ℝ => L U E (r • e)) s (by simpa using z)
      (differentiableAt_id.sub_const s)
  have q : (fun r : ℝ => L U E (r • e)) = fun r : ℝ => L U E (s • e) * L U E ((r - s) • e) := by
    funext r
    rw [← L_add, ← add_smul, add_sub_cancel]
  rw [q]
  exact k.const_mul _

include sp in
theorem L_diff (E : ℝ) : Differentiable ℝ (L U E) := by
  have q : L U E = fun x : E4 => L U E (x 0 • EuclideanSpace.single 0 1) *
      L U E (x 1 • EuclideanSpace.single 1 1) * L U E (x 2 • EuclideanSpace.single 2 1) *
      L U E (x 3 • EuclideanSpace.single 3 1) := by
    funext x
    rw [← L_add, ← L_add, ← L_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have c (i : Fin 4) : Differentiable ℝ fun x : E4 =>
      L U E (x i • (EuclideanSpace.single i 1 : E4)) :=
    (L_line U sp E _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
  rw [q]
  exact (((c 0).mul (c 1)).mul (c 2)).mul (c 3)

def translations (E : ℝ) : XuGap.Translations H where
  L s := L U E (XuGap.coordinates.symm s)
  R s := L U E (-XuGap.coordinates.symm s)
  l0 := by rw [map_zero, L_zero]
  r0 := by rw [map_zero, neg_zero, L_zero]
  mulL x y := by rw [map_add, L_add]
  mulR x y := by rw [map_add, neg_add_rev, L_add]
  diffL := (L_diff U sp E).comp XuGap.coordinates.symm.differentiable
  diffR := (L_diff U sp E).comp XuGap.coordinates.symm.differentiable.neg
  normL _ := L_norm U E _
  normR _ := L_norm U E _

end GoT.BandFrame

theorem GoT.Proof.BandFrame : GoT.Stmt.LowEnergy → GoT.Stmt.EnergyDense → GoT.Stmt.BandFrame := by
  intro low den H _ _ _ U sp E hE
  refine ⟨fun v hv => BandFrame.invariant_low U hE hv, BandFrame.exists_hp U low sp hE,
    fun A hA v h x => BandFrame.kernel U low den sp hA v h x, BandFrame.tr_comm U E,
    BandFrame.translations U sp E, fun x => ?_⟩
  simp only [BandFrame.translations, ContinuousLinearEquiv.symm_apply_apply, BandFrame.L, and_self]
