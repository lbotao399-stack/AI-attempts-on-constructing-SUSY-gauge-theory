import WardDag.ShortOperator
import WardDag.PairDictionary
import WardDag.Dictionary
import XuGap.GradientBasis
import XuGap.ShortRadial
import WardLib.LabRot
import GoT.Proof.CalculusLaws

/-! Short-distance expansion of upstream's two-point product (`ShortExpansion`) from `ShortOperator` and
`PairDictionary`. For `RadialExists`. -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory Set
namespace GoT.WardLib.ShortPair
open GoT Ward

/-! ## Sums and multiples of expansions -/
section general
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : XuGap.JointSpectrum H}
  {M N : ℝ → ℝ → H →L[ℂ] H}

theorem plus (A : XuGap.ShortExpansion J M) (B : XuGap.ShortExpansion J N) :
    Nonempty (XuGap.ShortExpansion J fun c t => M c t + N c t) := by
  obtain ⟨k, kA, kB⟩ : ∃ k, A.order ≤ k ∧ B.order ≤ k := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨{ order := k, n := A.n + B.n, c := Fin.append A.c B.c
            O := Fin.append (fun i => J.lower (k - A.order) (A.O i)) (fun i => J.lower (k - B.order) (B.O i))
            R := fun t => J.lower (k - A.order) (A.R t) + J.lower (k - B.order) (B.R t)
            local_c := fun i t ht => ?_, decay := ?_, near := ?_ }⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact A.local_c i t ht
    · rw [Fin.append_right]; exact B.local_c i t ht
  · obtain ⟨C, δ, d, a⟩ := A.decay
    obtain ⟨C', δ', d', a'⟩ := B.decay
    refine ⟨|C| + |C'|, min δ δ', lt_min d d', ?_⟩
    filter_upwards [a, a', eventually_ge_atTop 0] with t h h' ht
    have e (δ₁ : ℝ) (m : min δ δ' ≤ δ₁) (C : ℝ) : C * Real.exp (-δ₁ * t) ≤ |C| * Real.exp (-(min δ δ') * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg C))
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((J.lower_cost _ _).trans (h.trans (e _ (min_le_left _ _) _)))
      ((J.lower_cost _ _).trans (h'.trans (e _ (min_le_right _ _) _))))
  · filter_upwards [A.near, B.near] with t h h' c hc
    rw [← h c hc, ← h' c hc, ← J.raise_to _ kA hc, ← J.raise_to _ kB hc, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    refine Eq.trans ?_ (congrFun ((J.restore k).map_add _ _) c)
    refine congrArg (fun D => J.restore k D c) ?_
    simp only [map_add, map_sum, map_smul]
    abel

theorem times (A : XuGap.ShortExpansion J M) (g : ℝ → ℂ) (hg : Continuous g) (K : ℝ) (hK : ∀ t, 0 ≤ t → ‖g (-t)‖ ≤ K) :
    Nonempty (XuGap.ShortExpansion J fun c t => g t • M c t) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 le_rfl)
  refine ⟨{ order := A.order, n := A.n, c := fun i t => g (-t) * A.c i t, O := A.O, R := fun t => g (-t) • A.R t
            local_c := fun i t ht => (A.local_c i t ht).continuousOn_mul (hg.comp continuous_neg).continuousOn
            decay := ?_, near := ?_ }⟩
  · obtain ⟨C, δ, d, a⟩ := A.decay
    refine ⟨K * C, δ, d, ?_⟩
    filter_upwards [a, eventually_ge_atTop 0] with t h ht
    rw [mul_assoc]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    exact mul_le_mul (hK t ht) h (norm_nonneg _) K0
  · filter_upwards [A.near] with t h c hc
    rw [← h c hc]
    refine Eq.trans ?_ (congrFun ((J.restore A.order).map_smul (g (-t)) _) c)
    refine congrArg (fun D => J.restore A.order D c) ?_
    rw [smul_add, Finset.smul_sum]
    simp only [smul_smul]

theorem congr (A : XuGap.ShortExpansion J M) (e : ∀ᶠ t in atTop, ∀ c, 0 < c → M c (-t) = N c (-t)) :
    Nonempty (XuGap.ShortExpansion J N) :=
  ⟨{ A with near := by filter_upwards [A.near, e] with t h k c hc; rw [h c hc, k c hc] }⟩

theorem zero : Nonempty (XuGap.ShortExpansion J fun _ _ => (0 : H →L[ℂ] H)) :=
  ⟨{ order := 0, n := 0, c := Fin.elim0, O := Fin.elim0, R := fun _ => 0, local_c := fun i => i.elim0
     decay := ⟨0, 1, one_pos, by simp⟩, near := by simp }⟩

theorem sum {ι : Type} (s : Finset ι) (M : ι → ℝ → ℝ → H →L[ℂ] H) (h : ∀ i, Nonempty (XuGap.ShortExpansion J (M i))) :
    Nonempty (XuGap.ShortExpansion J fun c t => ∑ i ∈ s, M i c t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s hi ih =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := h a
    simpa only [Finset.sum_insert hi] using plus B A

/-- One coefficient, continuous on `(0, r]`, times one operator. -/
theorem single (a : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (ha : ContinuousOn a (Ioc 0 r)) (N : ℕ) (O : H →L[ℂ] H) :
    Nonempty (XuGap.ShortExpansion J fun c t => a (Real.exp t) • J.restore N O c) := by
  have ex {t : ℝ} (ht : -Real.log r ≤ t) : Real.exp (-t) ≤ r := by
    rw [← Real.le_log_iff_exp_le hr]; linarith
  refine ⟨{ order := N, n := 1, c := fun _ => (Ici (-Real.log r)).indicator fun t => a (Real.exp (-t))
            O := fun _ => O, R := fun _ => 0, local_c := fun _ t ht => ?_
            decay := ⟨0, 1, one_pos, by simp⟩, near := ?_ }⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, IntegrableOn, integrable_indicator_iff measurableSet_Ici,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ici]
    have c : ContinuousOn (fun t => a (Real.exp (-t))) (Icc (-Real.log r) t) :=
      ha.comp (Real.continuous_exp.comp continuous_neg).continuousOn fun u hu => ⟨Real.exp_pos _, ex hu.1⟩
    exact c.integrableOn_Icc.mono_set fun u hu => ⟨hu.1, hu.2.2⟩
  · filter_upwards [eventually_ge_atTop (-Real.log r)] with t ht c _
    refine Eq.trans ?_ (congrFun ((J.restore N).map_smul (a (Real.exp (-t))) O) c)
    simp [indicator_of_mem (mem_Ici.mpr ht)]

/-- A remainder with a power bound. -/
theorem small {C δ r : ℝ} {N : ℕ} (d0 : 0 < δ) (r0 : 0 < r) (X : ℝ → ℝ → H →L[ℂ] H)
    (h : ∀ s, 0 < s → s ≤ r → ∃ R : H →L[ℂ] H, ‖R‖ ≤ C * s ^ δ ∧ ∀ c, 0 < c → X c s = J.restore N R c) :
    Nonempty (XuGap.ShortExpansion J fun c t => X c (Real.exp t)) := by
  classical
  choose! R hR using h
  have ev : ∀ᶠ t in atTop, Real.exp (-t) ≤ r := by
    filter_upwards [eventually_ge_atTop (-Real.log r)] with t ht
    rw [← Real.le_log_iff_exp_le r0]; linarith
  refine ⟨{ order := N, n := 0, c := Fin.elim0, O := Fin.elim0, R := fun t => R (Real.exp (-t))
            local_c := fun i => i.elim0, decay := ⟨C, δ, d0, ?_⟩, near := ?_ }⟩
  · filter_upwards [ev] with t ht
    refine ((hR _ (Real.exp_pos _) ht).1).trans (le_of_eq ?_)
    rw [← Real.exp_mul]; congr 2; ring
  · filter_upwards [ev] with t ht c hc
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact ((hR _ (Real.exp_pos _) ht).2 c hc).symm
end general

/-! ## The two-point product at one distance -/
variable {T : Theory} (M : Model T)

theorem jself {E : ℝ} {v : T.H} : v ∈ T.U.low E ↔ M.J.cut E v = v := by
  have e : M.J.cut E = M.K.read ({p : E4 | p 0 ≤ E}.indicator 1) := by
    rw [XuGap.JointSpectrum.cut, M.read _ (XuGap.energySymbol_bounded E)]
    refine congrArg M.K.read (funext fun p => ?_)
    by_cases h : p 0 ≤ E
    · have : (lowMomentum p).1 ≤ E := h
      simp [XuGap.energySymbol, this, h]
    · have : ¬ (lowMomentum p).1 ≤ E := h
      simp [XuGap.energySymbol, this, h]
  rw [e]; exact M.K.low E v

theorem idem (E : ℝ) : M.J.cut E * M.J.cut E = M.J.cut E := M.J.larger E E le_rfl

theorem jmem (E : ℝ) (v : T.H) : M.J.cut E v ∈ T.U.low E := by
  rw [jself M]; exact congrArg (fun A : T.H →L[ℂ] T.H => A v) (idem M E)

/-- Operators on a band. -/
def OnBand (E : ℝ) (X : T.H →L[ℂ] T.H) : Prop := M.J.cut E * X * M.J.cut E = X
variable {M}

theorem OnBand.add {E : ℝ} {X Y : T.H →L[ℂ] T.H} (h : OnBand M E X) (k : OnBand M E Y) : OnBand M E (X + Y) := by
  unfold OnBand at *; rw [mul_add, add_mul, h, k]
theorem OnBand.smul {E : ℝ} {X : T.H →L[ℂ] T.H} (h : OnBand M E X) (z : ℂ) : OnBand M E (z • X) := by
  unfold OnBand at *; rw [mul_smul_comm, smul_mul_assoc, h]
theorem OnBand.restore (N : ℕ) (R : T.H →L[ℂ] T.H) {E : ℝ} (hE : 0 < E) : OnBand M E (M.J.restore N R E) := by
  unfold OnBand
  rw [M.J.restore_eq, ← mul_assoc, ← mul_assoc, (M.J.power_family N).left hE le_rfl, mul_assoc _ _ (M.J.cut E),
    (M.J.power_family N).right hE le_rfl]
theorem OnBand.pair (x y : XuGap.Spatial) (a b : Lab T) (r E : ℝ) :
    OnBand M E (M.C.linePair XuGap.physicalUnit x y a b r E) := by
  have e : M.C.linePair XuGap.physicalUnit x y a b r E = _ * _ * _ := rfl
  have u1 : E * (XuGap.physicalUnit : ℝ) = E := mul_one E
  unfold OnBand
  rw [e, u1, ← mul_assoc, ← mul_assoc, idem, mul_assoc _ _ (M.J.cut E), idem]

theorem OnBand.ext (h : SYM T) {E : ℝ} {X Y : T.H →L[ℂ] T.H} (hX : OnBand M E X) (hY : OnBand M E Y)
    (e : ∀ v w : T.U.smooth, (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E → ⟪(v : T.H), X w⟫_ℂ = ⟪(v : T.H), Y w⟫_ℂ) :
    X = Y := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
  have s := Band.low_le_smooth T.U h.spectrum E
  have k := e ⟨_, s (jmem M E v)⟩ ⟨_, s (jmem M E w)⟩ (jmem M E v) (jmem M E w)
  rw [← hX, ← hY]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← (M.J.cut_band E).hermitian, ← (M.J.cut_band E).hermitian]
  exact k

theorem pair_op (h : SYM T) (SO : Ward.ShortOperator) (PD : Ward.PairDictionary) {n m : ℕ} (S : T.ShortDistance n m)
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) {x : XuGap.Spatial} (hx : ‖x‖ = 1 / 2) :
    ∃ (C δ r : ℝ) (N : ℕ), 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∃ R : T.H →L[ℂ] T.H, ‖R‖ ≤ C * s ^ δ ∧
      ∀ E, 0 < E → M.C.linePair XuGap.physicalUnit x (-x) (lab T V 0) (lab T W 0) s E =
        S.cAt V W s ((2 : ℝ) • XuGap.spaceVector x) • M.J.restore 0 1 E +
          T.block E (S.dAt V W s ((2 : ℝ) • XuGap.spaceVector x)) + M.J.restore N R E := by
  obtain ⟨P1, -, P3, P4⟩ := PD T h M
  obtain ⟨C, δ, r, N, d0, r0, H⟩ := SO T h n m S V hV W hW
  refine ⟨C, δ, r, N, d0, r0, fun s s0 sr => ?_⟩
  set w := (2 : ℝ) • XuGap.spaceVector x with hw
  have x0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have xx : x ≠ -x := fun e => x0 (by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [e]; exact add_neg_cancel x
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero)
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, XuGap.spaceVector_norm, hx]; norm_num
  have w0 : w 0 = 0 := by
    have : XuGap.spaceVector x 0 = 0 := rfl
    simp [hw, this]
  have sw : (s / 2) • w = s • XuGap.spaceVector x := by rw [hw, smul_smul]; congr 1; ring
  obtain ⟨f, g, hf, hg, lim⟩ := P1 x (-x) xx s s0
  let Pr (v u : T.U.smooth) : ℂ := limUnder atTop fun j => ⟪(v : T.H), (T.field V (f j) (T.field W (g j) u) : T.H)⟫_ℂ
  have PrE (E : ℝ) (hE : 0 ≤ E) (v u : T.U.smooth) (hv : (v : T.H) ∈ T.U.low E) (hu : (u : T.H) ∈ T.U.low E) :
      Pr v u = ⟪(v : T.H), M.C.linePair XuGap.physicalUnit x (-x) (lab T V 0) (lab T W 0) s E u⟫_ℂ :=
    (lim V W E hE v u hv hu).limUnder_eq
  obtain ⟨R, Rn, hR⟩ := H s s0 sr w w1 w0 Pr ⟨f, g, by rw [sw]; exact hf, by
    rw [sw, ← smul_neg, ← map_neg]; exact hg, fun E hE v u hv hu => by
      rw [PrE E hE v u hv hu]; exact lim V W E hE v u hv hu⟩
  refine ⟨R, Rn, fun E hE => ?_⟩
  obtain ⟨N', O, hO⟩ := P3 (S.dAt V W s w)
  refine OnBand.ext h (OnBand.pair _ _ _ _ _ _) ((((OnBand.restore 0 1 hE).smul _).add ?_).add (OnBand.restore N R hE)) ?_
  · rw [hO E hE]; exact OnBand.restore _ _ hE
  · intro v u hv hu
    rw [← PrE E hE.le v u hv hu, hR E hE.le v u hv hu]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right]
    rw [P4 N R E hE v u hv hu, P4 0 1 E hE v u hv hu]
    simp [PoincareRep.energy]

/-- The product of two fields without number part at `x` and `-x`, `‖x‖ = 1/2`, has a short-distance expansion. -/
theorem pair_short (h : SYM T) (SO : Ward.ShortOperator) (PD : Ward.PairDictionary) (V W : T.L)
    {x : XuGap.Spatial} (hx : ‖x‖ = 1 / 2) :
    Nonempty (XuGap.ShortExpansion M.J fun c t =>
      M.C.linePair XuGap.physicalUnit x (-x) (lab T V 0) (lab T W 0) (Real.exp t) c) := by
  obtain ⟨n, hV⟩ := h.dim_top V
  obtain ⟨m, hW⟩ := h.dim_top W
  obtain ⟨S⟩ := h.expansion n m
  obtain ⟨-, P2, P3, -⟩ := PD T h M
  obtain ⟨C, δ, r, N, d0, r0, H⟩ := pair_op (M := M) h SO PD S hV hW hx
  set w := (2 : ℝ) • XuGap.spaceVector x with hw
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, XuGap.spaceVector_norm, hx]; norm_num
  haveI := h.dim_finite S.order
  let b := Module.finBasis ℂ (T.dim S.order)
  choose ℓ hℓ using fun i => (b.coord i).exists_extend
  have ex (s : ℝ) : S.dAt V W s w = ∑ i, ℓ i (S.dAt V W s w) • (b i : T.L) := by
    have k := congrArg Subtype.val (b.sum_repr ⟨S.dAt V W s w, S.D_mem _ _ V hV W hW⟩)
    rw [Submodule.coe_sum] at k
    refine k.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have := LinearMap.congr_fun (hℓ i) ⟨S.dAt V W s w, S.D_mem _ _ V hV W hW⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coord_apply] at this
    rw [this]; rfl
  choose K O hO using fun i => P3 (b i : T.L)
  have bl (s E : ℝ) (hE : 0 < E) : T.block E (S.dAt V W s w) =
      ∑ i, ℓ i (S.dAt V W s w) • M.J.restore (K i) (O i) E := by
    have e (U : T.L) : T.block E U = M.C.full (LabRot.inl T U) E := by
      have := P2 U 0 E hE
      rw [zero_smul, add_zero] at this; exact this.symm
    simp only [← hO _ E hE]
    rw [e]
    conv_lhs => rw [ex s]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, e]
  have cont (g : E4 × E4 → ℂ) (hg : ContinuousOn g (Theory.Shape (1 / 2) (S.r₀ (1 / 2)))) :
      ContinuousOn (fun s : ℝ => g ((s / 2) • w, -((s / 2) • w))) (Ioc 0 (S.r₀ (1 / 2))) := by
    refine hg.comp (by fun_prop) fun s hs => ?_
    have nX : ‖(s / 2) • w‖ = s / 2 := by
      rw [norm_smul, w1, mul_one, Real.norm_of_nonneg (by have := hs.1; positivity)]
    have dX : dist ((s / 2) • w) (-((s / 2) • w)) = s := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ ((s / 2) • w), norm_smul, nX]; norm_num; ring
    refine ⟨fun q => ?_, by rw [dX]; exact hs.2, ?_, ?_⟩
    · have := dist_eq_zero.mpr q
      rw [dX] at this; exact hs.1.ne' this
    · change ‖(s / 2) • w‖ ≤ 1 / 2 * dist ((s / 2) • w) (-((s / 2) • w)); rw [dX, nX]; linarith
    · change ‖-((s / 2) • w)‖ ≤ 1 / 2 * dist ((s / 2) • w) (-((s / 2) • w)); rw [norm_neg, dX, nX]; linarith
  have rp := S.r₀_pos (1 / 2)
  obtain ⟨A⟩ := single (J := M.J) (fun s => S.cAt V W s w) rp (cont _ (S.continuous (1 / 2) V hV W hW 0).1) 0 1
  obtain ⟨B⟩ := sum (J := M.J) Finset.univ (fun i c t => ℓ i (S.dAt V W (Real.exp t) w) • M.J.restore (K i) (O i) c)
    fun i => single (fun s => ℓ i (S.dAt V W s w)) rp (cont _ (S.continuous (1 / 2) V hV W hW (ℓ i)).2) _ _
  obtain ⟨D⟩ := small (J := M.J) d0 r0 (fun c s => M.C.linePair XuGap.physicalUnit x (-x) (lab T V 0) (lab T W 0) s c -
      (S.cAt V W s w • M.J.restore 0 1 c + ∑ i, ℓ i (S.dAt V W s w) • M.J.restore (K i) (O i) c)) fun s s0 sr => by
    obtain ⟨R, Rn, hR⟩ := H s s0 sr
    exact ⟨R, Rn, fun c hc => by beta_reduce; rw [hR c hc, bl s c hc, add_sub_cancel_left]⟩
  obtain ⟨AB⟩ := plus A B
  obtain ⟨F⟩ := plus AB D
  exact congr F (Eventually.of_forall fun t c _ => add_sub_cancel _ _)

/-! ## The words -/
theorem scaled {X : ℝ → ℝ → T.H →L[ℂ] T.H} (h : Nonempty (XuGap.ShortExpansion M.J X)) :
    Nonempty (XuGap.ShortExpansion M.J fun c t => (Real.exp t : ℂ) • X c t) := by
  obtain ⟨A⟩ := h
  refine times A (fun t => (Real.exp t : ℂ)) (by fun_prop) 1 fun t ht => ?_
  rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem minus {X Y : ℝ → ℝ → T.H →L[ℂ] T.H} (h : Nonempty (XuGap.ShortExpansion M.J X))
    (k : Nonempty (XuGap.ShortExpansion M.J Y)) : Nonempty (XuGap.ShortExpansion M.J fun c t => X c t - Y c t) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  obtain ⟨B'⟩ := times B (fun _ => -1) continuous_const 1 (by simp)
  obtain ⟨F⟩ := plus A B'
  exact congr F (Eventually.of_forall fun t c _ => by simp [sub_eq_add_neg])

theorem logN_short (h : SYM T) (SO : Ward.ShortOperator) (PD : Ward.PairDictionary) {s d : Lab T}
    (hs : s ∈ LinearMap.range (LabRot.inl T)) (hd : d ∈ LinearMap.range (LabRot.inl T))
    {x : XuGap.Spatial} (hx : ‖x‖ = 1 / 2) : Nonempty (XuGap.ShortExpansion M.J (M.C.logN x s d)) := by
  obtain ⟨V, rfl⟩ := hs
  obtain ⟨W, rfl⟩ := hd
  exact scaled (minus (pair_short h SO PD W V hx) (pair_short h SO PD V W hx))

theorem logM_short (h : SYM T) (SO : Ward.ShortOperator) (PD : Ward.PairDictionary) {s a d b : Lab T}
    (hs : s ∈ LinearMap.range (LabRot.inl T)) (ha : a ∈ LinearMap.range (LabRot.inl T))
    (hd : d ∈ LinearMap.range (LabRot.inl T)) (hb : b ∈ LinearMap.range (LabRot.inl T))
    {x : XuGap.Spatial} (hx : ‖x‖ = 1 / 2) : Nonempty (XuGap.ShortExpansion M.J (M.C.logM x s a d b)) := by
  obtain ⟨V, rfl⟩ := hs
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨D, rfl⟩ := hd
  obtain ⟨B, rfl⟩ := hb
  obtain ⟨P⟩ := minus (pair_short (M := M) h SO PD B V hx) (pair_short h SO PD V B hx)
  obtain ⟨Q⟩ := pair_short (M := M) h SO PD D A hx
  obtain ⟨R⟩ := pair_short (M := M) h SO PD A D hx
  obtain ⟨QR⟩ := plus Q R
  exact scaled (plus P QR)

/-! ## Labels without number part -/
variable (M)
theorem mem_bar (Di : Ward.Dictionary) (h : SYM T) (i) (v : Lab T) : M.F.bar i v ∈ LinearMap.range (LabRot.inl T) := by
  obtain ⟨k, k', -, -, a, -, -⟩ := Di T h M
  refine LabRot.lab_ind (p := fun v => M.F.bar i v ∈ LinearMap.range (LabRot.inl T)) (fun V z => ?_) v
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [(a V z).2]; exact ⟨_, rfl⟩
  · rw [(a V z).1]; exact ⟨_, rfl⟩
theorem mem_deriv (Di : Ward.Dictionary) (h : SYM T) (i j) (v : Lab T) :
    M.F.deriv i j v ∈ LinearMap.range (LabRot.inl T) := by
  obtain ⟨k, k', -, -, -, a, -⟩ := Di T h M
  refine LabRot.lab_ind (p := fun v => M.F.deriv i j v ∈ LinearMap.range (LabRot.inl T)) (fun V z => ?_) v
  beta_reduce; rw [a]; exact ⟨_, rfl⟩
theorem mem_q (Di : Ward.Dictionary) (h : SYM T) (z) (v : Lab T) :
    M.F.rightHook.q z v ∈ LinearMap.range (LabRot.inl T) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_bar M Di h 0 v)) (Submodule.smul_mem _ _ (mem_bar M Di h 1 v))
theorem mem_Qq (Di : Ward.Dictionary) (h : SYM T) (i z) (v : Lab T) :
    M.F.Q i (M.F.rightHook.q z v) ∈ LinearMap.range (LabRot.inl T) := by
  have e (j) : M.F.Q i (M.F.bar j v) ∈ LinearMap.range (LabRot.inl T) := by
    rw [eq_sub_iff_add_eq'.mpr (M.F.mixed i j v)]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_deriv M Di h i j v)) (mem_bar M Di h j _)
  change M.F.Q i (z 0 • M.F.bar 0 v + z 1 • M.F.bar 1 v) ∈ _
  rw [map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (e 0)) (Submodule.smul_mem _ _ (e 1))
end GoT.WardLib.ShortPair
