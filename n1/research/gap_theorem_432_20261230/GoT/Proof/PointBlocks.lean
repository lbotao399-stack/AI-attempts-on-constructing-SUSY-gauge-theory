import GoT.Lib.Deriv
import GoT.Lib.Energy
import GoT.Lib.Shrink
import GoT.Stmt.BandFrame
import GoT.Stmt.FieldTranslation
import GoT.Stmt.PointBlocks
import GoT.Stmt.PointField

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.PointBlocks

open PoincareRep

section Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

theorem cut_mem (E : ℝ) (v : H) : U.cut E v ∈ U.low E := Submodule.starProjection_apply_mem _ _

theorem cut_self {E : ℝ} {v : H} (h : v ∈ U.low E) : U.cut E v = v :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem cut_idem (E : ℝ) (v : H) : U.cut E (U.cut E v) = U.cut E v := cut_self U (cut_mem U E v)

theorem cut_symm (E : ℝ) (v w : H) : ⟪U.cut E v, w⟫_ℂ = ⟪v, U.cut E w⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right _ v w

theorem cut_adj (E : ℝ) : ContinuousLinearMap.adjoint (U.cut E) = U.cut E :=
  (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (cut_symm U E) |>.symm

/-- The projection with values in the smooth vectors. -/
def scut (sp : U.SpectrumIn forwardCone) (E : ℝ) : H →ₗ[ℂ] U.smooth where
  toFun v := ⟨U.cut E v, Band.low_le_smooth U sp E (cut_mem U E v)⟩
  map_add' v w := Subtype.ext (by simp)
  map_smul' c v := Subtype.ext (by simp)

theorem energy_low (low : Stmt.LowEnergy) (sp : U.SpectrumIn forwardCone) {E : ℝ} (hE : 0 ≤ E)
    (N : ℕ) (v : U.smooth) (hv : (v : H) ∈ U.low E) :
    (U.energy N v : H) ∈ U.low E ∧ ‖(U.energy N v : H)‖ ≤ (1 + E) ^ N * ‖(v : H)‖ := by
  induction N with
  | zero => simpa [Point.energy_zero] using hv
  | succ N ih =>
    have k := (low H U sp E hE).2.2.2 0 (U.energy N v) ih.1
    rw [Point.energy_succ]
    refine ⟨Submodule.add_mem _ ih.1 k.1, (norm_add_le _ _).trans ?_⟩
    calc _ ≤ ‖(U.energy N v : H)‖ + E * ‖(U.energy N v : H)‖ := by gcongr; exact k.2
      _ = (1 + E) * ‖(U.energy N v : H)‖ := by ring
      _ ≤ (1 + E) * ((1 + E) ^ N * ‖(v : H)‖) := by gcongr; exact ih.2
      _ = _ := by ring

end Rep

variable {T : Theory}

/-! ## Uniqueness and formal properties -/

/-- The matrix element in the integral of `IsBlock`. -/
def el (X : T.H →L[ℂ] T.H) (w v : T.H) (x : E4) : ℂ :=
  ⟪T.U.trans (-x) w, X (T.U.trans (-x) v)⟫_ℂ

theorem el_cont (X : T.H →L[ℂ] T.H) (w v : T.H) : Continuous (el X w v) :=
  ((T.U.trans_continuous w).comp continuous_neg).inner
    (X.continuous.comp ((T.U.trans_continuous v).comp continuous_neg))

theorem el_int (X : T.H →L[ℂ] T.H) (w v : T.H) (h : Test) : Integrable fun x => h x * el X w v x :=
  h.integrable.mul_bdd (c := ‖w‖ * (‖X‖ * ‖v‖)) (el_cont X w v).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      gcongr
      refine (X.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map])

theorem el_zero (X : T.H →L[ℂ] T.H) (w v : T.H) : el X w v 0 = ⟪w, X v⟫_ℂ := by
  simp [el, Move.trans_zero]

theorem sandwich {E : ℝ} {X : T.H →L[ℂ] T.H}
    (h : X = (T.U.cut E).comp (X.comp (T.U.cut E))) (v : T.H) : X v = T.U.cut E (X (T.U.cut E v)) :=
  congrArg (fun B : T.H →L[ℂ] T.H => B v) h

theorem unique (sp : T.U.SpectrumIn forwardCone) {E : ℝ} {V : T.L} {X Y : T.H →L[ℂ] T.H}
    (hX : T.IsBlock E V X) (hY : T.IsBlock E V Y) : X = Y := by
  obtain ⟨e, he⟩ := exists_shrinks 0
  have k (v w : T.U.smooth) (hv : (v : T.H) ∈ T.U.low E) (hw : (w : T.H) ∈ T.U.low E) :
      ⟪(w : T.H), X v⟫_ℂ = ⟪(w : T.H), Y v⟫_ℂ := by
    rw [← el_zero, ← el_zero]
    refine tendsto_nhds_unique (shrink_lim he (el_cont X w v)) ?_
    have q : (fun j => ∫ x, e j x * el X w v x) = fun j => ∫ x, e j x * el Y w v x :=
      funext fun j => (hX.2 (e j) v w hv hw).symm.trans (hY.2 (e j) v w hv hw)
    rw [q]
    exact shrink_lim he (el_cont Y w v)
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [sandwich hX.1, sandwich hY.1, ← cut_symm, ← cut_symm]
  exact k (scut T.U sp E v) (scut T.U sp E w) (cut_mem _ _ _) (cut_mem _ _ _)

theorem isBlock_add {E : ℝ} {V W : T.L} {X Y : T.H →L[ℂ] T.H}
    (hX : T.IsBlock E V X) (hY : T.IsBlock E W Y) : T.IsBlock E (V + W) (X + Y) := by
  refine ⟨?_, fun h v w hv hw => ?_⟩
  · ext v
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, map_add]
    rw [← sandwich hX.1, ← sandwich hY.1]
  · have a := (integral_add (el_int X (w : T.H) v h) (el_int Y (w : T.H) v h)).symm
    have b : ⟪(w : T.H), (T.field (V + W) h v : T.H)⟫_ℂ =
        ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ + ⟪(w : T.H), (T.field W h v : T.H)⟫_ℂ := by simp
    rw [b, hX.2 h v w hv hw, hY.2 h v w hv hw]
    refine a.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [el, _root_.add_apply, inner_add_right, mul_add]

theorem isBlock_smul {E : ℝ} {V : T.L} {X : T.H →L[ℂ] T.H} (c : ℂ)
    (hX : T.IsBlock E V X) : T.IsBlock E (c • V) (c • X) := by
  refine ⟨?_, fun h v w hv hw => ?_⟩
  · ext v
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
    rw [← sandwich hX.1]
  · have b : ⟪(w : T.H), (T.field (c • V) h v : T.H)⟫_ℂ =
        c * ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ := by simp
    rw [b, hX.2 h v w hv hw, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [_root_.smul_apply, inner_smul_right]
    ring

theorem isBlock_cut {x y : ℝ} (hxy : x ≤ y) {V : T.L} {X : T.H →L[ℂ] T.H}
    (hX : T.IsBlock y V X) :
    T.IsBlock x V ((T.U.cut x).comp (X.comp (T.U.cut x))) := by
  refine ⟨?_, fun h v w hv hw => ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, cut_idem]
  · rw [hX.2 h v w (Point.low_mono T.U hxy hv) (Point.low_mono T.U hxy hw)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ContinuousLinearMap.comp_apply]
    rw [← cut_symm, cut_self T.U (Band.trans_mem_low T.U hv _),
      cut_self T.U (Band.trans_mem_low T.U hw _)]

theorem isBlock_star (s : Core T) {E : ℝ} {V : T.L} {X : T.H →L[ℂ] T.H}
    (hX : T.IsBlock E V X) : T.IsBlock E (T.star V) (ContinuousLinearMap.adjoint X) := by
  refine ⟨?_, fun h v w hv hw => ?_⟩
  · conv_lhs => rw [hX.1]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cut_adj]
    rfl
  · have a := s.field_star V (GoT.Deriv.cj h) h (fun x => by simp [GoT.Deriv.cj_apply]) w v
    rw [← inner_conj_symm, ← a, hX.2 _ w v hw hv, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, GoT.Deriv.cj_apply, conj_conj, inner_conj_symm,
      ContinuousLinearMap.adjoint_inner_right]

/-! ## Existence -/

theorem exists_block (low : Stmt.LowEnergy) (pf : Stmt.PointField) (s : Core T) (V : T.L) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ E, 0 ≤ E → ∃ X, T.IsBlock E V X ∧ ‖X‖ ≤ C * (1 + E) ^ N := by
  obtain ⟨N, C, Φ, b, r⟩ := pf T s V
  refine ⟨|C|, N + N, abs_nonneg _, fun E hE => ?_⟩
  let c := scut T.U s.spectrum E
  have cn (v : T.H) : ‖(T.U.energy N (c v) : T.H)‖ ≤ (1 + E) ^ N * ‖v‖ := by
    refine (energy_low T.U low s.spectrum hE N (c v) (cut_mem _ _ _)).2.trans ?_
    gcongr
    exact Submodule.norm_starProjection_apply_le _ _
  have bb (w v : T.H) : ‖Φ (c w) (c v)‖ ≤ |C| * (1 + E) ^ (N + N) * ‖w‖ * ‖v‖ := by
    refine (b _ _).trans ?_
    calc _ ≤ |C| * ((1 + E) ^ N * ‖w‖) * ((1 + E) ^ N * ‖v‖) := by
          gcongr
          · exact le_abs_self C
          · exact cn w
          · exact cn v
      _ = _ := by ring
  let B : T.H →L⋆[ℂ] T.H →L[ℂ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun w v => Φ (c w) (c v))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp))
    (|C| * (1 + E) ^ (N + N)) bb
  have hB (w v : T.H) : B w v = Φ (c w) (c v) := rfl
  let X := ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin B)
  have hX (w v : T.H) : ⟪w, X v⟫_ℂ = Φ (c w) (c v) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply, hB]
  have cc (v : T.H) : c (T.U.cut E v) = c v := Subtype.ext (cut_idem T.U E v)
  refine ⟨X, ⟨?_, fun h v w hv hw => ?_⟩, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← cut_symm, hX, hX, cc, cc]
  · rw [(r w v).2 h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have m (u : T.U.smooth) (hu : (u : T.H) ∈ T.U.low E) :
        c (T.U.trans (-x) u) = T.U.move (-x) u :=
      Subtype.ext (cut_self T.U (Band.trans_mem_low T.U hu _))
    simp only [hX, m v hv, m w hw]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have a : ‖X v‖ * ‖X v‖ ≤ |C| * (1 + E) ^ (N + N) * ‖X v‖ * ‖v‖ := by
      have e : ‖⟪X v, X v⟫_ℂ‖ = ‖X v‖ * ‖X v‖ := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [← e, hX]
      exact bb _ _
    rcases eq_or_ne ‖X v‖ 0 with z | z
    · rw [z]; positivity
    · have p : 0 < ‖X v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
      refine le_of_mul_le_mul_left (a.trans (le_of_eq ?_)) p
      ring

theorem block_spec (low : Stmt.LowEnergy) (pf : Stmt.PointField) (s : Core T) (V : T.L) {E : ℝ}
    (hE : 0 ≤ E) : T.IsBlock E V (T.block E V) := by
  obtain ⟨_, _, _, k⟩ := exists_block low pf s V
  have e : ∃ X, T.IsBlock E V X := (k E hE).imp fun _ h => h.1
  unfold Theory.block
  rw [dif_pos e]
  exact e.choose_spec

/-! ## The derivative -/

theorem exists_gen (fr : Stmt.BandFrame) (s : Core T) {E : ℝ} (hE : 0 ≤ E) (e : E4) :
    ∃ G : T.H →L[ℂ] T.H,
      HasDerivAt (fun r : ℝ => (T.U.tr (r • e)).comp (T.U.cut E)) G 0 ∧
      G = (T.U.cut E).comp G ∧ G = G.comp (T.U.cut E) ∧
      ∀ v : T.U.smooth, (v : T.H) ∈ T.U.low E → G v = T.U.gen e v := by
  obtain ⟨-, -, -, comm, L, hL⟩ := fr T.H T.U s.spectrum E hE
  have q : (fun r : ℝ => (T.U.tr (r • e)).comp (T.U.cut E)) =
      fun r : ℝ => L.L (XuGap.coordinates (r • e)) * T.U.cut E := by
    funext r
    rw [(hL _).1]
    ext v
    simp [_root_.mul_apply_eq_comp, cut_idem]
  have d : DifferentiableAt ℝ (fun r : ℝ => (T.U.tr (r • e)).comp (T.U.cut E)) 0 := by
    rw [q]
    have l : Differentiable ℝ fun r : ℝ => XuGap.coordinates (r • e) :=
      XuGap.coordinates.differentiable.comp (differentiable_id.smul_const e)
    exact ((L.diffL.comp l).mul_const _) 0
  refine ⟨_, d.hasDerivAt, ?_, ?_, fun v hv => ?_⟩
  · refine d.hasDerivAt.unique ((d.hasDerivAt.const_mul (T.U.cut E)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))
    change _ = (T.U.cut E).comp ((T.U.tr (r • e)).comp (T.U.cut E))
    have c := comm (r • e)
    ext v
    have c' := congrArg (fun A : T.H →L[ℂ] T.H => A v) c
    simp only [ContinuousLinearMap.comp_apply] at c' ⊢
    rw [c', cut_idem]
  · refine d.hasDerivAt.unique ((d.hasDerivAt.mul_const (T.U.cut E)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))
    change _ = ((T.U.tr (r • e)).comp (T.U.cut E)).comp (T.U.cut E)
    ext v
    simp [cut_idem]
  · have a := (((ContinuousLinearMap.apply ℂ T.H (v : T.H)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d.hasDerivAt)
    refine a.unique ((Deriv.orbit_deriv v e).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))
    change T.U.trans (r • e) (T.U.cut E v) = _
    rw [cut_self T.U hv]

/-- The commutator of a generator with a block is the block of the derivative. -/
theorem isBlock_der (ft : Stmt.FieldTranslation) (s : Core T) {E : ℝ} {V : T.L}
    {B G : T.H →L[ℂ] T.H} (hB : T.IsBlock E V B) (μ : Fin 4)
    (g1 : G = (T.U.cut E).comp G) (g2 : G = G.comp (T.U.cut E))
    (g3 : ∀ v : T.U.smooth, (v : T.H) ∈ T.U.low E →
      G v = T.U.gen (EuclideanSpace.single μ 1) v) :
    T.IsBlock E ((if μ = 0 then -I else 1 : ℂ) • T.der μ V) (G.comp B - B.comp G) := by
  have g1' (v) : T.U.cut E (G v) = G v := (congrArg (fun A : T.H →L[ℂ] T.H => A v) g1).symm
  have g2' (v) : G (T.U.cut E v) = G v := (congrArg (fun A : T.H →L[ℂ] T.H => A v) g2).symm
  have b1 (v) : T.U.cut E (B v) = B v := by rw [sandwich hB.1, cut_idem]
  have b2 (v) : B (T.U.cut E v) = B v := by
    rw [sandwich hB.1, cut_idem, ← sandwich hB.1]
  refine ⟨?_, fun h v w hv hw => ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub, g1', g2', b1, b2]
  set e : E4 := EuclideanSpace.single μ 1
  have gl (u : T.U.smooth) (hu : (u : T.H) ∈ T.U.low E) : (T.U.gen e u : T.H) ∈ T.U.low E := by
    rw [← g3 u hu, ← g1']; exact cut_mem _ _ _
  have f : T.U.gen e * T.field V h - T.field V h * T.U.gen e =
      T.field ((if μ = 0 then -I else 1 : ℂ) • T.der μ V) h := by
    have k := ft T s μ V h
    have t (c d : ℂ) (q : d * c = 1) (X Y : Module.End ℂ T.U.smooth) :
        d • (c • X - c • Y) = X - Y := by
      ext v
      simp only [LinearMap.sub_apply, Submodule.coe_sub,
        smul_sub, smul_smul, q, one_smul]
    simp only [P, smul_mul_assoc, mul_smul_comm] at k
    rw [map_smul, LinearMap.smul_apply, ← t (if μ = 0 then -I else I) (if μ = 0 then I else -I)
      (by split_ifs <;> simp), k]
    split_ifs <;> simp [smul_smul]
  have p (x : E4) : ⟪T.U.trans (-x) (w : T.H), (G.comp B - B.comp G) (T.U.trans (-x) v)⟫_ℂ =
      -el B (T.U.gen e w) v x - el B w (T.U.gen e v) x := by
    have m (u : T.U.smooth) (hu : (u : T.H) ∈ T.U.low E) :
        G (T.U.trans (-x) u) = T.U.trans (-x) (T.U.gen e u : T.H) := by
      have := g3 (T.U.move (-x) u) (Band.trans_mem_low T.U hu _)
      rw [Point.gen_move] at this
      exact this
    let u : T.U.smooth := ⟨B (T.U.trans (-x) v), Band.low_le_smooth T.U s.spectrum E (by
      rw [← b1]; exact cut_mem _ _ _)⟩
    have a : ⟪T.U.trans (-x) (w : T.H), G (B (T.U.trans (-x) v))⟫_ℂ =
        -⟪T.U.trans (-x) (T.U.gen e w : T.H), B (T.U.trans (-x) v)⟫_ℂ := by
      have k := Energy.gen_inner T.U e u (T.U.move (-x) w)
      rw [Point.gen_move, ← g3 u (by change B _ ∈ _; rw [← b1]; exact cut_mem _ _ _)] at k
      exact k
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, inner_sub_right, a, m v hv, el]
  simp only [p]
  rw [← f]
  have i1 := hB.2 h v (T.U.gen e w) hv (gl w hw)
  have i2 := hB.2 h (T.U.gen e v) w (gl v hv) hw
  have q : ∀ x, h x * (-el B (T.U.gen e w) v x - el B w (T.U.gen e v) x) =
      -(h x * el B (T.U.gen e w) v x) - h x * el B w (T.U.gen e v) x := fun x => by ring
  simp only [q]
  have q' := integral_sub (el_int B (T.U.gen e w : T.H) v h).neg (el_int B (w : T.H) (T.U.gen e v) h)
  simp only [Pi.neg_apply, integral_neg] at q'
  rw [q']
  refine Eq.trans ?_ (congrArg₂ (fun a b => -a - b) i1 i2)
  rw [LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right, Module.End.mul_apply,
    Module.End.mul_apply, Energy.gen_inner]

theorem line (ft : Stmt.FieldTranslation) (fr : Stmt.BandFrame) (low : Stmt.LowEnergy)
    (pf : Stmt.PointField) (s : Core T) (V : T.L) {E : ℝ} (hE : 0 ≤ E) (μ : Fin 4) :
    HasLineDerivAt ℝ (fun x : E4 => (T.U.tr x).comp ((T.block E V).comp (T.U.tr (-x))))
      ((if μ = 0 then -I else 1 : ℂ) • T.block E (T.der μ V)) 0 (EuclideanSpace.single μ 1) := by
  obtain ⟨G, d, g1, g2, g3⟩ := exists_gen fr s hE (EuclideanSpace.single μ 1)
  have hB := block_spec low pf s V hE
  rw [unique s.spectrum (isBlock_smul _ (block_spec low pf s (T.der μ V) hE))
    (isBlock_der ft s hB μ g1 g2 g3)]
  set B := T.block E V
  set e : E4 := EuclideanSpace.single μ 1
  have comm := (fr T.H T.U s.spectrum E hE).2.2.2.1
  have d' : HasDerivAt (fun r : ℝ => (T.U.tr (-(r • e))).comp (T.U.cut E)) (-G) 0 := by
    have d0 : HasDerivAt (fun r : ℝ => (T.U.tr (r • e)).comp (T.U.cut E)) G (-(0 : ℝ)) := by
      rwa [neg_zero]
    have := HasDerivAt.scomp (0 : ℝ) d0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have k := (d.mul_const B).mul d'
  have t0 : (T.U.tr 0) = 1 := ContinuousLinearMap.ext fun v => Move.trans_zero T.U v
  have b1 (v) : T.U.cut E (B v) = B v := by rw [sandwich hB.1, cut_idem]
  have b2 (v) : B (T.U.cut E v) = B v := by
    rw [sandwich hB.1, cut_idem, ← sandwich hB.1]
  unfold HasLineDerivAt
  refine (k.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · ext v
    have c := congrArg (fun A : T.H →L[ℂ] T.H => A v) (comm (-(r • e)))
    simp only [ContinuousLinearMap.comp_apply] at c
    simp only [zero_add, Pi.mul_apply, _root_.mul_apply_eq_comp, ContinuousLinearMap.comp_apply, c, b1, b2]
  · ext v
    simp only [zero_smul, neg_zero, t0, _root_.mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      _root_.add_apply, _root_.sub_apply, _root_.one_apply_eq_self, _root_.neg_apply, map_neg, b1, b2]
    abel

end GoT.PointBlocks

theorem GoT.Proof.PointBlocks : GoT.Stmt.PointField → GoT.Stmt.LowEnergy → GoT.Stmt.EnergyDense →
    GoT.Stmt.FieldTranslation → GoT.Stmt.BandFrame → GoT.Stmt.PointBlocks := by
  intro pf low _ ft fr T s
  have sp := s.spectrum
  have bl := fun V {E} => PointBlocks.block_spec (E := E) low pf s V
  refine ⟨fun V E hE => ⟨bl V hE, fun X hX => PointBlocks.unique sp hX (bl V hE)⟩,
    fun E hE c V W => ?_, fun V x y hx hxy => ?_, fun V E hE => ?_, fun V => ?_,
    fun V E hE μ => PointBlocks.line ft fr low pf s V hE μ⟩
  · exact PointBlocks.unique sp (bl _ hE)
      (PointBlocks.isBlock_add (PointBlocks.isBlock_smul c (bl V hE)) (bl W hE))
  · exact PointBlocks.unique sp (bl V hx) (PointBlocks.isBlock_cut hxy (bl V (hx.trans hxy)))
  · exact PointBlocks.unique sp (bl _ hE) (PointBlocks.isBlock_star s (bl V hE))
  · obtain ⟨C, N, C0, k⟩ := PointBlocks.exists_block low pf s V
    refine ⟨C, N, C0, fun E hE => ?_⟩
    obtain ⟨X, hX, b⟩ := k E hE
    rwa [PointBlocks.unique sp (bl V hE) hX]
