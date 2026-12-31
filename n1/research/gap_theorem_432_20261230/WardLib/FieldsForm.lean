import GoT.Proof.CalculusLaws
import GoT.Stmt.PointBlocks
import GoT.Stmt.PointField
import WardLib.ModelCharges
import WardLib.ModelPinned
import XuGap.WeightedRay

namespace GoT.WardLib.MultipletMaps
end GoT.WardLib.MultipletMaps

/-! The point form of `V + z · 1` in upstream's type, from `PointField` and `PointBlocks`. For `FieldsModel`. -/

open GoT GoT.Ward Matrix Complex MeasureTheory Filter Topology

open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace GoT.WardLib.FieldsForm

open GoT.WardLib.ModelCharges GoT.WardLib.MultipletMaps GoT.WardLib.ModelPinned PoincareRep

variable {T : Theory}

/-! ## Bands -/

section Bands

variable (b : Base T)

theorem low_cont : Continuous lowMomentum := by
  have h := XuGap.splitPosition_continuous
  exact h.fst.prodMk h.snd.neg

theorem β_bdd (j : ℕ) : BddSymbol fun p => XuGap.sliceSymbol j (lowMomentum p) :=
  ⟨(XuGap.slice_bounded j).1.comp low_cont.measurable, 1, fun _ => XuGap.slice_unit _ _⟩

/-- The band projections. -/
def B (j : ℕ) : T.H →L[ℂ] T.H := b.J.resolution.band j

theorem B_eq (j : ℕ) : B b j = b.K.read fun p => XuGap.sliceSymbol j (lowMomentum p) :=
  b.read _ (XuGap.slice_bounded j)

theorem B_low (j : ℕ) (v : T.H) : B b j v ∈ T.U.low (j + 1) := by
  rw [b.K.low, B_eq]
  have k := congrArg (fun A : T.H →L[ℂ] T.H => A v) (b.K.mul _ _ (CalculusLaws.ind_bdd (j + 1)) (β_bdd j))
  refine k.symm.trans ?_
  congr 2; funext p
  by_cases h : p 0 ≤ (j : ℝ) + 1
  · simp [h]
  · have : ¬ (lowMomentum p).1 ≤ (j : ℝ) + 1 := h
    simp [XuGap.sliceSymbol, this]

theorem low_mono {E E' : ℝ} (h : E ≤ E') : T.U.low E ≤ T.U.low E' := fun _ hv f hf =>
  hv f (hf.mono_right fun _ hp => le_trans hp h)

theorem B_trans (j : ℕ) (x : E4) (v : T.H) : T.U.trans x (B b j v) = B b j (T.U.trans x v) := by
  rw [← b.K.trans, ← b.K.trans, B_eq]
  have p := congrArg (fun A : T.H →L[ℂ] T.H => A v) (b.K.mul _ _ (CalculusLaws.character_bdd x) (β_bdd j))
  have q := congrArg (fun A : T.H →L[ℂ] T.H => A v) (b.K.mul _ _ (β_bdd j) (CalculusLaws.character_bdd x))
  refine p.symm.trans (Eq.trans ?_ q)
  congr 2; funext p; ring

/-- A bounded operator that commutes with translations commutes with the generators. -/
theorem gen_op (X : T.H →L[ℂ] T.H) (hX : ∀ x v, T.U.trans x (X v) = X (T.U.trans x v)) (e : E4)
    (v u : T.U.smooth) (h : (u : T.H) = X v) : (T.U.gen e u : T.H) = X (T.U.gen e v) := by
  have d (w : T.U.smooth) : HasFDerivAt (fun x => T.U.trans x (w : T.H)) (fderiv ℝ (fun x => T.U.trans x (w : T.H)) 0) 0 :=
    ((ContDiff.differentiable (show ContDiff ℝ ∞ fun x => T.U.trans x (w : T.H) from w.2)
      (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt
  have p := (X.restrictScalars ℝ).hasFDerivAt.comp (0 : E4) (d v)
  have r := d u
  have q : (fun x => T.U.trans x (u : T.H)) = fun x => X (T.U.trans x (v : T.H)) := by
    funext x; rw [h, hX]
  rw [q] at r
  have c := r.unique p
  change fderiv ℝ (fun x => T.U.trans x (u : T.H)) 0 e = _
  rw [q]
  exact congrArg (fun T : E4 →L[ℝ] _ => T e) c

theorem energy_op (X : T.H →L[ℂ] T.H) (hX : ∀ x v, T.U.trans x (X v) = X (T.U.trans x v)) (N : ℕ)
    (v u : T.U.smooth) (h : (u : T.H) = X v) : (T.U.energy N u : T.H) = X (T.U.energy N v) := by
  induction N with
  | zero => simpa only [Point.energy_zero] using h
  | succ N ih =>
    rw [Point.energy_succ, Point.energy_succ, Submodule.coe_add, Submodule.coe_add, map_add, ih]
    congr 1
    simp only [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, map_smul, gen_op X hX _ _ _ ih]

/-- The sum of the first `n` bands. -/
def Sl (n : ℕ) : T.H →L[ℂ] T.H := b.J.resolution.slice n

theorem Sl_eq (n : ℕ) (v : T.H) : Sl b n v = ∑ j ∈ Finset.range n, B b j v := by
  rw [Sl, XuGap.UnitResolution.slice, _root_.sum_apply]; rfl

theorem Sl_trans (n : ℕ) (x : E4) (v : T.H) : T.U.trans x (Sl b n v) = Sl b n (T.U.trans x v) := by
  rw [Sl_eq, Sl_eq, map_sum]; exact Finset.sum_congr rfl fun j _ => B_trans b j x v

theorem Sl_tendsto (v : T.H) : Tendsto (fun n => Sl b n v) atTop (𝓝 v) := by
  simp only [Sl_eq]; exact b.J.resolution.exhaustive v

/-- Smooth vectors of upstream as smooth vectors of `T`. -/
def up : b.J.resolution.smooth ≃ₗ[ℂ] T.U.smooth := LinearEquiv.ofEq _ _ b.smooth

theorem up_val (v : b.J.resolution.smooth) : (up b v : T.H) = v := rfl

end Bands

/-! ## The point field -/

/-- A point field of `V`, as given by `PointField`. -/
structure Pt (V : T.L) where
  N : ℕ
  C : ℝ
  Φ : T.U.smooth →ₗ⋆[ℂ] T.U.smooth →ₗ[ℂ] ℂ
  C0 : 0 ≤ C
  bd : ∀ w v, ‖Φ w v‖ ≤ C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖
  cont : ∀ w v, Continuous (fun x => Φ (T.U.move (-x) w) (T.U.move (-x) v))
  int : ∀ (w v : T.U.smooth) (h : Test), ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ =
      ∫ x, h x * Φ (T.U.move (-x) w) (T.U.move (-x) v)

theorem pt_exists (PF : Stmt.PointField) (h : Core T) (V : T.L) : Nonempty (Pt V) := by
  obtain ⟨N, C, Φ, bd, r⟩ := PF T h V
  exact ⟨⟨N, |C|, Φ, abs_nonneg _, fun w v => (bd w v).trans (by gcongr; exact le_abs_self C),
    fun w v => (r w v).1, fun w v => (r w v).2⟩⟩

theorem move_zero' (v : T.U.smooth) : T.U.move (-0) v = v := by
  refine Subtype.ext ?_
  change T.U.trans (-0) (v : T.H) = v
  have e := T.U.trans_add 0 0 (v : T.H)
  rw [add_zero] at e
  rw [neg_zero]; exact ((T.U.trans 0).injective e).symm

/-- On bounded energy the point field is the block. -/
theorem Φ_block (PB : Stmt.PointBlocks) (h : Core T) {V : T.L} (q : Pt V) {E : ℝ} (E0 : 0 ≤ E) (w v : T.U.smooth)
    (hw : (w : T.H) ∈ T.U.low E) (hv : (v : T.H) ∈ T.U.low E) : q.Φ w v = ⟪(w : T.H), T.block E V v⟫_ℂ := by
  have k := ((PB T h).1 V E E0).1.2
  have e := congrFun (read_unique (q.cont w v)
    (g := fun x => ⟪T.U.trans (-x) w, T.block E V (T.U.trans (-x) v)⟫_ℂ)
    (((T.U.trans_continuous _).comp continuous_neg).inner
      ((T.block E V).continuous.comp ((T.U.trans_continuous _).comp continuous_neg)))
    fun f _ => (q.int w v f).symm.trans (k f v w hv hw)) 0
  have t (v : T.U.smooth) : T.U.trans (-0) (v : T.H) = v := congrArg Subtype.val (move_zero' v)
  simpa only [move_zero', t] using e

/-! ## The form of `V + z · 1` -/

section Form

variable (b : Base T) {V : T.L} (q : Pt V) (z : ℂ)

/-- Translation as a linear map. -/
def mv (x : E4) : Module.End ℂ T.U.smooth where
  toFun := T.U.move x
  map_add' v w := Subtype.ext (map_add (T.U.trans x) _ _)
  map_smul' c v := Subtype.ext (map_smul (T.U.trans x) _ _)

/-- The form at `x`. -/
def rd (x : E4) : b.J.resolution.smooth →ₗ⋆[ℂ] b.J.resolution.smooth →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => q.Φ (mv (-x) (up b u)) (mv (-x) (up b v)) + z * ⟪(u : T.H), (v : T.H)⟫_ℂ)
    (fun u u' v => by simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]; ring)
    (fun c u v => by
      simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left, smul_eq_mul]; ring)
    (fun u v v' => by simp only [map_add, Submodule.coe_add, inner_add_right]; ring)
    (fun c u v => by
      simp only [map_smul, Submodule.coe_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring)

theorem rd_apply (x : E4) (u v : b.J.resolution.smooth) :
    rd b q z x u v = q.Φ (mv (-x) (up b u)) (mv (-x) (up b v)) + z * ⟪(u : T.H), (v : T.H)⟫_ℂ := rfl

theorem rd_cont (u v : b.J.resolution.smooth) : Continuous fun x => rd b q z x u v :=
  (q.cont (up b u) (up b v)).add continuous_const

theorem rd_sample (f : Test) (hf : HasCompactSupport ⇑f) (u v : b.J.resolution.smooth) :
    ∫ x, f x * rd b q z x u v = ⟪(u : T.H), (ext T (V, z) f (up b v) : T.H)⟫_ℂ := by
  have i1 : Integrable fun x => f x * q.Φ (mv (-x) (up b u)) (mv (-x) (up b v)) :=
    (f.continuous.mul (q.cont _ _)).integrable_of_hasCompactSupport hf.mul_right
  have i2 : Integrable fun x => f x * (z * ⟪(u : T.H), (v : T.H)⟫_ℂ) := f.integrable.mul_const _
  simp only [rd_apply, mul_add]
  rw [integral_add i1 i2, integral_mul_const, ext_apply, Submodule.coe_add, inner_add_right, Submodule.coe_smul,
    inner_smul_right, up_val]
  have := q.int (up b u) (up b v) f
  rw [up_val] at this
  rw [this]
  refine congrArg₂ (· + ·) rfl ?_
  ring

theorem en_mv (N : ℕ) (x : E4) (v : T.U.smooth) : ‖(T.U.energy N (mv x v) : T.H)‖ = ‖(T.U.energy N v : T.H)‖ := by
  have : T.U.energy N (mv x v) = T.U.move x (T.U.energy N v) := Point.move_energy T.U N x v
  rw [this]; exact LinearIsometryEquiv.norm_map _ _

/-- One band of a smooth vector, and the first `n` bands. -/
def sB (j : ℕ) (v : b.J.resolution.smooth) : b.J.resolution.smooth := ⟨B b j v, b.J.resolution.band_smooth j v⟩

def sS (n : ℕ) (v : b.J.resolution.smooth) : b.J.resolution.smooth := ⟨Sl b n v, b.J.resolution.slice_smooth n v⟩

theorem sS_sum (n) (v : b.J.resolution.smooth) : sS b n v = ∑ j ∈ Finset.range n, sB b j v := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]; exact Sl_eq b n v

theorem en_tendsto (N : ℕ) (v : b.J.resolution.smooth) :
    Tendsto (fun n => ‖(T.U.energy N (up b (sS b n v - v)) : T.H)‖) atTop (𝓝 0) := by
  have e (n) : (T.U.energy N (up b (sS b n v - v)) : T.H) = Sl b n (T.U.energy N (up b v)) - (T.U.energy N (up b v)) := by
    rw [map_sub, map_sub, Submodule.coe_sub]
    congr 1
    exact energy_op (Sl b n) (Sl_trans b n) N _ _ rfl
  simp only [e]
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  exact Sl_tendsto b _

theorem rd_bound (x : E4) (u v : b.J.resolution.smooth) : ‖q.Φ (mv (-x) (up b u)) (mv (-x) (up b v))‖ ≤
    q.C * ‖(T.U.energy q.N (up b u) : T.H)‖ * ‖(T.U.energy q.N (up b v) : T.H)‖ := by
  have := q.bd (mv (-x) (up b u)) (mv (-x) (up b v))
  rwa [en_mv, en_mv] at this

theorem rd_tendsto (x : E4) (u v : b.J.resolution.smooth) :
    Tendsto (fun n => rd b q z x (sS b n u) (sS b n v)) atTop (𝓝 (rd b q z x u v)) := by
  simp only [rd_apply]
  refine Tendsto.add ?_ (((Sl_tendsto b _).inner (Sl_tendsto b _)).const_mul z)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let e (w : b.J.resolution.smooth) : ℝ := ‖(T.U.energy q.N (up b w) : T.H)‖
  have tri (n) : e (sS b n v) ≤ e (sS b n v - v) + e v := by
    have : e (sS b n v) = ‖(T.U.energy q.N (up b (sS b n v - v)) : T.H) + (T.U.energy q.N (up b v) : T.H)‖ := by
      rw [← Submodule.coe_add, ← map_add, ← map_add, sub_add_cancel]
    rw [this]; exact norm_add_le _ _
  have lim : Tendsto (fun n => q.C * e (sS b n u - u) * (e (sS b n v - v) + e v) + q.C * e u * e (sS b n v - v))
      atTop (𝓝 0) := by
    have a := en_tendsto b q.N u
    have c := en_tendsto b q.N v
    have l := ((a.const_mul q.C).mul (c.add_const (e v))).add (c.const_mul (q.C * e u))
    rwa [mul_zero, zero_mul, mul_zero, add_zero] at l
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  have s : q.Φ (mv (-x) (up b (sS b n u))) (mv (-x) (up b (sS b n v))) - q.Φ (mv (-x) (up b u)) (mv (-x) (up b v)) =
      q.Φ (mv (-x) (up b (sS b n u - u))) (mv (-x) (up b (sS b n v))) +
        q.Φ (mv (-x) (up b u)) (mv (-x) (up b (sS b n v - v))) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [s]
  refine (norm_add_le _ _).trans (add_le_add ((rd_bound b q x _ _).trans ?_) (rd_bound b q x _ _))
  exact mul_le_mul_of_nonneg_left (tri n) (mul_nonneg q.C0 (norm_nonneg _))

/-- The block between two bands. -/
def bl (V : T.L) (z : ℂ) (x : E4) (j k : ℕ) : T.H →L[ℂ] T.H :=
  (T.U.tr x).comp ((T.block ((j : ℝ) + k + 1) V + z • ContinuousLinearMap.id ℂ T.H).comp (T.U.tr (-x)))

theorem tr_norm (x : E4) : ‖T.U.tr x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact ((T.U.trans x).norm_map v).le

theorem bl_growth (PB : Stmt.PointBlocks) (h : Core T) (V : T.L) (z : ℂ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x j k, ‖bl V z x j k‖ ≤ C * (1 + (j : ℝ) + k) ^ m := by
  obtain ⟨C, N, C0, g⟩ := (PB T h).2.2.2.2.1 V
  refine ⟨N, C * 2 ^ N + ‖z‖, by positivity, fun x j k => ?_⟩
  have n1 : (1 : ℝ) ≤ (1 + (j : ℝ) + k) ^ N := one_le_pow₀ (by have := j.cast_nonneg (α := ℝ); have := k.cast_nonneg (α := ℝ); linarith)
  have a : ‖T.block ((j : ℝ) + k + 1) V + z • ContinuousLinearMap.id ℂ T.H‖ ≤ (C * 2 ^ N + ‖z‖) * (1 + (j : ℝ) + k) ^ N := by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((g _ (by positivity)).trans ?_) ?_
    · rw [mul_assoc, ← mul_pow]
      gcongr
      have := j.cast_nonneg (α := ℝ); have := k.cast_nonneg (α := ℝ); linarith
    · refine (norm_smul_le _ _).trans ?_
      gcongr
      exact ContinuousLinearMap.norm_id_le.trans n1
  calc _ ≤ ‖T.U.tr x‖ * (‖T.block ((j : ℝ) + k + 1) V + z • ContinuousLinearMap.id ℂ T.H‖ * ‖T.U.tr (-x)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * (((C * 2 ^ N + ‖z‖) * (1 + (j : ℝ) + k) ^ N) * 1) := by
        gcongr
        · exact tr_norm x
        · exact tr_norm (-x)
    _ = _ := by ring

theorem trans_adj (x : E4) (v w : T.H) : ⟪v, T.U.trans x w⟫_ℂ = ⟪T.U.trans (-x) v, w⟫_ℂ := by
  rw [← (T.U.trans (-x)).inner_map_map v, ← T.U.trans_add, neg_add_cancel]
  have : T.U.trans 0 w = w := by
    have := congrArg Subtype.val (move_zero' (T := T) 0)
    have e := T.U.trans_add 0 0 w
    rw [add_zero] at e
    exact ((T.U.trans 0).injective e).symm
  rw [this]

theorem bl_rd (PB : Stmt.PointBlocks) (h : Core T) (x : E4) (j k : ℕ) (u v : b.J.resolution.smooth) :
    ⟪B b j u, bl V z x j k (B b k v)⟫_ℂ = rd b q z x (sB b j u) (sB b k v) := by
  have j0 := j.cast_nonneg (α := ℝ)
  have k0 := k.cast_nonneg (α := ℝ)
  have m (i : ℕ) (w : b.J.resolution.smooth) (hi : (i : ℝ) + 1 ≤ j + k + 1) :
      ((mv (-x) (up b (sB b i w)) : T.U.smooth) : T.H) ∈ T.U.low ((j : ℝ) + k + 1) := by
    refine low_mono hi ?_
    change T.U.trans (-x) (B b i w) ∈ _
    rw [B_trans]; exact B_low b i _
  rw [rd_apply, Φ_block PB h q (by positivity) _ _ (m j u (by linarith)) (m k v (by linarith))]
  change ⟪B b j u, T.U.trans x ((T.block _ V + z • ContinuousLinearMap.id ℂ T.H) (T.U.trans (-x) (B b k v)))⟫_ℂ = _
  rw [trans_adj, _root_.add_apply, inner_add_right, _root_.smul_apply, inner_smul_right,
    ContinuousLinearMap.id_apply, LinearIsometryEquiv.inner_map_map]
  rfl

/-- The point form in upstream's type. -/
def form (PB : Stmt.PointBlocks) (h : Core T) : XuGap.PointForm b.J.resolution.pieces where
  read := rd b q z
  continuous := rd_cont b q z
  m := (bl_growth PB h V z).choose
  C := (bl_growth PB h V z).choose_spec.choose
  nonneg := (bl_growth PB h V z).choose_spec.choose_spec.1
  block := bl V z
  growth := (bl_growth PB h V z).choose_spec.choose_spec.2
  resolve x u v := by
    refine (rd_tendsto b q z x u v).congr fun n => ?_
    rw [sS_sum, sS_sum, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (bl_rd b q z PB h x j k u v).symm

end Form

end GoT.WardLib.FieldsForm
