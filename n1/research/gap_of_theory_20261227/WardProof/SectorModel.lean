import WardDag.SectorModel
import WardLib.ModelLorentz
import WardLib.ModelPinned
import WardLib.ModelKin
import GoT.Stmt.FieldTranslation
import GoT.Stmt.RotationCovariance
import GoT.Lib.Move
import GoT.Lib.Point
import GoT.Proof.CalculusLaws

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.SectorModel
open GoT Ward Proof WardLib.ModelLorentz PoincareRep Lorentz
variable {T : Theory} (b : Base T)

def low (v : b.J.resolution.smooth) : T.U.smooth := ⟨v, b.smooth ▸ v.2⟩
def up (v : T.U.smooth) : b.J.resolution.smooth := ⟨v, b.smooth.symm ▸ v.2⟩

/-! ## Bands -/

theorem low_cont : Continuous lowMomentum := by
  have h := XuGap.splitPosition_continuous
  exact h.fst.prodMk h.snd.neg

def σ (j : ℕ) (p : E4) : ℂ := XuGap.sliceSymbol j (lowMomentum p)
theorem σ_bdd (j : ℕ) : BddSymbol (σ j) :=
  ⟨(XuGap.slice_bounded j).1.comp low_cont.measurable, 1, fun _ => XuGap.slice_unit _ _⟩
theorem σ_high (j : ℕ) (p : E4) (h : (j : ℝ) + 1 < p 0) : σ j p = 0 := by
  have : ¬ (lowMomentum p).1 ≤ (j : ℝ) + 1 := not_le.mpr h
  simp [σ, XuGap.sliceSymbol, this]
def B (j : ℕ) : T.H →L[ℂ] T.H := b.J.resolution.band j
theorem B_eq (j : ℕ) : B b j = b.K.read (σ j) := b.read _ (XuGap.slice_bounded j)

theorem read_trans {f : E4 → ℂ} (hf : BddSymbol f) (x : E4) (v : T.H) :
    T.U.trans x (b.K.read f v) = b.K.read f (T.U.trans x v) := by
  rw [← b.K.trans, ← b.K.trans]
  have p := congrArg (fun A : T.H →L[ℂ] T.H => A v) (b.K.mul _ _ (CalculusLaws.character_bdd x) hf)
  have q := congrArg (fun A : T.H →L[ℂ] T.H => A v) (b.K.mul _ _ hf (CalculusLaws.character_bdd x))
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

theorem P_op (X : T.H →L[ℂ] T.H) (hX : ∀ x v, T.U.trans x (X v) = X (T.U.trans x v)) (ν)
    (v u : T.U.smooth) (h : (u : T.H) = X v) : (T.U.P ν u : T.H) = X (T.U.P ν v) := by
  simp only [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, map_smul, gen_op X hX _ _ _ h]

theorem energy_op (X : T.H →L[ℂ] T.H) (hX : ∀ x v, T.U.trans x (X v) = X (T.U.trans x v)) (N : ℕ)
    (v u : T.U.smooth) (h : (u : T.H) = X v) : (T.U.energy N u : T.H) = X (T.U.energy N v) := by
  induction N with
  | zero => simpa only [Point.energy_zero] using h
  | succ N ih =>
    rw [Point.energy_succ, Point.energy_succ, Submodule.coe_add, Submodule.coe_add, map_add, ih, P_op X hX _ _ _ ih]

/-- On the band `j` the operator `1 + H` is at least `1 + j`. -/
theorem band_below (j : ℕ) (w : T.U.smooth) (hw : (w : T.H) = B b j w) :
    (1 + (j : ℝ)) * ‖(w : T.H)‖ ≤ ‖((w + T.U.P 0 w : T.U.smooth) : T.H)‖ := by
  rw [B_eq] at hw
  let g : E4 → ℂ := fun p => p 0 * σ j p * forwardCone.indicator 1 p
  have g0 : (T.U.P 0 w : T.H) = b.K.read g w := b.K.generator _ (σ_bdd j) (j + 1) (σ_high j) _ w 0 hw
  have hg : BddSymbol g := by
    refine ⟨((by fun_prop : Continuous fun p : E4 => ((p 0 : ℝ) : ℂ)).measurable.mul (σ_bdd j).1).mul
      ((measurable_const (a := (1 : ℂ))).indicator CalculusLaws.cone_meas), (j : ℝ) + 1, fun p => ?_⟩
    by_cases c : p ∈ forwardCone
    · by_cases l : (j : ℝ) + 1 < p 0
      · simp only [g, σ_high j p l, mul_zero, zero_mul, norm_zero]; positivity
      · have s : ‖σ j p‖ ≤ 1 := XuGap.slice_unit _ _
        simp only [g, Set.indicator_of_mem c, Pi.one_apply, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg c.1]
        nlinarith [not_lt.mp l, norm_nonneg (σ j p), c.1]
    · simp only [g, Set.indicator_of_not_mem c, mul_zero, norm_zero]; positivity
  have hs : BddSymbol fun p => σ j p + g p := by
    obtain ⟨m, C, hC⟩ := σ_bdd j
    obtain ⟨m', C', hC'⟩ := hg
    exact ⟨m.add m', C + C', fun p => (norm_add_le _ _).trans (add_le_add (hC p) (hC' p))⟩
  have e : ((w + T.U.P 0 w : T.U.smooth) : T.H) = b.K.read (fun p => σ j p + g p) w := by
    rw [b.K.add _ _ (σ_bdd j) hg, ContinuousLinearMap.add_apply, Submodule.coe_add, ← g0, ← hw]
  have := b.K.finite w
  have int {f : E4 → ℂ} (hf : BddSymbol f) : Integrable (fun p => ‖f p‖ ^ 2) (b.K.μ w) := by
    obtain ⟨m, C, hC⟩ := hf
    refine Integrable.of_bound (m.norm.pow_const 2).aestronglyMeasurable (C ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e, b.K.square _ hs, mul_pow]
  conv_lhs => rw [hw]
  rw [b.K.square _ (σ_bdd j), ← integral_const_mul]
  refine integral_mono_ae ((int (σ_bdd j)).const_mul _) (int hs) ?_
  have ae : ∀ᵐ p ∂(b.K.μ w), p ∈ forwardCone := b.K.support w
  filter_upwards [ae] with p c
  have q : σ j p + g p = ((1 + p 0 : ℝ) : ℂ) * σ j p := by
    simp only [g, Set.indicator_of_mem c, Pi.one_apply, mul_one]; push_cast; ring
  change (1 + (j : ℝ)) ^ 2 * ‖σ j p‖ ^ 2 ≤ ‖σ j p + g p‖ ^ 2
  rw [q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [c.1]), mul_pow]
  by_cases l : j = 0 ∨ (j : ℝ) < p 0
  · have : (j : ℝ) ≤ p 0 := by
      rcases l with l | l
      · rw [l]; simpa using c.1
      · exact l.le
    gcongr
  · have : σ j p = 0 := by
      have : ¬ (j = 0 ∨ (j : ℝ) < (lowMomentum p).1) := l
      simp only [σ, XuGap.sliceSymbol, this, false_and, if_false]
    simp [this]

theorem band_energy (N j : ℕ) (w : T.U.smooth) (hw : (w : T.H) = B b j w) :
    (1 + (j : ℝ)) ^ N * ‖(w : T.H)‖ ≤ ‖(T.U.energy N w : T.H)‖ := by
  induction N with
  | zero => simp [Point.energy_zero]
  | succ N ih =>
    have k := band_below b j (T.U.energy N w) (energy_op (B b j) (fun x v => by
      rw [B_eq]; exact read_trans b (σ_bdd j) x v) N w w hw)
    rw [← Point.energy_succ] at k
    refine le_trans ?_ k
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem BB (j : ℕ) (v : T.H) : B b j (B b j v) = B b j v := by
  have := b.J.resolution.diagonal j j v
  rwa [if_pos rfl] at this

/-- Upstream's seminorms are bounded by the energy norms. -/
theorem pieces_le (N : ℕ) (v : b.J.resolution.smooth) : b.J.resolution.pieces.p N v ≤ ‖(T.U.energy N (low b v) : T.H)‖ := by
  refine XuGap.EnergyPieces.least _ fun j => ?_
  let w : T.U.smooth := low b ⟨B b j v, b.J.resolution.band_smooth j v⟩
  have c (x v) : T.U.trans x (B b j v) = B b j (T.U.trans x v) := by rw [B_eq]; exact read_trans b (σ_bdd j) x v
  refine (band_energy b N j w (BB b j v).symm).trans ?_
  rw [energy_op (B b j) c N (low b v) w rfl]
  exact ((B b j).le_of_opNorm_le (b.J.resolution.contract j) _).trans (by rw [one_mul])

/-! ## Vacuum and generators -/

theorem cone_iff (p : E4) : (‖(lowMomentum p).2‖ ≤ (lowMomentum p).1) ↔ p ∈ forwardCone := by
  have n : ‖(lowMomentum p).2‖ ^ 2 = spaceSq p := by
    rw [lowMomentum, norm_neg, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [XuGap.splitPosition, spaceSq]
  change _ ≤ p 0 ↔ 0 ≤ p 0 ∧ spaceSq p ≤ p 0 ^ 2
  rw [← n]
  exact ⟨fun h => ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩, fun h => le_of_sq_le_sq h.2 h.1⟩

theorem jcut (E : ℝ) : b.J.cut E = b.K.read ({p : E4 | p 0 ≤ E}.indicator 1) := by
  rw [XuGap.JointSpectrum.cut, b.read _ (XuGap.energySymbol_bounded E)]
  refine congrArg b.K.read (funext fun p => ?_)
  by_cases h : p 0 ≤ E
  · have : (lowMomentum p).1 ≤ E := h
    simp [XuGap.energySymbol, this, h]
  · have : ¬ (lowMomentum p).1 ≤ E := h
    simp [XuGap.energySymbol, this, h]

theorem cut_vac (h : Core T) : b.J.cut 0 (T.Ω : T.H) = T.Ω := by
  rw [jcut]
  refine (b.K.low 0 _).mp fun f hf => ?_
  have z : PoincareRep.symbol f 0 = 0 := by
    by_contra n
    exact Set.disjoint_left.mp hf (subset_tsupport _ n) (by simp)
  have e : ∫ x, f x = PoincareRep.symbol f 0 := by simp [PoincareRep.symbol]
  simp only [h.vacuum_trans]
  rw [integral_smul_const, e, z, zero_smul]

theorem sym_eq (E : ℝ) (j : Fin 4) (p : E4) : XuGap.momentumSymbol j E (lowMomentum p) =
    (if j = 0 then 1 else -1 : ℂ) * ((p j : ℂ) * ({p : E4 | p 0 ≤ E}.indicator 1 p) * forwardCone.indicator 1 p) := by
  have c : ((XuGap.component j (lowMomentum p) : ℝ) : ℂ) = (if j = 0 then 1 else -1 : ℂ) * (p j : ℂ) := by
    rw [WardLib.ModelKin.comp]
    by_cases h : j = 0
    · subst h; simp
    · simp [h]
  rw [XuGap.momentumSymbol, c]
  by_cases a : p ∈ forwardCone
  · by_cases q : p 0 ≤ E
    · rw [if_pos ⟨(cone_iff p).mpr a, q⟩]; simp [a, q]
    · rw [if_neg fun h => q h.2]; simp [q]
  · rw [if_neg fun h => a ((cone_iff p).mp h.1)]; simp [a]

theorem cut_P (E : ℝ) (j : Fin 4) (w : T.U.smooth) :
    b.J.cut E ((if j = 0 then 1 else -1 : ℂ) • (T.U.P j w : T.H)) = b.J.read (XuGap.momentumSymbol j E) w := by
  have hc := CalculusLaws.ind_bdd E
  have tr (x v) : T.U.trans x (b.J.cut E v) = b.J.cut E (T.U.trans x v) := by rw [jcut]; exact read_trans b hc x v
  have sm : b.J.cut E (w : T.H) ∈ T.U.smooth := by
    change ContDiff ℝ ∞ fun x => T.U.trans x (b.J.cut E w)
    simp only [tr]
    exact ((b.J.cut E).restrictScalars ℝ).contDiff.comp (show ContDiff ℝ ∞ fun x => T.U.trans x (w : T.H) from w.2)
  have k := P_op (b.J.cut E) tr j w ⟨_, sm⟩ rfl
  rw [map_smul, ← k, b.K.generator _ hc E (fun p hp => by simp [hp]) (w : T.H) ⟨_, sm⟩ j (congrArg (fun A : T.H →L[ℂ] T.H => A w) (jcut b E)),
    b.read _ (XuGap.momentum_bounded _ _)]
  have bd : BddSymbol fun p : E4 => (p j : ℂ) * ({p : E4 | p 0 ≤ E}.indicator 1 p) * forwardCone.indicator 1 p := by
    have r (p : E4) : (p j : ℂ) * ({p : E4 | p 0 ≤ E}.indicator 1 p) * forwardCone.indicator 1 p =
        (if j = 0 then 1 else -1 : ℂ) * XuGap.momentumSymbol j E (lowMomentum p) := by
      rw [sym_eq, ← mul_assoc]; split_ifs <;> simp
    simp only [r]
    obtain ⟨m, C, hC⟩ := XuGap.momentum_bounded j E
    refine ⟨measurable_const.mul (m.comp low_cont.measurable), C, fun p => ?_⟩
    rw [norm_mul]
    have : ‖(if j = 0 then 1 else -1 : ℂ)‖ = 1 := by split_ifs <;> simp
    rw [this, one_mul]; exact hC _
  rw [← ContinuousLinearMap.smul_apply, ← b.K.smul _ _ bd]
  congr 2; funext p
  exact (sym_eq E j p).symm

/-! ## Charges commute with translations -/

theorem Q_move (h : Core T) (α) (x : E4) (v : T.U.smooth) :
    T.Q α (T.U.move x v) = T.U.move x (T.Q α v) ∧ T.Qb α (T.U.move x v) = T.U.move x (T.Qb α v) :=
  ⟨Move.comm_smooth h _ (T.Qb α) (fun v w => Move.star_charge h α v w) x
      (Move.comm_local h _ (T.δ α) (h.charge_vacuum α).1 (fun V g => (h.variation α V g).1) x) v,
    Move.comm_smooth h _ (T.Q α) (fun v w => h.charge_star α v w) x
      (Move.comm_local h _ (T.δb α) (h.charge_vacuum α).2 (fun V g => (h.variation α V g).2) x) v⟩

/-! ## Generated vectors -/
section Fields
variable {b} {Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)} (P : FieldPins b Φ)
include P

theorem act_gen {A : XuGap.CoreField b.J.resolution.smooth} (hA : A ∈ Φ.fields Set.univ) :
    ∀ v ∈ Φ.generated, A.act v ∈ Φ.generated := by
  intro v hv
  refine Submodule.span_induction (p := fun v _ => A.act v ∈ Φ.generated) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨⟨A, hA⟩ :: l, rfl⟩
  · show A.act 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
  · intro a c _ _ ha hc; show A.act _ ∈ _; rw [map_add]; exact Submodule.add_mem _ ha hc
  · intro c a _ ha; show A.act _ ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem field_split (V : T.L) (f : Test) (hf : HasCompactSupport ⇑f) (v : b.J.resolution.smooth) :
    up b (T.field V f (low b v)) = (Φ.smear (false, lab T V 0) f).act v + (Φ.smear (true, lab T V 0) f).act v := by
  refine Subtype.ext ?_
  have s : part T false V + part T true V = V := by
    simp only [part, Bool.false_eq_true, if_false, if_true]; module
  rw [Submodule.coe_add, P.smear f hf false V 0 v (low b v) rfl, P.smear f hf true V 0 v (low b v) rfl]
  simp only [Bool.false_eq_true, if_false, if_true, WardLib.ModelCharges.ext_apply, zero_mul, zero_smul, add_zero]
  conv_lhs => rw [← s]
  rw [map_add, LinearMap.add_apply]; rfl

theorem local_gen : ∀ w ∈ T.localVectors, up b w ∈ Φ.generated := by
  intro w hw
  refine Submodule.span_induction (p := fun w _ => up b w ∈ Φ.generated) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact Submodule.subset_span ⟨[], Subtype.ext P.vacuum⟩
    | cons p l ih =>
      have ih := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hp := hl p (List.mem_cons_self ..)
      have m (t : Bool) := act_gen P (A := Φ.smear (t, lab T p.1 0) p.2)
        ⟨_, p.2, hp, Set.subset_univ _, rfl⟩ _ ih
      have := Submodule.add_mem _ (m false) (m true)
      rw [← field_split P p.1 p.2 hp] at this
      simpa only [List.map_cons, List.prod_cons, Module.End.mul_apply] using this
  · exact Submodule.zero_mem _
  · intro a c _ _ ha hc; exact Submodule.add_mem _ ha hc
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

theorem cyclic (h : Core T) : Φ.cyclic := by
  intro v p
  choose w hw e using fun n : ℕ => h.cyclic (low b v) p (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⟨up b (w n), local_gen P _ (hw n)⟩, ?_⟩
  refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [map_sub_rev]
  exact (pieces_le b p _).trans (e n).le

/-! ## Rotation of names -/

theorem part_rot (h : Core T) (g : SL2 × SL2) (p : Bool) (V : T.L) : part T p (T.rot g V) = T.rot g (part T p V) := by
  simp only [part, map_smul, map_add, par_rot]

theorem rotate (h : Core T) {A : XuGap.LorentzAction b.J SL2} (hA : ActionPins b A) (a : SL2) (p : Bool) (l : Lab T)
    (x : E4) (u v : b.J.resolution.smooth) :
    (Φ.form (p, l)).read x u v = (Φ.form (p, act h a l)).read (A.position a x) (A.transform a u) (A.transform a v) := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  change (Φ.form (p, lab T V z)).read x u v = (Φ.form (p, act h a (lab T V z))).read _ _ _
  rw [act_lab, hA.position]
  refine congrFun (WardLib.ModelPinned.read_unique (f := fun x => (Φ.form (p, lab T V z)).read x u v)
    (g := fun x => (Φ.form (p, lab T (T.rot (a, cA a) V) z)).read (lorentz a x) (A.transform a u) (A.transform a v))
    (P.continuous _ _ _) ((P.continuous _ _ _).comp (LinearMap.continuous_of_finiteDimensional _)) fun k hk => ?_) x
  have hk' : HasCompactSupport ⇑(pb a k) := by
    refine HasCompactSupport.comp_homeomorph hk (lorE a⁻¹).toHomeomorph
  have q := integral_lorentz a fun x => pb a k x *
    (Φ.form (p, lab T (T.rot (a, cA a) V) z)).read x (A.transform a u) (A.transform a v)
  simp only [pb_apply] at q
  rw [q, ← Φ.sample _ k hk, ← Φ.sample _ (pb a k) hk', P.smear k hk p V z v (low b v) rfl]
  have tv : (A.transform a v : T.H) = (lo T a (low b v) : T.U.smooth) := hA.lor a v
  have tu : (A.transform a u : T.H) = T.U.lor a (u : T.H) := hA.lor a u
  rw [P.smear (pb a k) hk' p _ z (A.transform a v) (lo T a (low b v)) tv, tu, part_rot P h]
  have e := congrArg (fun X : Module.End ℂ T.U.smooth => (X (low b v) : T.H)) (ext_lor h a (part T p V) (if p then 0 else z) k)
  simp only [Module.End.mul_apply] at e
  rw [← e]
  exact ((T.U.lor a).inner_map_map _ _).symm

end Fields
end GoT.WardProof.SectorModel

open GoT Ward WardProof.SectorModel WardLib.ModelLorentz Lorentz in
theorem GoT.WardProof.SectorModel : GoT.Stmt.FieldTranslation → GoT.Stmt.RotationCovariance → GoT.Ward.SectorModel := by
  intro _ _ T h b A Φ hA P
  have vac : low b Φ.vacuum = T.Ω := Subtype.ext P.vacuum
  have cen (g : SL2) (v : T.H) : T.U.lor (-1) (T.U.lor g v) = T.U.lor g (T.U.lor (-1) v) := by
    have : (-1 : SL2) * g = g * -1 := by rw [neg_one_mul, mul_neg_one]
    have e := congrArg (fun B : T.H ≃ₗᵢ[ℂ] T.H => B v) (congrArg T.U.lor this)
    simpa only [map_mul] using e
  have ch (c : ℂ) (i : Fin 2) (D : Fin 2 → Module.End ℂ T.U.smooth)
      (hD : ∀ α x v, D α (T.U.move x v) = T.U.move x (D α v)) (x : E4) (v : T.U.smooth) :
      c • ∑ j, eps i j • (D j (T.U.move x v) : T.H) = T.U.trans x (c • ∑ j, eps i j • (D j v : T.H)) := by
    simp only [hD, map_smul, map_sum]; rfl
  have tl (x : E4) (v : b.J.resolution.smooth) : (b.J.translate x v : T.H) = (T.U.move x (low b v) : T.H) := b.trans x v
  refine ⟨{ fields := Φ, action := A, cyclic := cyclic P h
            ground := by rw [P.vacuum]; exact cut_vac b h
            unique := ?_
            fixed := fun a => by rw [P.vacuum, hA.lor]; exact h.vacuum_lor a
            generators := fun j E _ v => by rw [P.P j v (low b v) rfl]; exact cut_P b E j (low b v)
            grading := fun x => ?_
            gradedMotion := fun a v => by rw [hA.lor, P.grade, P.grade, hA.lor]; exact cen a v
            charge := fun i x v => Subtype.ext ?_
            chargeAdj := fun i x v => Subtype.ext ?_
            translate := P.translate
            mix := fun a i => Finsupp.single (i.1, act h a i.2) 1
            transform := fun a i x u v => ?_ }, rfl, rfl⟩
  · intro v o hv
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.mp (h.vacuum_unique v fun x => (b.trans x v).symm.trans (hv x))
    rw [P.vacuum, ← e, inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm] at o
    have : c = 0 := by simpa using o
    rw [← e, this, zero_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    have k := T.U.covariant (-1) (XuGap.jointVector x) v
    rw [lorentz_neg_one] at k
    have s := b.trans (XuGap.jointVector x)
    rw [XuGap.split_joint] at s
    change Φ.grade.sign (b.J.U x v) = b.J.U x (Φ.grade.sign v)
    rw [P.grade, P.grade, s, s]; exact k
  · rw [P.Q i _ (T.U.move x (low b v)) (tl x v), ch _ i T.Qb (fun α x v => (Q_move h α x v).2) x (low b v),
      ← P.Q i v (low b v) rfl]
    exact (b.trans x _).symm
  · rw [P.bar i _ (T.U.move x (low b v)) (tl x v), ch _ i T.Q (fun α x v => (Q_move h α x v).1) x (low b v),
      ← P.bar i v (low b v) rfl]
    exact (b.trans x _).symm
  · rw [Finsupp.sum_single_index (zero_mul _), one_mul]
    exact rotate P h hA a i.1 i.2 x u v
