import WardLib.ModelLorentz
import WardLib.Sl2Weight
import WardDag.FrameExists
import GoT.Stmt.VacuumValue
import GoT.Stmt.RotationCovariance
open GoT GoT.Ward GoT.Lorentz Matrix Complex MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GoT.WardProof
namespace FrameExists
open GoT.WardLib.ModelLorentz GoT.WardLib.ModelCharges GoT.WardLib.ModelLabels GoT.WardLib.ModelPinned GoT.WardLib
variable {T : Theory}
set_option maxHeartbeats 1000000

/-! ### Real tests and point labels -/
theorem realTests (M : Model T) : M.C.realTests := by
  intro f _ hr p a
  have z : (M.C.test f).2.1 = 0 := by
    ext x
    have a := M.test f x
    have b := hr x
    have r1 := Complex.conj_eq_iff_im.mp ((M.C.test f).1.2 x)
    have r2 := Complex.conj_eq_iff_im.mp ((M.C.test f).2.2 x)
    have k := congrArg Complex.im a
    rw [Complex.conj_eq_iff_im.mp b] at k
    simp [r1, r2] at k
    exact Complex.ext k.symm r2
  revert a
  refine lab_ind fun V w => LinearMap.ext fun v => Subtype.ext ?_
  rw [M.smear _ p V w v (low M v) rfl, z]; simp

/-- The full point form of a label. -/
def pf (M : Model T) (l : Lab T) (x : E4) (a b : M.J.resolution.smooth) : ℂ :=
  (M.Z.fields.form (false, l)).read x a b + (M.Z.fields.form (true, l)).read x a b
theorem point_pf (M : Model T) (l) (a b) : M.C.point l a b = pf M l 0 a b := by
  simp only [XuGap.MultipletChart.point, M.label, pf]
theorem pf_cont (M : Model T) (l) (a b) : Continuous fun x => pf M l x a b :=
  ((M.Z.fields.form _).continuous _ _).add ((M.Z.fields.form _).continuous _ _)

theorem read_int (M : Model T) (p : Bool) (V : T.L) (z : ℂ) (k : Test) (hk : HasCompactSupport ⇑k) (a b) :
    ∫ x, k x * (M.Z.fields.form (p, lab T V z)).read x a b =
      ⟪(a : T.H), (ext T (part T p V, if p then 0 else z) k (low M b) : T.H)⟫_ℂ := by
  rw [← M.Z.fields.sample _ k hk]
  erw [smear_pinned M p V z k hk b (low M b) rfl]

theorem part_add (V : T.L) : part T false V + part T true V = V := by simp [part]; module

theorem pf_int (M : Model T) (V : T.L) (z : ℂ) (k : Test) (hk : HasCompactSupport ⇑k) (a b) :
    ∫ x, k x * pf M (lab T V z) x a b = ⟪(a : T.H), (ext T (V, z) k (low M b) : T.H)⟫_ℂ := by
  have i (p : Bool) : Integrable fun x => k x * (M.Z.fields.form (p, lab T V z)).read x a b :=
    (k.continuous.mul ((M.Z.fields.form _).continuous _ _)).integrable_of_hasCompactSupport hk.mul_right
  simp only [pf, mul_add]
  rw [integral_add (i _) (i _), read_int M _ _ _ k hk, read_int M _ _ _ k hk, ← inner_add_right, ← Submodule.coe_add,
    ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add]
  simp [part_add]

theorem part_part (p q : Bool) (V : T.L) : part T q (part T p V) = if q = p then part T p V else 0 := by
  cases p <;> cases q <;> simp [part, par_par] <;> module

theorem pointLabels (M : Model T) : XuGap.NativeSchwartz.pointLabels M.C := by
  rintro ⟨p, l⟩
  revert l
  refine lab_ind fun V z => ⟨lab T (part T p V) (if p then 0 else z), fun a b => ?_⟩
  rw [point_pf]
  refine congrFun (read_unique (pf_cont M _ a b) ((M.Z.fields.form _).continuous a b) fun k hk => ?_) 0
  rw [pf_int M _ _ k hk, read_int M _ _ _ k hk]

/-! ### Covariance of the forms -/
theorem low_trans (M : Model T) (g : SL2) (b : M.J.resolution.smooth) :
    low M (M.Z.action.transform g b) = lo T g (low M b) := Subtype.ext (M.lor g b)

theorem pb_compact (A : SL2) (k : Test) (hk : HasCompactSupport ⇑k) : HasCompactSupport ⇑(pb A k) := by
  have : ⇑(pb A k) = k ∘ (lorE A⁻¹).toHomeomorph := rfl
  rw [this]; exact hk.comp_homeomorph _

theorem pf_lor (h : Core T) (M : Model T) (g : SL2) (V : T.L) (z : ℂ) (a b) (x : E4) :
    pf M (lab T V z) x a b = pf M (lab T (T.rot (g, cA g) V) z) (lorentz g x)
      (M.Z.action.transform g a) (M.Z.action.transform g b) := by
  refine congrFun (read_unique (pf_cont M _ a b)
    ((pf_cont M _ _ _).comp (LinearMap.continuous_of_finiteDimensional (lorentz g))) fun k hk => ?_) x
  rw [pf_int M _ _ k hk]
  let F : E4 → ℂ := fun y => pb g k y * pf M (lab T (T.rot (g, cA g) V) z) y
    (M.Z.action.transform g a) (M.Z.action.transform g b)
  have e : ∀ x : E4, k x * pf M (lab T (T.rot (g, cA g) V) z) (lorentz g x)
      (M.Z.action.transform g a) (M.Z.action.transform g b) = F (lorentz g x) := fun x => by
    simp only [F, pb_apply]
  have e' := (integral_congr_ae (μ := (volume : Measure E4)) (Filter.Eventually.of_forall e)).trans (integral_lorentz g F)
  refine Eq.trans ?_ e'.symm
  simp only [F]
  rw [pf_int M _ _ _ (pb_compact g k hk), low_trans]
  have q := congrArg (fun X : Module.End ℂ T.U.smooth => (X (low M b) : T.H)) (ext_lor h g V z k)
  simp only [Module.End.mul_apply] at q
  rw [← q]
  change _ = ⟪(M.Z.action.motion g).W a, T.U.lor g (ext T (V, z) k (low M b) : T.U.smooth)⟫_ℂ
  rw [M.lor]
  exact ((T.U.lor g).inner_map_map _ _).symm

/-! ### The spin matrices -/
def spinHom : SL2 →* Module.End ℂ XuGap.WeylPair where
  toFun g := Matrix.mulVecLin (g.1.map conj)
  map_one' := by
    refine LinearMap.ext fun u => ?_
    have : ((1 : SL2).1.map conj) = 1 := by change (cA 1).1 = _; rw [map_one]; rfl
    rw [this]; simp
  map_mul' A B := by
    refine LinearMap.ext fun u => ?_
    have : ((A * B).1.map conj) = A.1.map conj * B.1.map conj := by change (cA (A * B)).1 = _; rw [map_mul]; rfl
    rw [this]; simp [Matrix.mulVecLin_mul]
theorem spinHom_apply (g : SL2) (u) : spinHom g u = (g.1.map conj) *ᵥ u := rfl

def kin (M : Model T) : XuGap.SpinKinematics M.Z.action where
  matrix := spinHom
  proper g := by
    have := (cA g).2
    rw [Matrix.det_fin_two] at this
    simp only [cA_val, Matrix.map_apply] at this
    simp [XuGap.unitSpin, spinHom_apply, XuGap.spinUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
    linear_combination this
  full X hX := by
    let N : M2 := Matrix.of fun i j => X (XuGap.spinUnit j) i
    have d : N.det = 1 := by rw [Matrix.det_fin_two]; simp only [N, Matrix.of_apply]; unfold XuGap.unitSpin at hX; linear_combination hX
    refine ⟨cA ⟨N, d⟩, LinearMap.ext fun u => ?_⟩
    conv_rhs => rw [← XuGap.spinUnit_expansion u]
    ext i
    simp [spinHom_apply, cA_val, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rowMeas u := by
    refine Continuous.measurable (continuous_pi fun i => ?_)
    simp only [spinHom_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    exact ((continuous_conj.comp (entry_cont _ _)).mul continuous_const).add
      ((continuous_conj.comp (entry_cont _ _)).mul continuous_const)
  momMeas := by
    simp only [momenta_eq M]
    exact lorentz_cont.measurable
  dual g k u z := by
    rw [ModelKin.dotted g _ (fun u => spinHom_apply g u), spinHom_apply]
    refine ModelKin.dual g k _ ?_ u z
    have := congrArg mink (momenta M g k)
    rw [mink_lorentz] at this
    change g.1ᴴ * _ * g.1ᴴᴴ = _ at this
    rwa [Matrix.conjTranspose_conjTranspose] at this

theorem dotted_kin (M : Model T) (g : SL2) (z) : XuGap.dottedMap ((kin M).matrix g) z = g.1 *ᵥ z :=
  ModelKin.dotted g _ (fun u => spinHom_apply g u) z

theorem inv_entries (A : SL2) : (A⁻¹).1 0 0 = A.1 1 1 ∧ (A⁻¹).1 0 1 = -A.1 0 1 ∧ (A⁻¹).1 1 0 = -A.1 1 0 ∧
    (A⁻¹).1 1 1 = A.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

theorem charge_law (h : Core T) (M : Model T) (g : SL2) (u : XuGap.WeylPair) (x) :
    M.Z.coreQ (spinHom g u) (M.Z.action.transform g x) = M.Z.action.transform g (M.Z.coreQ u x) := by
  refine Subtype.ext ?_
  have q (i) (x) := M.Q i x (low M x) rfl
  have k (α) := congrArg (fun X : Module.End ℂ T.U.smooth => (X (low M x) : T.H)) (lo_Qb h g α)
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fin.sum_univ_two, Submodule.coe_add,
    Submodule.coe_smul] at k
  change ((spinHom g u) 0 • (M.Z.fields.susy.Q 0 _ : T.H) + (spinHom g u) 1 • (M.Z.fields.susy.Q 1 _ : T.H)) =
    (M.Z.action.motion g).W (u 0 • (M.Z.fields.susy.Q 0 x : T.H) + u 1 • (M.Z.fields.susy.Q 1 x : T.H))
  rw [q, q, q, q, low_trans, M.lor]
  have k' (α) : T.U.lor g (T.Qb α (low M x) : T.H) = _ := k α
  obtain ⟨a, b, c, d⟩ := inv_entries g
  simp only [Fin.sum_univ_two, map_add, map_smul, k', a, b, c, d, spinHom_apply, Matrix.mulVec, dotProduct, eps, Matrix.map_apply]
  simp
  module

/-! ### The action on the multiplet -/
theorem hook_right (h : Core T) (M : Model T) (g : SL2) (u : XuGap.WeylPair) (l) :
    act h g (M.F.rightHook.q u l) = M.F.rightHook.q (g.1 *ᵥ u) (act h g l) := by
  revert l
  refine lab_ind fun V z => ?_
  change act h g (u 0 • M.F.bar 0 _ + u 1 • M.F.bar 1 _) = (g.1 *ᵥ u) 0 • M.F.bar 0 _ + (g.1 *ᵥ u) 1 • M.F.bar 1 _
  obtain ⟨a, b, c, d⟩ := inv_entries g
  simp only [act_lab, bar_lab M h, map_add, map_smul, (bars _ _).1, (bars _ _).2, rot_δ h g (cA g) rfl, lab_smul, lab_add, a, b, c, d,
    Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  congr 1
  · module
  · ring

theorem hook_left (h : Core T) (M : Model T) (g : SL2) (u : XuGap.WeylPair) (l) :
    act h g (M.F.leftHook.q u l) = M.F.leftHook.q (spinHom g u) (act h g l) := by
  revert l
  refine lab_ind fun V z => ?_
  change act h g (u 0 • M.F.Q 0 _ + u 1 • M.F.Q 1 _) = (spinHom g u) 0 • M.F.Q 0 _ + (spinHom g u) 1 • M.F.Q 1 _
  obtain ⟨a, b, c, d⟩ := inv_entries (cA g)
  simp only [act_lab, Q_lab M h, UQ, eps, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, map_sum, rot_δb h g (cA g) rfl,
    lab_smul, lab_add, a, b, c, d, Fin.sum_univ_two, spinHom_apply, Matrix.mulVec, dotProduct, cA_val, Matrix.map_apply, LinearMap.add_apply]
  congr 1
  · simp; module
  · ring

theorem axial_state (M : Model T) (u d : XuGap.WeylPair) : M.F.axialState (u, d) =
    u 0 • (d 0 • M.F.J 0 0 + d 1 • M.F.J 0 1) + u 1 • (d 0 • M.F.J 1 0 + d 1 • M.F.J 1 1) := rfl

theorem axial_law (h : Core T) (M : Model T) (g : SL2) (u d : XuGap.WeylPair) :
    act h g (M.F.axialState (u, d)) = M.F.axialState (spinHom g u, g.1 *ᵥ d) := by
  rw [axial_state, axial_state]
  obtain ⟨a, b, c, e⟩ := inv_entries (cA g)
  obtain ⟨a', b', c', e'⟩ := inv_entries g
  simp only [M.current, lab_smul, lab_add, act_lab, map_add, map_smul, map_sum, h.R_vector, a, b, c, e, a', b', c', e',
    Fin.sum_univ_two, spinHom_apply, Matrix.mulVec, dotProduct, cA_val, Matrix.map_apply, eps]
  congr 1
  · simp; module
  · simp

def lor (h : Core T) (M : Model T) : XuGap.PointLorentz M.C (kin M) where
  act := actHom h
  field g l a b := by
    revert l
    refine lab_ind fun V z => ?_
    rw [point_pf, point_pf, pf_lor h M g, map_zero]; rfl
  axial g u d := by rw [dotted_kin]; exact axial_law h M g u d
  left g u v := hook_left h M g u v
  right g u v := by rw [dotted_kin]; exact hook_right h M g u v
  charge g u x := charge_law h M g u x

theorem cA_neg : cA (-1) = -1 := Subtype.ext conj_neg_one.symm
theorem act_neg (h : Core T) (V z) : act h (-1) (lab T V z) = lab T (T.par V) z := by rw [act_lab, cA_neg]; rfl

def par (h : Core T) (M : Model T) : XuGap.PointParity (lor h M) where
  sign := act h (-1)
  test i p l := by
    revert l
    refine lab_ind fun V z => ?_
    rw [act_neg]
    have e : part T p (T.par V) = (if p then -1 else 1 : ℂ) • part T p V := by
      cases p <;> simp [part, par_par] <;> module
    refine LinearMap.ext fun v => Subtype.ext ?_
    have a := M.smear i p (T.par V) z v (low M v) rfl
    have b := M.smear i p V z v (low M v) rfl
    rw [a, e]
    cases p
    · simp only [Bool.false_eq_true, if_false, one_smul] at b ⊢; rw [b]
    · simp only [if_true] at b ⊢
      change _ = -(M.F.smear i true (lab T V z) v : T.H)
      rw [b]; simp [ext_apply]
  label p v := by rw [M.label, M.parity]
  rotate g v := by
    change (actHom h g * actHom h (-1)) v = (actHom h (-1) * actHom h g) v
    rw [← map_mul, ← map_mul]; congr 2; ext i j; simp

def frame (h : Core T) (M : Model T) : Frame M where
  B := kin M
  matrix _ _ := rfl
  R := lor h M
  act A A' V z e := by
    have : A' = cA A := Subtype.ext e
    rw [this]; rfl
  P := par h M
  sign V z := act_neg h V z

/-! ### Weights -/
open Sl2 in
theorem weights (h : Core T) (M : Model T) : (frame h M).R.Weights := by
  refine lab_ind fun V z => ?_
  let σ : SL2 →* Module.End ℂ T.L := T.rot.comp ((MonoidHom.id SL2).prod (MonoidHom.id SL2))
  have P : Poly σ := fun v ℓ => by
    obtain ⟨p, hp⟩ := h.rot_poly v ℓ
    refine ⟨MvPolynomial.rename Prod.snd p, fun A => ?_⟩
    change ℓ (T.rot (A, A) v) = _
    rw [hp, MvPolynomial.eval_rename]
    congr 2; funext i; simp
  obtain ⟨n, hn⟩ := h.dim_top V
  haveI := h.dim_finite n
  obtain ⟨s, X, -, hX⟩ := laurent P (W := T.dim n) (fun A v hv => h.rot_dim _ _ v hv) hn 1 1
  simp only [one_mul, mul_one] at hX
  have wt : ∀ y : ℂˣ, ∀ k ∈ s, σ (dg y) (X k) = ((y ^ k : ℂˣ) : ℂ) • X k := by
    intro y k hk
    rw [← sub_eq_zero]
    refine zpow_zero (s := s) (Y := fun k => σ (dg y) (X k) - ((y ^ k : ℂˣ) : ℂ) • X k) (fun x => ?_) k hk
    have e : σ (dg y) (σ (dg x) V) = σ (dg (y * x)) V := by rw [dg_mul, map_mul]; rfl
    rw [hX, hX, map_sum] at e
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    simp only [map_smul] at e
    rw [e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_zpow]; simp [mul_comm]
  have V1 : V = ∑ k ∈ s, X k := by simpa [dg_one] using hX 1
  let Y (k : ℤ) : Lab T := lab T (X k) 0 + if k = 0 then lab T 0 z else 0
  let e : ℤ ↪ ℝ := ⟨fun k => (k : ℝ) / 2, fun a b h => by
    have : (a : ℝ) = b := by
      have h : (a : ℝ) / 2 = b / 2 := h
      linarith
    exact_mod_cast this⟩
  classical
  let s' := insert 0 s
  let X' (k : ℤ) : T.L := if k ∈ s then X k else 0
  let Y (k : ℤ) : Lab T := lab T (X' k) 0 + if k = 0 then lab T 0 z else 0
  refine ⟨s'.map e, fun r => ∑ k ∈ s', if e k = r then Y k else 0, ?_, ?_⟩
  · rw [Finset.sum_map]
    have : ∀ j ∈ s', (∑ k ∈ s', if e k = e j then Y k else 0) = Y j := fun j hj => by
      simp [e.injective.eq_iff, hj]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    have a : ∑ k ∈ s', lab T (X' k) 0 = lab T V 0 := by
      have l : ∀ W : T.L, lab T W 0 = (Submodule.mkQ (LinearMap.ker (ext T)) ∘ₗ LinearMap.inl ℂ T.L ℂ) W := fun W => rfl
      simp only [l, ← map_sum]
      congr 1
      rw [V1]
      refine ((Finset.sum_subset (Finset.subset_insert 0 s) fun k _ hk => ?_).symm.trans
        (Finset.sum_congr rfl fun k hk => ?_)) <;> simp [X', hk]
    rw [a]
    simp [s', lab_add]
  · intro r hr t g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hr
    have sj : (∑ k ∈ s', if e k = e j then Y k else 0) = Y j := by simp [e.injective.eq_iff, hj]
    beta_reduce
    rw [sj]
    let y : ℂˣ := Units.mk0 (Real.exp (t / 2) : ℂ) (by exact_mod_cast (Real.exp_pos _).ne')
    have gi : (g⁻¹ : SL2) = dg y := by
      have k (i j) := congrFun (LinearMap.congr_fun hg (XuGap.spinUnit j)) i
      change ∀ i j, ((g.1.map conj) *ᵥ (XuGap.spinUnit j)) i = _ at k
      have k00 := k 0 0
      have k01 := k 0 1
      have k10 := k 1 0
      have k11 := k 1 1
      simp [XuGap.spinUnit, XuGap.longSpin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] at k00 k01 k10 k11
      have c {x : ℂ} {r : ℝ} (h : conj x = (r : ℂ)) : x = r := by rw [← conj_conj x, h, conj_ofReal]
      obtain ⟨a, b, c', d⟩ := inv_entries g
      have k00 : g.1 0 0 = ((Real.exp (t / 2))⁻¹ : ℝ) := c (by rw [k00]; push_cast; rfl)
      have k11 : g.1 1 1 = (Real.exp (t / 2) : ℝ) := c (by rw [k11]; push_cast; rfl)
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j
      · refine a.trans ?_; rw [k11]; simp [dg, y]
      · refine b.trans ?_; rw [k01]; simp [dg]
      · refine c'.trans ?_; rw [k10]; simp [dg]
      · refine d.trans ?_; rw [k00]; simp [dg, y]
    have ca : cA (dg y) = dg y := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [cA_val, dg, y, ← Complex.ofReal_exp]
    rw [gi]
    change act h (dg y) (Y j) = _
    have ev : ((y ^ j : ℂˣ) : ℂ) = (Real.exp (t * e j) : ℂ) := by
      change ((y ^ j : ℂˣ) : ℂ) = (Real.exp (t * ((j : ℝ) / 2)) : ℂ)
      rw [Units.val_zpow_eq_zpow_val]
      change ((Real.exp (t / 2) : ℝ) : ℂ) ^ j = _
      rw [← ofReal_zpow, ← Real.rpow_intCast, ← Real.exp_mul]; congr 2; ring
    have xj : T.rot (dg y, dg y) (X' j) = ((y ^ j : ℂˣ) : ℂ) • X' j := by
      by_cases k : j ∈ s
      · simp only [X', k, if_true]; exact wt y j k
      · simp [X', k]
    have h1 : act h (dg y) (lab T (X' j) 0) = ((y ^ j : ℂˣ) : ℂ) • lab T (X' j) 0 := by
      rw [act_lab, ca, xj, lab_smul, mul_zero]
    rw [← ev]
    simp only [Y, map_add, smul_add, h1]
    congr 1
    by_cases j0 : j = 0
    · subst j0; simp [act_lab]
    · simp [j0]

end FrameExists
open FrameExists in
/-- **T5.** -/
theorem FrameExists (_ : Stmt.RotationCovariance) (_ : Stmt.VacuumValue) : GoT.Ward.FrameExists :=
  fun _ h M => ⟨⟨frame h M, weights h M⟩, realTests M, pointLabels M⟩
end GoT.WardProof
