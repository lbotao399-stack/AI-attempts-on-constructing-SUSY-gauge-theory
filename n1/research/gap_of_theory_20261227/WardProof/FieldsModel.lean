import WardDag.FieldsModel
import WardLib.FieldsForm
import WardLib.ModelAlgebra
import WardLib.ModelLorentz
import GoT.Stmt.FieldTranslation
import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.VacuumValue
/-! T3c: the charges, the point fields and the smeared fields of `T` as upstream's `ContinuumFields`. -/
open GoT GoT.Ward Matrix Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GoT.WardProof.FieldsModel
open GoT.WardLib.ModelCharges GoT.WardLib.MultipletMaps GoT.WardLib.ModelPinned GoT.WardLib.FieldsForm
  GoT.WardLib.ModelAlgebra GoT.WardLib.ModelLorentz
variable {T : Theory}

/-! ## Charges and grading -/
def castAlg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D D' : Submodule ℂ H} (e : D' = D)
    (s : XuGap.Superalgebra D) : XuGap.Superalgebra D' := e ▸ s
theorem cast_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D D' : Submodule ℂ H} (e : D' = D)
    (s : XuGap.Superalgebra D) (v : D') (u : D) (h : (v : H) = u) :
    (∀ i, ((castAlg e s).Q i v : H) = s.Q i u) ∧ (∀ i, ((castAlg e s).bar i v : H) = s.bar i u) ∧
      ∀ i, ((castAlg e s).P i v : H) = s.P i u := by
  subst e
  obtain rfl := Subtype.ext h
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable (b : Base T)
include b in
theorem dense' : Dense (T.U.smooth : Set T.H) := by
  have := b.J.resolution.dense
  rwa [b.smooth] at this
def alg (h : Core T) : XuGap.Superalgebra b.J.resolution.smooth := castAlg b.smooth (algebra h (dense' b))
theorem alg_Q (h : Core T) (i) : (alg b h).Q i = tr b (chQ T i) := tr_eq b fun v u e => (cast_apply b.smooth (algebra h (dense' b)) v u e).1 i
theorem alg_bar (h : Core T) (i) : (alg b h).bar i = tr b (chB T i) := tr_eq b fun v u e => (cast_apply b.smooth (algebra h (dense' b)) v u e).2.1 i

def sg (T : Theory) : T.H →L[ℂ] T.H := (T.U.lor (-1)).toContinuousLinearEquiv.toContinuousLinearMap
theorem sg_apply (v : T.H) : sg T v = T.U.lor (-1) v := rfl
theorem sg_sg (v : T.H) : sg T (sg T v) = v := by
  have : T.U.lor ((-1) * (-1)) v = T.U.lor (-1) (T.U.lor (-1) v) := by rw [map_mul]; rfl
  rw [sg_apply, sg_apply, ← this, neg_mul_neg, one_mul, map_one]; rfl
def grd : XuGap.Grading b.J.resolution.smooth where
  sign := sg T
  involution := sg_sg
  hermitian := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
    conv_lhs => rw [← sg_sg y]
    exact (T.U.lor (-1)).inner_map_map _ _
  preserves v := by
    have k : (v : T.H) ∈ T.U.smooth := (up b v).2
    have := PoincareRep.lor_mem k (-1)
    rw [← b.smooth] at this; exact this
theorem core_eq : (grd b).core = tr b (lo T (-1)) := tr_eq b fun v u e => congrArg (sg T) e

theorem odd_ch (h : Core T) (α) :
    T.Q α * lo T (-1) = -(lo T (-1) * T.Q α) ∧ T.Qb α * lo T (-1) = -(lo T (-1) * T.Qb α) := by
  have a := lo_Q h (-1) α
  have c := lo_Qb h (-1) α
  rw [inv_neg_one] at a c
  constructor
  · rw [a]; fin_cases α <;> simp [Fin.sum_univ_two] <;> (ext v; simp)
  · rw [c]; fin_cases α <;> simp [Fin.sum_univ_two] <;> (ext v; simp)
theorem odd_sum (X : Fin 2 → Module.End ℂ T.U.smooth) (hX : ∀ α, X α * lo T (-1) = -(lo T (-1) * X α))
    (c : ℂ) (i : Fin 2) :
    tr b (c • ∑ j, eps i j • X j) * (grd b).core = -((grd b).core * tr b (c • ∑ j, eps i j • X j)) := by
  rw [core_eq, ← tr_mul, ← tr_mul]
  refine Eq.trans ?_ ((tr b).toLinearMap.map_neg _)
  refine congrArg (tr b) ?_
  refine LinearMap.ext fun v => ?_
  have k (α) : X α (lo T (-1) v) = -lo T (-1) (X α v) := congrArg (fun Y : Module.End ℂ T.U.smooth => Y v) (hX α)
  simp only [Fin.sum_univ_two, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, k,
    map_add, map_smul]
  module

/-! ## The adjoint on names -/
def st0 (T : Theory) : (T.L × ℂ) →ₛₗ[starRingEnd ℂ] (T.L × ℂ) where
  toFun p := (T.star p.1, conj p.2)
  map_add' p q := by simp
  map_smul' c p := by simp

theorem cj_int (f : Test) : ∫ x, cj f x = conj (∫ x, f x) := integral_conj (f := fun x => f x)

theorem adj_ext (h : Core T) (V z) (f : Test) : IsAdj (ext T (V, z) f) (ext T (T.star V, conj z) (cj f)) := by
  intro v w
  rw [ext_apply, ext_apply, Submodule.coe_add, Submodule.coe_add, inner_add_right, inner_add_left,
    adj_field h V f v w, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, cj_int, map_mul,
    conj_conj, conj_conj]

theorem st_ker (h : Core T) : LinearMap.ker (ext T) ≤ (LinearMap.ker (ext T)).comap (st0 T) := by
  rintro ⟨V, z⟩ e
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  refine LinearMap.ext fun f => ?_
  have a := adj_ext h V z (cj f)
  rw [cj_cj, LinearMap.mem_ker.mp e] at a
  refine a.unique fun v w => ?_
  simp

def st (h : Core T) : Lab T →ₛₗ[starRingEnd ℂ] Lab T := Submodule.mapQ _ _ (st0 T) (st_ker h)
theorem st_lab (h : Core T) (V z) : st h (lab T V z) = lab T (T.star V) (conj z) := rfl

theorem star_part (AA : Stmt.AdjointAlgebra) (h : Core T) (p V) : part T p (T.star V) = T.star (part T p V) := by
  have e : T.star (T.par V) = T.par (T.star V) :=
    (AA T h).2.2.2.2 (-1) (-1) (-1) (-1) V conj_neg_one conj_neg_one
  have t : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  simp only [part, LinearMap.map_smulₛₗ, map_add, e]
  cases p <;> simp [t]

theorem sm_adj (AA : Stmt.AdjointAlgebra) (h : Core T) (f : Test) (p l) (x y : b.J.resolution.smooth) :
    ⟪(sm b h f p l x : T.H), (y : T.H)⟫_ℂ = ⟪(x : T.H), (sm b h (cj f) p (st h l) y : T.H)⟫_ℂ := by
  revert l
  refine lab_ind fun V z => ?_
  rw [st_lab, sm_lab, sm_lab, star_part AA h]
  have a := adj_ext h (part T p V) (if p then 0 else z) f
  have e : (if p then 0 else conj z) = conj (if p then 0 else z) := by cases p <;> simp
  rw [e]
  exact tr_adj b a.symm x y

/-! ## Forms -/
/-- A representative of a name. -/
def rep (l : Lab T) : T.L × ℂ := (Submodule.Quotient.mk_surjective _ l).choose
theorem rep_lab (l : Lab T) : lab T (rep l).1 (rep l).2 = l := (Submodule.Quotient.mk_surjective _ l).choose_spec

def frm (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (h : Core T) (i : Bool × Lab T) :
    XuGap.PointForm b.J.resolution.pieces :=
  form b (pt_exists PF h (part T i.1 (rep i.2).1)).some (if i.1 then 0 else (rep i.2).2) PB h

theorem frm_sample (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (h : Core T) (i : Bool × Lab T) (f : Test)
    (hf : HasCompactSupport ⇑f) (u v : b.J.resolution.smooth) :
    ⟪(u : T.H), (sm b h f i.1 i.2 v : T.H)⟫_ℂ = ∫ x, f x * (frm b PF PB h i).read x u v := by
  refine Eq.trans ?_ (rd_sample b _ _ f hf u v).symm
  conv_lhs => rw [← rep_lab i.2, sm_lab]
  rw [tr_apply b _ v (up b v) (up_val b v).symm]

theorem frm_adj (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (AA : Stmt.AdjointAlgebra) (h : Core T)
    (i : Bool × Lab T) (x : E4) (u v : b.J.resolution.smooth) :
    (frm b PF PB h (i.1, st h i.2)).read x u v = star ((frm b PF PB h i).read x v u) := by
  refine congrFun (read_unique ((frm b PF PB h _).continuous u v)
    (continuous_star.comp ((frm b PF PB h i).continuous v u)) fun f hf => ?_) x
  have hc : HasCompactSupport ⇑(cj f) := hf.comp_left (g := conj) (map_zero _)
  have a := frm_sample b PF PB h (i.1, st h i.2) f hf u v
  have c := frm_sample b PF PB h i (cj f) hc v u
  have d := sm_adj b AA h (cj f) i.1 i.2 u v
  rw [cj_cj] at d
  rw [← a, ← d, ← inner_conj_symm, c, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [cj_apply]

/-! ## Parity and locality of smears -/
theorem sm_grade (h : Core T) (f : Test) (p l) (v : b.J.resolution.smooth) :
    (sm b h f p l ((grd b).core v) : T.H) = (grd b).output p (sm b h f p l v) := by
  revert l
  refine lab_ind fun V z => ?_
  have k : ext T (part T p V, if p then 0 else z) f * lo T (-1) =
      (if p then -1 else 1 : ℂ) • (lo T (-1) * ext T (part T p V, if p then 0 else z) f) := by
    have a := par_field h (part T p V) f
    rw [part_par h] at a
    refine LinearMap.ext fun u => ?_
    have a' := congrArg (fun X : Module.End ℂ T.U.smooth => X u) a
    simp only [Module.End.mul_apply, map_smul, LinearMap.smul_apply] at a'
    simp only [Module.End.mul_apply, LinearMap.smul_apply, ext_apply, map_add, map_smul, a']
    cases p <;> simp
  rw [sm_lab, core_eq, ← Module.End.mul_apply, ← tr_mul, k, map_smul, tr_mul, ← core_eq]
  cases p
  · simp [XuGap.Grading.output]; rfl
  · simp [XuGap.Grading.output]; rfl

theorem spacelike {f g : Test} (a : XuGap.apart (tsupport f) (tsupport g)) : Spacelike f g := by
  intro x hx y hy
  have := a x hx y hy
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_succ] at this
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
  simp only [spaceSq, PiLp.sub_apply]
  linarith
theorem spacelike_symm {f g : Test} (a : Spacelike f g) : Spacelike g f := by
  intro x hx y hy
  have := a y hy x hx
  have e : spaceSq (y - x) = spaceSq (x - y) := by
    simp only [spaceSq, PiLp.sub_apply]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at this; linarith [sq_nonneg (x 0 - y 0), sub_sq_comm (x 0) (y 0)]

theorem ext_eq (V z) (f : Test) : ext T (V, z) f = T.field V f + (z * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) :=
  LinearMap.ext fun u => by rw [ext_apply]; rfl

theorem sm_local (h : Core T) (f g : Test) (p q l m) (a : Spacelike f g) :
    sm b h f p l * sm b h g q m =
      if p && q then -(sm b h g q m * sm b h f p l) else sm b h g q m * sm b h f p l := by
  revert m; refine lab_ind fun W w => ?_
  revert l; refine lab_ind fun V z => ?_
  rw [sm_lab, sm_lab, ← tr_mul, ← tr_mul, ext_eq, ext_eq]
  have pV := part_par h p V
  have pW := part_par h q W
  have comm (A B : Module.End ℂ T.U.smooth) (s t : ℂ) (e : A * B = B * A) :
      (A + s • 1) * (B + t • 1) = (B + t • 1) * (A + s • 1) := by
    simp only [add_mul, mul_add, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, mul_comm s t]
    abel
  cases p
  · exact congrArg (tr b) (comm _ _ _ _ (h.local_even _ _ (by simpa using pV) f g a))
  cases q
  · exact congrArg (tr b) (comm _ _ _ _ (h.local_even _ _ (by simpa using pW) g f (spacelike_symm a)).symm)
  · have e := h.local_odd _ _ (by simpa using pV) (by simpa using pW) f g a
    simp only [if_true, zero_mul, zero_smul, add_zero, Bool.and_self]
    rw [e]; exact (tr b).toLinearMap.map_neg _

/-! ## Assembly -/
def fields (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (AA : Stmt.AdjointAlgebra) (h : Core T) :
    XuGap.ContinuumFields b.J.resolution (Bool × Lab T) where
  susy := alg b h
  grade := grd b
  vacuum := ⟨T.Ω, b.smooth.symm ▸ T.Ω.2⟩
  normalized := h.vacuum_norm
  evenVacuum := h.vacuum_lor (-1)
  oddQ i := by rw [alg_Q]; exact odd_sum b T.Qb (fun α => (odd_ch h α).2) _ i
  oddBar i := by rw [alg_bar]; exact odd_sum b T.Q (fun α => (odd_ch h α).1) _ i
  parity i := i.1
  conjugate i := (i.1, st h i.2)
  involutive := by
    rintro ⟨p, l⟩
    refine Prod.ext rfl ?_
    revert l
    refine lab_ind fun V z => ?_
    change st h (st h (lab T V z)) = _
    rw [st_lab, st_lab, (AA T h).1, conj_conj]
  same _ := rfl
  form := frm b PF PB h
  adjoint := frm_adj b PF PB AA h
  smear i f := ⟨sm b h f i.1 i.2, sm b h (cj f) i.1 (st h i.2), sm_adj b AA h f i.1 i.2⟩
  sample i f hf := frm_sample b PF PB h i f hf
  odd_even i f := sm_grade b h f i.1 i.2
  localPair i j f g _ _ a := sm_local b h f g i.1 j.1 i.2 j.2 (spacelike a)

theorem translate (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (h : Core T) (i) (x y : E4)
    (u v : b.J.resolution.smooth) :
    (frm b PF PB h i).read (x + y) (b.J.translate y u) (b.J.translate y v) = (frm b PF PB h i).read x u v := by
  have k (w : b.J.resolution.smooth) : mv (-(x + y)) (up b (b.J.translate y w)) = mv (-x) (up b w) := by
    refine Subtype.ext ?_
    change T.U.trans (-(x + y)) (b.J.U (XuGap.splitPosition y) w) = T.U.trans (-x) w
    rw [b.trans, ← T.U.trans_add]
    congr 2; abel
  have n : ⟪(b.J.translate y u : T.H), (b.J.translate y v : T.H)⟫_ℂ = ⟪(u : T.H), (v : T.H)⟫_ℂ := by
    change ⟪b.J.U (XuGap.splitPosition y) u, b.J.U (XuGap.splitPosition y) v⟫_ℂ = _
    rw [b.trans, b.trans]; exact (T.U.trans y).inner_map_map _ _
  change rd b _ _ _ _ _ = rd b _ _ _ _ _
  rw [rd_apply, rd_apply, k, k, n]

theorem pins (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (AA : Stmt.AdjointAlgebra) (h : Core T) :
    FieldPins b (fields b PF PB AA h) where
  vacuum := rfl
  grade _ := rfl
  parity _ := rfl
  Q i v u e := by
    refine ((cast_apply b.smooth (algebra h (dense' b)) v u e).1 i).trans ?_
    change ((chQ T i u : T.U.smooth) : T.H) = _
    simp [chQ, nrm]
  bar i v u e := by
    refine ((cast_apply b.smooth (algebra h (dense' b)) v u e).2.1 i).trans ?_
    change ((chB T i u : T.U.smooth) : T.H) = _
    simp [chB, nrm]
  P j v u e := by
    refine ((cast_apply b.smooth (algebra h (dense' b)) v u e).2.2 j).trans ?_
    change ((low T j u : T.U.smooth) : T.H) = _
    by_cases hj : j = 0 <;> simp [GoT.WardLib.ModelAlgebra.low, hj]
  smear f _ p V z v u e := by
    change (sm b h f p (lab T V z) v : T.H) = _
    rw [sm_lab, tr_apply b _ v u e]
  continuous i := (frm b PF PB h i).continuous
  translate := translate b PF PB h
end GoT.WardProof.FieldsModel

theorem GoT.WardProof.FieldsModel : GoT.Stmt.PointField → GoT.Stmt.PointBlocks → GoT.Stmt.FieldTranslation →
    GoT.Stmt.AdjointAlgebra → GoT.Stmt.VacuumValue → GoT.Ward.FieldsModel :=
  fun PF PB _ AA _ _ h b => ⟨FieldsModel.fields b PF PB AA h, FieldsModel.pins b PF PB AA h⟩
