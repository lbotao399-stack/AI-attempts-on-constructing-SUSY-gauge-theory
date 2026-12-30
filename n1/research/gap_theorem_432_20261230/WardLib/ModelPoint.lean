import WardLib.ModelLorentz
import WardLib.ModelPinned

/-! # Point forms of upstream's labels in a model, and the scalar source -/

open GoT GoT.Ward Matrix Complex MeasureTheory

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GoT.WardLib.ModelPoint

open GoT.WardLib.ModelLorentz GoT.WardLib.ModelCharges GoT.WardLib.ModelPinned

variable {T : Theory}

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

/-- A label whose smeared matrix element is a number has this number as point value. -/
theorem point_const (M : Model T) (V : T.L) (z q : ℂ) (a b : M.J.resolution.smooth)
    (e : ∀ k : Test, ⟪(a : T.H), (ext T (V, z) k (low M b) : T.H)⟫_ℂ = q * ∫ x, k x) :
    M.C.point (lab T V z) a b = q := by
  rw [point_pf]
  refine congrFun (read_unique (g := fun _ => q) (pf_cont M _ a b) continuous_const fun k hk => ?_) 0
  rw [pf_int M _ _ k hk, e, integral_mul_const, mul_comm]

theorem mean_s (M : Model T) {v : ℂ} (cv : T.Condensate v) : M.C.mean M.s = v := by
  refine point_const M _ _ _ _ _ fun k => ?_
  have e : low M M.Z.fields.vacuum = T.Ω := Subtype.ext M.vacuum
  rw [M.vacuum, e, ext_apply, ← cv k]; simp

theorem unit_point (M : Model T) (a b) : M.C.point M.one a b = ⟪(a : T.H), (b : T.H)⟫_ℂ := by
  refine point_const M _ _ _ _ _ fun k => ?_
  rw [ext_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, one_mul, Submodule.coe_smul,
    inner_smul_right, mul_comm]; rfl

theorem source (h : Core T) {M : Model T} (Fr : Frame M) : XuGap.ScalarSource M.C M.s M.one := by
  have pe : T.par T.φb = T.φb := (h.φ_scalar _).2
  have rs (g) : Fr.R.act g M.s = M.s := by
    rw [Model.s, Fr.act g (cA g) _ _ rfl, (h.φ_scalar _).2]
  refine ⟨Fr.P.even ?_, Fr.P.even ?_, fun f => ?_, fun f => ⟨∫ x, f.1 x, ?_⟩, unit_point M, fun g => ?_⟩
  · rw [Model.s, Fr.sign, pe]
  · rw [Model.one, Fr.sign, map_zero]
  · refine LinearMap.ext fun v => Subtype.ext ?_
    rw [Model.s, M.smear f false _ 0 v (low M v) rfl, M.scalar f v (low M v) rfl, ite_self, ext_apply]
    have : part T false T.φb = T.φb := by simp [part, pe]; module
    rw [this]; simp
  · refine LinearMap.ext fun v => Subtype.ext ?_
    rw [Model.one, M.smear f false _ 1 v (low M v) rfl, ext_apply]
    simp [part]; rfl
  · have := Fr.R.field g M.s
    rwa [rs] at this

end GoT.WardLib.ModelPoint
