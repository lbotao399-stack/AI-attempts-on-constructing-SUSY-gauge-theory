import GoT.Lib.Shrink
import GoT.Stmt.VacuumValue
import WardDag.Model
import WardLib.Reducible
import WardLib.Spread

/-! # The rotations on upstream's label space `Lab T` -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix MeasureTheory

namespace GoT.WardLib.LabRot

open Ward UnitaryMean Reducible GoT.WardProof.Spread

variable {T : Theory}

theorem ext_apply (V : T.L) (z : ℂ) (f : Test) : ext T (V, z) f = T.field V f + (z * ∫ x, f x) • 1 := by
  ext u; simp [Ward.ext, SchwartzMap.integralCLM_apply, smul_smul, mul_comm]

theorem lab_eq_zero {V : T.L} {z : ℂ} : lab T V z = 0 ↔ ∀ f, T.field V f = (-z * ∫ x, f x) • 1 := by
  rw [lab, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, LinearMap.ext_iff]
  refine forall_congr' fun f => ?_
  have k : (-z * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) = -((z * ∫ x, f x) • 1) := by module
  rw [ext_apply, LinearMap.zero_apply, add_eq_zero_iff_eq_neg, k]

theorem lab_add (V W : T.L) (z w : ℂ) : lab T V z + lab T W w = lab T (V + W) (z + w) := rfl

theorem lab_smul (c : ℂ) (V : T.L) (z : ℂ) : c • lab T V z = lab T (c • V) (c * z) := rfl

theorem lab_sub (V W : T.L) (z w : ℂ) : lab T V z - lab T W w = lab T (V - W) (z - w) := rfl

theorem lab_ind {p : Lab T → Prop} (h : ∀ V z, p (lab T V z)) (v) : p v := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact h V z

/-- A combination that acts as zero has a static label. -/
theorem static_of (h : Core T) {V : T.L} {z : ℂ} (e : lab T V z = 0) : T.Static V := by
  intro μ
  refine h.field_injective _ fun f _ => ?_
  let f' : Test := LineDeriv.lineDerivOpCLM ℂ _ (EuclideanSpace.single μ (1 : ℝ)) f
  have q : ∀ x, f' x = fderiv ℝ f x (EuclideanSpace.single μ 1) := fun x => rfl
  rw [h.field_der V μ f f' q, lab_eq_zero.mp e, integral_der f f' _ q]; simp

/-- For a static label the class is a multiple of the identity. -/
theorem static_lab (h : Core T) (SF : Stmt.StaticField) {vev : T.L →ₗ[ℂ] ℂ}
    (e : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) {V} (s : T.Static V) (f : Test) :
    T.field V f = (vev V * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) := by
  obtain ⟨c, hc⟩ := SF T h V s
  rw [← e, hc]
  congr 1
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm]

theorem ker_rot (h : Core T) (RC : Stmt.RotationCovariance) (SF : Stmt.StaticField) (VV : Stmt.VacuumValue)
    (g : SL2 × SL2) {V : T.L} {z : ℂ} (e : lab T V z = 0) : lab T (T.rot g V) z = 0 := by
  obtain ⟨vev, ve, -, -, vr, -⟩ := VV T h
  have s := static_of h e
  rw [lab_eq_zero] at e ⊢
  intro f
  rw [static_lab h SF ve (static_rot RC h g s), vr, ← static_lab h SF ve s, e]

/-- Rotations of `Lab T`. -/
def rl (h : Core T) (RC : Stmt.RotationCovariance) (SF : Stmt.StaticField) (VV : Stmt.VacuumValue) :
    SL2 × SL2 →* Module.End ℂ (Lab T) where
  toFun g := Submodule.mapQ _ _ ((T.rot g).prodMap LinearMap.id) fun x hx => by
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
    rw [← Submodule.Quotient.mk_eq_zero] at hx
    exact ker_rot h RC SF VV g hx
  map_one' := LinearMap.ext <| lab_ind fun V z => by
    change lab T (T.rot 1 V) z = _; rw [map_one]; rfl
  map_mul' g g' := LinearMap.ext <| lab_ind fun V z => by
    change lab T (T.rot (g * g') V) z = lab T (T.rot g (T.rot g' V)) z; rw [map_mul]; rfl

variable (h : Core T) (RC : Stmt.RotationCovariance) (SF : Stmt.StaticField) (VV : Stmt.VacuumValue)

theorem rl_lab (g V z) : rl h RC SF VV g (lab T V z) = lab T (T.rot g V) z := rfl

/-- `V ↦ lab T V 0`, linear. -/
def inl (T : Theory) : T.L →ₗ[ℂ] Lab T := (Submodule.mkQ _).comp (LinearMap.inl ℂ T.L ℂ)

theorem inl_apply (V : T.L) : inl T V = lab T V 0 := rfl

theorem lab_split (V : T.L) (z : ℂ) : lab T V z = inl T V + z • lab T 0 1 := by
  rw [inl_apply, lab_smul, lab_add]; simp

theorem rl_pol : PolRep (rl h RC SF VV) := lab_ind fun V z ℓ => by
  have a := (rot_pol h V (ℓ ∘ₗ inl T)).add (Pol.const (ℓ (z • lab T 0 1)))
  convert a using 2 with g
  rw [rl_lab, lab_split, map_add]; rfl

theorem rl_loc : Loc (rl h RC SF VV) := lab_ind fun V z => by
  obtain ⟨n, hn⟩ := h.dim_top V
  haveI := h.dim_finite n
  refine ⟨(T.dim n).map (inl T) ⊔ Submodule.span ℂ {lab T 0 1}, inferInstance, fun g w hw => ?_, ?_⟩
  · have : (T.dim n).map (inl T) ⊔ Submodule.span ℂ {lab T 0 1} ≤
        ((T.dim n).map (inl T) ⊔ Submodule.span ℂ {lab T 0 1}).comap (rl h RC SF VV g) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨W, hW, rfl⟩
        exact Submodule.mem_sup_left ⟨T.rot g W, h.rot_dim _ _ _ hW, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, rl_lab, map_zero]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact this hw
  · rw [lab_split V z]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := inl T) hn) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end GoT.WardLib.LabRot
