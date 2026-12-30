import WardLib.ModelCharges
import WardDag.Pins
/-! The maps of the current multiplet on `Lab T`, built from `T` alone (no `Model` is given). For `MultipletModel`. -/
open GoT GoT.Ward Matrix Complex MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GoT.WardLib.MultipletMaps
open GoT.WardLib.ModelLabels GoT.WardLib.ModelCharges
variable {T : Theory}
set_option maxHeartbeats 1000000

/-- `part` as a linear map. -/
def pt (T : Theory) (p : Bool) : Module.End ℂ T.L := (1 / 2 : ℂ) • (1 + (if p then -1 else 1 : ℂ) • T.par)
theorem pt_apply (p V) : pt T p V = part T p V := rfl

/-- `ker (ext T)` contains even labels only, and both charges vanish on it. -/
theorem ker_field {V : T.L} {z : ℂ} (e : (V, z) ∈ LinearMap.ker (ext T)) (f : Test) :
    T.field V f = (-(z * ∫ x, f x)) • (1 : Module.End ℂ T.U.smooth) := by
  ext u
  have k := congrArg (fun g : Test →ₗ[ℂ] Module.End ℂ T.U.smooth => g f u) (LinearMap.mem_ker.mp e)
  simp only [ext_apply, LinearMap.zero_apply] at k
  rw [eq_neg_of_add_eq_zero_left k]; simp

theorem ker_par (h : Core T) {V : T.L} {z : ℂ} (e : (V, z) ∈ LinearMap.ker (ext T)) : T.par V = V := by
  refine (eq_of_field h fun f => ?_)
  have a := par_field h V f
  rw [ker_field e, mul_smul_comm, mul_one] at a
  rw [ker_field e]
  have m : lo T (-1) * lo T (-1) = 1 := by rw [← lo_mul]; simp [lo_one]
  have b := congrArg (· * lo T (-1)) a
  simp only [smul_mul_assoc, mul_assoc, m, mul_one] at b
  exact b.symm

theorem ker_δ (h : Core T) {V : T.L} {z : ℂ} (e : (V, z) ∈ LinearMap.ker (ext T)) (α) :
    T.δ α V = 0 ∧ T.δb α V = 0 := by
  constructor <;> refine eq_of_field h fun f => ?_
  · rw [← (h.variation α V f).1, ker_par h e, ker_field e]; simp
  · rw [← (h.variation α V f).2, ker_par h e, ker_field e]; simp

/-- An operator on labels that kills `ker (ext T)`, on `Lab T`; the constant goes to zero. -/
def desc (D : Module.End ℂ T.L) (hD : ∀ V z, (V, z) ∈ LinearMap.ker (ext T) → D V = 0) : Module.End ℂ (Lab T) :=
  Submodule.liftQ _ ((LinearMap.ker (ext T)).mkQ ∘ₗ LinearMap.inl ℂ T.L ℂ ∘ₗ D ∘ₗ LinearMap.fst ℂ T.L ℂ) (by
    rintro ⟨V, z⟩ e
    rw [LinearMap.mem_ker]
    simp [hD V z e])
theorem desc_lab (D : Module.End ℂ T.L) (hD) (V z) : desc D hD (lab T V z) = lab T (D V) 0 := rfl

variable (b : Base T)
/-- Transport of operators along `b.smooth`. -/
def tr : Module.End ℂ T.U.smooth ≃ₗ[ℂ] Module.End ℂ b.J.resolution.smooth := (LinearEquiv.ofEq _ _ b.smooth).symm.conj
theorem tr_apply (A : Module.End ℂ T.U.smooth) (v : b.J.resolution.smooth) (u : T.U.smooth) (e : (v : T.H) = u) :
    (tr b A v : T.H) = A u := by
  obtain rfl : (LinearEquiv.ofEq _ _ b.smooth) v = u := Subtype.ext e
  rfl
theorem tr_mul (A B : Module.End ℂ T.U.smooth) : tr b (A * B) = tr b A * tr b B := by
  exact LinearEquiv.conj_comp _ _ _
theorem tr_eq {A : Module.End ℂ T.U.smooth} {X : Module.End ℂ b.J.resolution.smooth}
    (e : ∀ (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u → (X v : T.H) = A u) : X = tr b A := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  have k : (v : T.H) = ((⟨v, b.smooth ▸ v.2⟩ : T.U.smooth) : T.H) := rfl
  rw [e v _ k, tr_apply b A v _ k]
theorem tr_graded (A X : Module.End ℂ T.U.smooth) (p : Bool) :
    XuGap.gradedAction (tr b A) p (tr b X) = tr b (XuGap.gradedAction A p X) := by
  cases p
  · change tr b A * tr b X - tr b X * tr b A = tr b (A * X - X * A)
    rw [← tr_mul, ← tr_mul]; exact ((tr b).toLinearMap.map_sub _ _).symm
  · change tr b A * tr b X + tr b X * tr b A = tr b (A * X + X * A)
    rw [← tr_mul, ← tr_mul]; exact ((tr b).toLinearMap.map_add _ _).symm
theorem tr_adj {X Y : Module.End ℂ T.U.smooth} (e : IsAdj Y X) : XuGap.CoreAdjoint (tr b X) (tr b Y) := by
  intro x y
  have kx : (x : T.H) = ((⟨x, b.smooth ▸ x.2⟩ : T.U.smooth) : T.H) := rfl
  have ky : (y : T.H) = ((⟨y, b.smooth ▸ y.2⟩ : T.U.smooth) : T.H) := rfl
  change ⟪(tr b X x : T.H), (y : T.H)⟫_ℂ = ⟪(x : T.H), (tr b Y y : T.H)⟫_ℂ
  rw [tr_apply b X x _ kx, tr_apply b Y y _ ky]
  exact (e (⟨y, b.smooth ▸ y.2⟩ : T.U.smooth) (⟨x, b.smooth ▸ x.2⟩ : T.U.smooth)).symm

/-- The smears of `Lab T`. -/
def pre (f : Test) (p : Bool) : (T.L × ℂ) →ₗ[ℂ] Module.End ℂ T.U.smooth :=
  (LinearMap.applyₗ f) ∘ₗ (ext T) ∘ₗ (LinearMap.prodMap (pt T p) (if p then 0 else 1))
theorem pre_apply (f : Test) (p V z) : pre f p (V, z) = ext T (part T p V, if p then 0 else z) f := by
  cases p <;> rfl
theorem pre_ker (h : Core T) (f : Test) (p) : LinearMap.ker (ext T) ≤ LinearMap.ker (pre (T := T) f p) := by
  rintro ⟨V, z⟩ e
  rw [LinearMap.mem_ker, pre_apply]
  have a := ker_par h e
  cases p
  · have : part T false V = V := by simp only [part, a]; simp; module
    rw [this]; simp [LinearMap.mem_ker.mp e]
  · have : part T true V = 0 := by simp [part, a]
    rw [this]; simp
def sm (h : Core T) (f : Test) (p : Bool) : Lab T →ₗ[ℂ] Module.End ℂ b.J.resolution.smooth :=
  (tr b).toLinearMap ∘ₗ Submodule.liftQ _ (pre f p) (pre_ker h f p)
theorem sm_lab (h : Core T) (f : Test) (p V z) :
    sm b h f p (lab T V z) = tr b (ext T (part T p V, if p then 0 else z) f) := by
  change tr b (pre f p (V, z)) = _
  rw [pre_apply]

def re (f : Test) : RealTest := ⟨(1 / 2 : ℂ) • (f + cj f), fun x => by simp [cj_apply, add_comm, Complex.conj_ofNat]⟩
def im (f : Test) : RealTest := ⟨(-I / 2 : ℂ) • (f - cj f), fun x => by simp [cj_apply, Complex.conj_ofNat]; ring⟩
theorem reim (f : Test) : f = (re f).1 + I • (im f).1 := by
  ext x
  simp only [re, im, SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.sub_apply, smul_eq_mul]
  linear_combination ((f x) / 2 - (cj f x) / 2) * I_sq
theorem real_cj (f : RealTest) : cj f.1 = f.1 := by ext x; exact f.2 x

theorem detects (h : Core T) {u v : Lab T} (e : ∀ (f : RealTest) t, sm b h f.1 t u = sm b h f.1 t v) : u = v := by
  rw [← sub_eq_zero]
  have e' : ∀ (f : RealTest) t, sm b h f.1 t (u - v) = 0 := fun f t => by rw [map_sub, e, sub_self]
  generalize u - v = w at e'
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  refine (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr ?_)
  have k (f : RealTest) : ext T (V, z) f.1 = 0 := by
    have p (t) : ext T (part T t V, if t then 0 else z) f.1 = 0 := by
      have := e' f t
      change sm b h f.1 t (lab T V z) = 0 at this
      rw [sm_lab] at this
      exact (tr b).map_eq_zero_iff.mp this
    have s : ((V, z) : T.L × ℂ) = (part T false V, if false then 0 else z) + (part T true V, if true then 0 else z) := by
      refine Prod.ext ?_ (by simp)
      simp only [part, Prod.mk_add_mk]; simp; module
    rw [s, map_add, LinearMap.add_apply, p false, p true, add_zero]
  refine LinearMap.ext fun f => ?_
  rw [reim f, map_add, map_smul, k, k]; simp

/-- One charge on the smears. -/
theorem charge (h : Core T) (n : ℂ) (c : Fin 2 → ℂ) (t : Bool) (V : T.L) (z : ℂ) (f : Test)
    (A : Fin 2 → Module.End ℂ T.U.smooth) (D : Fin 2 → Module.End ℂ T.L)
    (hA : ∀ α W, A α * T.field W f - T.field (T.par W) f * A α = T.field (D α W) f)
    (hD : ∀ α, D α (part T (!t) V) = part T t (D α V)) :
    XuGap.gradedAction (n • ∑ j, c j • A j) (!t) (ext T (part T (!t) V, if !t then 0 else z) f) =
      ext T (part T t ((n • ∑ j, c j • D j) V), 0) f := by
  have w := var_sum h n c t V f A D hA hD
  rw [part_par h] at w
  generalize (n • ∑ j, c j • A j) = B at w ⊢
  have x (W : T.L) (y : ℂ) : ext T (W, y) f = T.field W f + (y * ∫ x, f x) • 1 := by
    ext u; rw [ext_apply]; rfl
  rw [x, x, zero_mul, zero_smul, add_zero, ← w]
  cases t
  · change B * _ + _ * B = _
    simp only [Bool.not_false, if_true, zero_mul, zero_smul, add_zero, neg_smul, one_smul, map_neg, LinearMap.neg_apply]
    ext u
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, sub_neg_eq_add]
  · change B * _ - _ * B = _
    simp [mul_add, add_mul]
end GoT.WardLib.MultipletMaps
