import Recon.Stmt.Fixed
import Recon.Proof.Rotations
import Recon.Proof.TubeLorentz
import GoT.Lib.Lorentz

/-! # `LorentzFixed` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.Fixed

/-! ## Points: the boost by `iπ` is a reflection -/

/-- `(x⁰, x¹, x², x³) ↦ (-x⁰, x¹, x², -x³)`. -/
def refl : E4 →ₗ[ℝ] E4 where
  toFun x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 0 ∨ μ = 3 then -x μ else x μ
  map_add' x y := by ext μ; fin_cases μ <;> simp [add_comm]
  map_smul' c x := by ext μ; fin_cases μ <;> simp

theorem refl_apply (x : E4) (μ) : refl x μ = if μ = 0 ∨ μ = 3 then -x μ else x μ := rfl
theorem refl_refl (x : E4) : refl (refl x) = x := by ext μ; fin_cases μ <;> simp [refl_apply]

theorem supp_comp (h : Test) (e : E4 ≃L[ℝ] E4) {x : E4} (hx : x ∈ tsupport fun y => h (e y)) : e x ∈ tsupport h := by
  have : (fun y => h (e y)).support = e ⁻¹' h.toFun.support := rfl
  rw [tsupport, this, show (⇑e ⁻¹' h.toFun.support) = e.toHomeomorph ⁻¹' h.toFun.support from rfl, ← e.toHomeomorph.preimage_closure] at hx
  exact hx
theorem pb_apply (A : SL2) (h : Test) (x : E4) : GoT.pb A h (lorentz A x) = h x := congrArg h (lorentz_inv A x)

def reflE : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.ofLinear refl refl (by ext1 x; exact refl_refl x) (by ext1 x; exact refl_refl x)).toContinuousLinearEquiv

/-- The reflected test function. -/
def rf (h : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflE h
theorem rf_apply (h : Test) (x : E4) : rf h x = h (refl x) := rfl

theorem rf_supp {h : Test} {x : E4} (hx : x ∈ tsupport (rf h)) : refl x ∈ tsupport h :=
  supp_comp h reflE hx
theorem rf_compact {h : Test} (hh : HasCompactSupport h) : HasCompactSupport (rf h) := hh.comp_homeomorph reflE.toHomeomorph
theorem pb_supp {A : SL2} {h : Test} {x : E4} (hx : x ∈ tsupport (GoT.pb A h)) : lorentz A⁻¹ x ∈ tsupport h :=
  supp_comp h (GoT.Lorentz.lorE A⁻¹) hx

theorem bz_add (s t : ℂ) : bz (s + t) = bz s * bz t := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [bz, Matrix.mul_fin_two, ← Complex.exp_add] <;> ring_nf
theorem bz_zero : bz 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [bz]
theorem bz_boost (t : ℂ) : (bz t).1 = boost 2 t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bz, boost, pauli, Complex.exp_neg, ← Complex.cosh_add_sinh, ← Complex.cosh_sub_sinh]
theorem bz_conj (t : ℝ) : (bz t).1 = (bz t).1.map conj := by
  have a : conj (cexp ((t : ℂ) / 2)) = cexp ((t : ℂ) / 2) := by
    rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.conj_ofReal]
  have b : conj (cexp (-((t : ℂ) / 2))) = cexp (-((t : ℂ) / 2)) := by
    rw [show -((t : ℂ) / 2) = ((-(t / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.conj_ofReal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [bz, Matrix.map_apply, a, b]
theorem bz_turn : bz (Real.pi * I) * bz (Real.pi * I) = -1 := by
  rw [← bz_add]
  have e : cexp (Real.pi * I) = -1 := Complex.exp_pi_mul_I
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bz, show (Real.pi * I + Real.pi * I) / 2 = Real.pi * I by ring, Complex.exp_neg, e, Matrix.SpecialLinearGroup.coe_neg]

theorem cb_real {n : ℕ} (s : ℝ) (x : Fin n → E4) : cboost 2 s (re4 x) = re4 fun j => lorentz (bz s) (x j) := by
  rw [← (boostGeometry 2).1 s (bz s) (bz_boost s)]
  funext j μ
  rw [clor_eq]
  have a : rp (re4 x j) = x j := by ext ν; simp [rp, re4]
  have b : ip (re4 x j) = 0 := by ext ν; simp [ip, re4]
  rw [a, b, map_zero]; simp [re4]

theorem cb_pi {n : ℕ} (t : ℂ) (x : Fin n → E4) : cboost 2 (t + Real.pi * I) (re4 x) = cboost 2 t (re4 fun j => refl (x j)) := by
  have c : cosh (t + Real.pi * I) = -cosh t := by rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have s : sinh (t + Real.pi * I) = -sinh t := by rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  funext j μ
  fin_cases μ <;> simp [cboost, re4, refl_apply, c, s]

theorem re4_inj {n : ℕ} {x y : Fin n → E4} (h : re4 x = re4 y) (j) : x j = y j := by
  ext μ; exact Complex.ofReal_injective (congrFun (congrFun h j) μ)

/-- The two edges of the first strip and of the reversed one. -/
theorem carried_real {n : ℕ} (s : ℝ) (h : Fin n → Test) : Carried s h fun j => GoT.pb (bz s) (h j) := fun x y e j => by
  rw [cb_real] at e; rw [re4_inj e j]; exact pb_apply _ _ _
theorem carried_pi {n : ℕ} (s : ℝ) (h : Fin n → Test) : Carried (s + Real.pi * I) h fun j => GoT.pb (bz s) (rf (h j)) := fun x y e j => by
  rw [cb_pi, cb_real] at e; rw [re4_inj e j, pb_apply, rf_apply, refl_refl]
theorem rf_rf (h : Test) : rf (rf h) = h := by ext x; rw [rf_apply, rf_apply, refl_refl]

theorem wedge_rev {n : ℕ} {h : Fin n → Test} (w : Wedge h) : Wedge fun j => rf (h j.rev) := by
  refine ⟨fun j => rf_compact (w.1 _), fun i j ij x hx y hy => ?_⟩
  have := w.2 j.rev i.rev (Fin.rev_lt_rev.2 ij) _ (rf_supp hy) _ (rf_supp hx)
  simp only [refl_apply] at this
  simp only [true_or, or_true, if_true] at this
  rw [show y 0 - x 0 = -x 0 - -y 0 by ring]; linarith

theorem spacelike_of {f g : Test} (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, |y 0 - x 0| < |y 3 - x 3|) : Spacelike f g := fun x hx y hy => by
  have a := sq_lt_sq.2 (h x hx y hy)
  have : spaceSq (x - y) = (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
    simp [spaceSq, Fin.sum_univ_three]
  rw [this]; nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]

theorem spacelike_wedge {n : ℕ} {h : Fin n → Test} (w : Wedge h) {i j} (ij : i < j) : Spacelike (h i) (h j) :=
  spacelike_of fun x hx y hy => (w.2 i j ij x hx y hy).trans_le (le_abs_self _)
theorem spacelike_rf {n : ℕ} {h : Fin n → Test} (w : Wedge h) {i j} (ij : i < j) : Spacelike (rf (h i)) (rf (h j)) :=
  spacelike_of fun x hx y hy => by
    have := (w.2 i j ij _ (rf_supp hx) _ (rf_supp hy)).trans_le (le_abs_self _)
    simp only [refl_apply] at this
    simp only [true_or, or_true, if_true] at this
    rwa [show y 0 - x 0 = -(-y 0 - -x 0) by ring, show y 3 - x 3 = -(-y 3 - -x 3) by ring, abs_neg, abs_neg]

/-! ## Words -/

variable {T : Theory} {n : ℕ}

theorem wd_succ (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test) :
    wd T V h = T.field (V 0) (h 0) (wd T (fun j => V j.succ) fun j => h j.succ) := by
  simp only [wd, List.ofFn_succ, List.prod_cons]; rfl

theorem lor_wd (hr : Relativity T) (A : SL2) (hA : A.1 = A.1.map conj) : ∀ {n : ℕ} (V : Fin n → T.L) (h : Fin n → Test),
    T.U.lor A (wd T V h) = (wd T (fun j => T.rot (A, A) (V j)) (fun j => GoT.pb A (h j)) : T.H)
  | 0, V, h => by simpa [wd] using hr.vacuum_lor A
  | n + 1, V, h => by
    rw [wd_succ, wd_succ, hr.field_lor _ A A _ (GoT.pb A (h 0)) hA (fun x => pb_apply A _ x)]
    congr 3
    exact lor_wd hr A hA (fun j => V j.succ) fun j => h j.succ

/-- A word is linear in each label. -/
def form (u : T.H) (h : Fin n → Test) : MultilinearMap ℂ (fun _ : Fin n => T.L) ℂ :=
  ((innerSL ℂ u).toLinearMap ∘ₗ T.U.smooth.subtype ∘ₗ LinearMap.applyₗ T.Ω).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ n (Module.End ℂ T.U.smooth)).compLinearMap fun j => T.field.flip (h j))

theorem form_apply (u : T.H) (h : Fin n → Test) (V : Fin n → T.L) : form u h V = ⟪u, (wd T V h : T.H)⟫_ℂ := rfl

theorem par_par' (V : T.L) : T.par (T.par V) = V := by
  have e : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  have q := congrArg (fun g => T.rot g V) e
  simpa only [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply] using q
theorem par_rot' (A B : SL2) (V : T.L) : T.par (T.rot (A, B) V) = T.rot (A, B) (T.par V) := by
  have e : ((-1, -1) : SL2 × SL2) * (A, B) = (A, B) * (-1, -1) := by ext <;> simp
  have q := congrArg (fun g => T.rot g V) e
  simpa only [map_mul, Module.End.mul_apply] using q
theorem rot_rot (s t : ℂ) (V : T.L) : T.rot (bz s, bz s) (T.rot (bz t, bz t) V) = T.rot (bz (s + t), bz (s + t)) V := by
  rw [bz_add, show ((bz s * bz t, bz s * bz t) : SL2 × SL2) = (bz s, bz s) * (bz t, bz t) from rfl, map_mul]; rfl
theorem rot_turn (s : ℂ) (V : T.L) : T.rot (bz (s + Real.pi * I), bz (s + Real.pi * I)) (T.rot (bz (Real.pi * I), bz (Real.pi * I)) V) =
    T.rot (bz s, bz s) (T.par V) := by
  rw [← rot_rot]
  congr 1
  rw [← Module.End.mul_apply, ← map_mul]
  change T.rot (bz (Real.pi * I) * bz (Real.pi * I), bz (Real.pi * I) * bz (Real.pi * I)) V = _
  rw [bz_turn]; rfl

/-- To test a linear statement on words, labels with a definite parity are enough. -/
theorem of_parity {F : MultilinearMap ℂ (fun _ : Fin n => T.L) ℂ}
    (h : ∀ (s : Fin n → ℂ) V, (∀ j, s j = 1 ∨ s j = -1) → (∀ j, T.par (V j) = s j • V j) → F V = 0) (V) : F V = 0 := by
  classical
  let e : Fin n → T.L := fun j => (2⁻¹ : ℂ) • (V j + T.par (V j))
  let o : Fin n → T.L := fun j => (2⁻¹ : ℂ) • (V j - T.par (V j))
  have d : V = e + o := by funext j; simp only [e, o, Pi.add_apply]; module
  rw [d, F.map_add_univ]
  refine Finset.sum_eq_zero fun S _ => h (fun j => if j ∈ S then 1 else -1) _ (fun j => by dsimp only; split_ifs <;> simp) fun j => ?_
  by_cases hj : j ∈ S
  · simp only [Finset.piecewise, hj, if_true, e, map_smul, map_add, par_par']; module
  · simp only [Finset.piecewise, hj, if_false, o, map_smul, map_sub, par_par']; module

/-! ## The two strips -/

theorem edge_real (s : ℝ) : (s : ℂ) ∈ edge := Or.inl (by simp)
theorem edge_pi (s : ℝ) : (s + Real.pi * I : ℂ) ∈ edge := Or.inr (by simp)

theorem same (sf : StripFacts) (st : StripTurned) (ro : ReverseOrder) (hL : LabelSpaces T) (hR : LabelRotations T) (hF : Fields T) (hl : Locality T)
    (hr : Relativity T) (lp : ∀ (A : SL2) (f g : Test), Spacelike f g → Spacelike (GoT.pb A f) (GoT.pb A g))
    {u : T.H} (hu : u ∈ Inv T) {h : Fin n → Test} (hw : Wedge h) (sg : Fin n → ℂ) (V : Fin n → T.L)
    (h1 : ∀ j, sg j = 1 ∨ sg j = -1) (hV : ∀ j, T.par (V j) = sg j • V j) (s : ℝ) :
    ⟪u, (wd T (fun j => T.rot (bz s, bz s) (V j)) (fun j => GoT.pb (bz s) (h j)) : T.H)⟫_ℂ = ⟪u, (wd T V h : T.H)⟫_ℂ := by
  obtain ⟨g, gc, gd, ⟨C, gb⟩, ge⟩ := st T hL hR hF hr n V h hw u hu
  obtain ⟨g', gc', gd', ⟨C', gb'⟩, ge'⟩ := st T hL hR hF hr n (fun j => T.rot (bz (Real.pi * I), bz (Real.pi * I)) (V j.rev)) _ (wedge_rev hw) u hu
  obtain ⟨a, a2, ha⟩ := ro n sg h1
  have hp (t : ℂ) (j) : T.par (T.rot (bz t, bz t) (V j)) = sg j • T.rot (bz t, bz t) (V j) := by rw [par_rot', hV, map_smul]
  have key (t : ℂ) (k : Fin n → Test) (hk : ∀ i j, i < j → Spacelike (k i) (k j)) :
      ⟪u, (wd T (fun j => T.rot (bz t, bz t) (V j)) k : T.H)⟫_ℂ =
        a * ⟪u, (wd T (fun j => T.rot (bz t, bz t) (V j.rev)) (fun j => k j.rev) : T.H)⟫_ℂ := by
    rw [ha T hl _ k (hp t) hk, Submodule.coe_smul, inner_smul_right]; rfl
  have r1 (s : ℝ) : g' s = a * g (s + Real.pi * I) := by
    rw [ge _ (edge_pi s) _ (carried_pi s h), key _ _ fun i j ij => lp _ _ _ (spacelike_rf hw ij), ← mul_assoc, ← sq, a2, one_mul,
      ge' _ (edge_real s) (fun j => GoT.pb (bz s) (rf (h j.rev))) (carried_real s _)]
    simp only [rot_rot]
  have b2 : ((∏ j, sg j) * a) ^ 2 = 1 := by
    rw [mul_pow, a2, mul_one, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => by rcases h1 j with e | e <;> simp [e]
  have r2 (s : ℝ) : g' (s + Real.pi * I) = (∏ j, sg j) * a * g s := by
    have c := carried_pi s fun j => rf (h (Fin.rev j))
    simp only [rf_rf] at c
    rw [ge' _ (edge_pi s) _ c, ge _ (edge_real s) _ (carried_real s h), key _ _ fun i j ij => lp _ _ _ (spacelike_wedge hw ij)]
    simp only [rot_turn, hV, map_smul]
    rw [← form_apply, ← form_apply, MultilinearMap.map_smul_univ, smul_eq_mul, Fintype.prod_equiv Fin.revPerm (fun j => sg j.rev) sg fun j => rfl]
    linear_combination -(∏ j, sg j) * (form u (fun j => GoT.pb (bz s) (h j.rev)) fun j => T.rot (bz s, bz s) (V j.rev)) * a2
  have e := sf.2 g g' a _ gc gc' gd gd' ⟨max C C', fun t ht => ⟨(gb t ht).trans (le_max_left _ _), (gb' t ht).trans (le_max_right _ _)⟩⟩ a2 b2 r1 r2 s
  have z := ge ((0 : ℝ) : ℂ) (edge_real 0) h fun x y e j => by
    rw [cb_real] at e; rw [re4_inj e j, Complex.ofReal_zero, bz_zero, GoT.Lorentz.lorentz_one]
  rw [ge _ (edge_real s) _ (carried_real s h)] at e
  rw [e, ← Complex.ofReal_zero, z]
  simp only [Complex.ofReal_zero, bz_zero, show ((1, 1) : SL2 × SL2) = 1 from rfl, map_one, Module.End.one_apply]

/-! ## The group -/

theorem inv_lor {u : T.H} (h : u ∈ Inv T) (A : SL2) : T.U.lor A u ∈ Inv T := fun x => by
  have hl : lorentz A (lorentz A⁻¹ x) = x := by have := lorentz_inv A⁻¹ x; rwa [inv_inv] at this
  rw [← hl, ← T.U.covariant, h]

theorem lor_mul (A B : SL2) (v : T.H) : T.U.lor (A * B) v = T.U.lor A (T.U.lor B v) := by rw [map_mul]; rfl
theorem lor_inv (A : SL2) (v : T.H) : T.U.lor A (T.U.lor A⁻¹ v) = v := by rw [← lor_mul, mul_inv_cancel, map_one]; rfl

/-- The elements that fix every invariant vector. -/
def fixer (T : Theory) : Subgroup SL2 where
  carrier := {A | ∀ u ∈ Inv T, T.U.lor A u = u}
  one_mem' u _ := by rw [map_one]; rfl
  mul_mem' {A B} a b u hu := by rw [lor_mul, b u hu, a u hu]
  inv_mem' {A} a u hu := by
    have := a _ (inv_lor hu A⁻¹); rwa [lor_inv, eq_comm] at this

theorem fixer_normal : (fixer T).Normal := ⟨fun A a g u hu => by
  change T.U.lor (g * A * g⁻¹) u = u
  rw [lor_mul, lor_mul, a _ (inv_lor hu _), lor_inv]⟩

theorem _root_.Recon.lorentzFixed_of_nodes (sf : StripFacts) (st : StripTurned) (ro : ReverseOrder) (wt : WedgeTotal) (bn : BoostNormal) : LorentzFixed := by
  intro T hL hR hF hl hr v hv A
  have lp : ∀ (A : SL2) (f g : Test), Spacelike f g → Spacelike (GoT.pb A f) (GoT.pb A g) := by
    intro A f g e x hx y hy
    have k := e _ (pb_supp hx) _ (pb_supp hy)
    have d := GoT.Lorentz.lorentz_sq A⁻¹ (x - y)
    rw [← PiLp.sub_apply, ← map_sub] at k
    rw [← PiLp.sub_apply]
    linarith
  have top : fixer T = ⊤ := bn _ fixer_normal fun t => by
    rw [← (fixer T).inv_mem_iff]
    intro u hu
    refine sub_eq_zero.1 (wt T hF hr.spectrum _ (fun x => by rw [map_sub, inv_lor hu, hu]) fun n V h hw => ?_)
    refine of_parity (F := form _ h) (fun sg V h1 hV => ?_) V
    have := same sf st ro hL hR hF hl hr lp hu hw sg V h1 hV t
    rw [form_apply, inner_sub_left, ← (T.U.lor (bz t)).inner_map_map (T.U.lor (bz t)⁻¹ u), lor_inv, lor_wd hr _ (bz_conj t), this, sub_self]
  exact (top ▸ Subgroup.mem_top A : A ∈ fixer T) v hv

end Recon.Fixed
