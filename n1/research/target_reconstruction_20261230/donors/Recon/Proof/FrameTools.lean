import Recon.Proof.FlowDeriv
import Recon.Proof.StripDer

/-! # Tools for the two frames: motions of words, curves of motions, tangent vectors

`mv o m F` is the word `F` after the motion `m`. A curve of motions starts at the identity and has a derivative there. `tan K F c` is the derivative
of the vector of the word `F` along the curve `c`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

namespace Fr

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

open Poin Rig Near

/-! ## Motions of words -/

/-- A Euclidean motion: first the rotation `(A, B)`, then the translation by `y`. -/
structure Mo where
  A : SL2
  B : SL2
  y : E4
  uA : A.1 ∈ unitaryGroup (Fin 2) ℂ
  uB : B.1 ∈ unitaryGroup (Fin 2) ℂ

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

theorem mv_exists (o : Ops Label) (m : Mo) (F : Wd Label) : ∃ F', Rigid o m.A m.B m.y F F' := by
  obtain ⟨F1, h⟩ := exists_turned o m.A m.B m.uA m.uB F
  have := then_moved (of_turned h) (shw_moved m.y F1)
  rw [zero_add] at this
  exact ⟨_, this⟩

/-- The moved word. -/
def mv (o : Ops Label) (m : Mo) (F : Wd Label) : Wd Label := (mv_exists o m F).choose

theorem mv_spec (m : Mo) (F : Wd Label) : Rigid o m.A m.B m.y F (mv o m F) := (mv_exists o m F).choose_spec

theorem rigid_unique (m : Mo) {F F' F'' : Wd Label} (h : Rigid o m.A m.B m.y F F') (h' : Rigid o m.A m.B m.y F F'') : F' = F'' := by
  have a := then_moved h (shw_moved (-m.y) F')
  have a' := then_moved h' (shw_moved (-m.y) F'')
  rw [add_neg_cancel] at a a'
  have e := turned_unique m.uA m.uB (to_turned a) (to_turned a')
  rw [Late.moved_eq (shw_back m.y F'), e, ← Late.moved_eq (shw_back m.y F'')]

theorem mv_eq (m : Mo) {F F' : Wd Label} (h : Rigid o m.A m.B m.y F F') : mv o m F = F' := rigid_unique m (mv_spec m F) h

theorem mv_one {m : Mo} (hA : m.A = 1) (hB : m.B = 1) (hy : m.y = 0) (F : Wd Label) : mv o m F = F := by
  have := mv_spec (o := o) m F
  rw [hA, hB, hy] at this
  exact Rig.trivial this

/-- Two motions, one after the other. -/
theorem mv_mv {m n k : Mo} (hA : k.A = m.A * n.A) (hB : k.B = m.B * n.B) (hy : euc k.y = m.A.1 * euc n.y * m.B.1ᵀ + euc m.y) (F : Wd Label) :
    mv o m (mv o n F) = mv o k F := by
  obtain ⟨F1, h⟩ := exists_turned o m.A m.B m.uA m.uB (mv o n F)
  have h1 := then_moved (of_turned h) (shw_moved m.y F1)
  rw [zero_add] at h1
  have e : euc (k.y - m.y) = m.A.1 * euc n.y * m.B.1ᵀ := by
    have := euc_add (k.y - m.y) m.y
    rw [sub_add_cancel, hy] at this
    exact (add_right_cancel this).symm
  have h2 := then_moved (then_turned n.uA n.uB e (mv_spec n F) h) (shw_moved m.y F1)
  rw [sub_add_cancel, ← hA, ← hB] at h2
  rw [mv_eq m h1, mv_eq k h2]

/-- `d` after `g` is the same motion as `g` after `c`. -/
structure Cross (g c d : Mo) : Prop where
  A : d.A * g.A = g.A * c.A
  B : d.B * g.B = g.B * c.B
  y : euc d.y + d.A.1 * euc g.y * d.B.1ᵀ = g.A.1 * euc c.y * g.B.1ᵀ + euc g.y

theorem mv_cross {g c d : Mo} (h : Cross g c d) (F : Wd Label) : mv o d (mv o g F) = mv o g (mv o c F) := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation g.A g.B g.uA g.uB
  let k : Mo := ⟨g.A * c.A, g.B * c.B, R c.y + g.y, (unitaryGroup (Fin 2) ℂ).mul_mem g.uA c.uA, (unitaryGroup (Fin 2) ℂ).mul_mem g.uB c.uB⟩
  have e : euc k.y = g.A.1 * euc c.y * g.B.1ᵀ + euc g.y := by rw [← hR]; exact euc_add _ _
  rw [mv_mv (k := k) rfl rfl e, mv_mv (k := k) h.A.symm h.B.symm (by rw [e, ← h.y, add_comm])]

/-! ## Curves of motions -/

/-- A smooth curve of motions through the identity, with its derivative there. -/
structure Crv where
  m : ℝ → Mo
  a : M2
  b : M2
  w : E4
  sA : ∀ i j, ContDiff ℝ ∞ fun t => (m t).A.1 i j
  sB : ∀ i j, ContDiff ℝ ∞ fun t => (m t).B.1 i j
  sy : ContDiff ℝ ∞ fun t => (m t).y
  dA : ∀ i j, HasDerivAt (fun t => (m t).A.1 i j) (a i j) 0
  dB : ∀ i j, HasDerivAt (fun t => (m t).B.1 i j) (b i j) 0
  dy : HasDerivAt (fun t => (m t).y) w 0
  z : (m 0).A = 1 ∧ (m 0).B = 1 ∧ (m 0).y = 0

theorem Crv.zero (c : Crv) (F : Wd Label) : mv o (c.m 0) F = F := mv_one c.z.1 c.z.2.1 c.z.2.2 F

/-- The derivative of the vector of a word along a curve. -/
def tan (K : Space S o) (F : Wd Label) (c : Crv) : K.H := deriv (fun t => K.cls (mv o (c.m t) F)) 0

/-- The same, followed by a fixed motion. -/
def Tan (K : Space S o) (F : Wd Label) (g : Mo) (c : Crv) : K.H := deriv (fun t => K.cls (mv o g (mv o (c.m t) F))) 0

theorem Tan_one (K : Space S o) (F : Wd Label) {g : Mo} (hA : g.A = 1) (hB : g.B = 1) (hy : g.y = 0) (c : Crv) : Tan K F g c = tan K F c := by
  simp only [Tan, tan, mv_one hA hB hy]

theorem Tan_cross (K : Space S o) (F : Wd Label) {g : Mo} {c d : Crv} (h : ∀ t, Cross g (c.m t) (d.m t)) : Tan K F g c = tan K (mv o g F) d := by
  simp only [Tan, tan, mv_cross (h _)]

theorem tan_der (hS : OrbitSmooth Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) (c : Crv) :
    (∀ᶠ t in 𝓝 0, Positive (mv o (c.m t) F)) ∧ HasDerivAt (fun t => K.cls (mv o (c.m t) F)) (tan K F c) 0 := by
  have h := hS S G o ax K (fun p => (c.m p.1).A) (fun p => (c.m p.1).B) (fun p => (c.m p.1).y) (fun i j => (c.sA i j).comp contDiff_fst)
    (fun i j => (c.sB i j).comp contDiff_fst) (c.sy.comp contDiff_fst) (fun p => ⟨(c.m p.1).uA, (c.m p.1).uB⟩) F (fun p => mv o (c.m p.1) F) pF
    (fun p => mv_spec _ F) (0, 0) (by simp only [c.zero]; exact pF)
  have l : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  refine ⟨(l.continuous.tendsto' 0 (0, 0) rfl).eventually h.1, ?_⟩
  have : ContDiffAt ℝ ∞ (fun t : ℝ => K.cls (mv o (c.m t) F)) 0 := ContDiffAt.comp (g := fun q : ℝ × ℝ => K.cls (mv o (c.m q.1) F))
    (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) h.2 l.contDiffAt
  exact (this.differentiableAt (by simp)).hasDerivAt

/-- The tangent vector is linear in the derivative of the curve. -/
theorem tan_lin (hT : OrbitTangent Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) (c c1 c2 : Crv) (r s : ℝ)
    (ha : c.a = (r : ℂ) • c1.a + (s : ℂ) • c2.a) (hb : c.b = (r : ℂ) • c1.b + (s : ℂ) • c2.b) (hw : c.w = r • c1.w + s • c2.w) :
    tan K F c = (r : ℂ) • tan K F c1 + (s : ℂ) • tan K F c2 := by
  let C : Fin 3 → Crv := ![c, c1, c2]
  have h := hT S G o ax K F pF (fun i t => ((C i).m t).A) (fun i t => ((C i).m t).B) (fun i t => ((C i).m t).y) (fun i t => mv o ((C i).m t) F) r s
    (fun i => ⟨(C i).sA, (C i).sB, (C i).sy⟩) (fun i t => ⟨((C i).m t).uA, ((C i).m t).uB⟩) (fun i => (C i).z) (fun i t => mv_spec _ F)
    (fun j k => by rw [((C 0).dA j k).deriv, ((C 1).dA j k).deriv, ((C 2).dA j k).deriv]; exact congrFun (congrFun ha j) k)
    (fun j k => by rw [((C 0).dB j k).deriv, ((C 1).dB j k).deriv, ((C 2).dB j k).deriv]; exact congrFun (congrFun hb j) k)
    (by rw [(C 0).dy.deriv, (C 1).dy.deriv, (C 2).dy.deriv]; exact hw)
  rw [Complex.coe_smul, Complex.coe_smul]
  exact h

/-- An operator that moves words moves their tangent vectors. -/
theorem unit_tan (hS : OrbitSmooth Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) (V : K.H ≃ₗᵢ[ℂ] K.H) (g : Mo)
    (hV : ∀ F, Positive F → V (K.cls F) = K.cls (mv o g F)) (c : Crv) : V (tan K F c) = Tan K F g c := by
  obtain ⟨p, d⟩ := tan_der hS ax K pF c
  exact ((FD.iso V d).congr_of_eventuallyEq (p.mono fun t ht => (hV _ ht).symm)).deriv.symm

/-! ## Rotations: conjugation of curves -/

theorem entry_smooth {X : ℝ → M2} (h : ∀ i j, ContDiff ℝ ∞ fun t => X t i j) (P Q : M2) (i j : Fin 2) : ContDiff ℝ ∞ fun t => (P * X t * Q) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (ContDiff.sum fun l _ => contDiff_const.mul (h l k)).mul contDiff_const

theorem entry_der {X : ℝ → M2} {X' : M2} (h : ∀ i j, HasDerivAt (fun t => X t i j) (X' i j) 0) (P Q : M2) (i j : Fin 2) :
    HasDerivAt (fun t => (P * X t * Q) i j) ((P * X' * Q) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ => (h l k).const_mul _).mul_const _

theorem inv_mem {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (A⁻¹).1 ∈ unitaryGroup (Fin 2) ℂ := (mem_inv h).2

/-- The curve `g c g⁻¹` for rotations. -/
def cjg (g : Mo) (c : Crv) : Crv where
  m t := ⟨g.A * (c.m t).A * g.A⁻¹, g.B * (c.m t).B * g.B⁻¹, 0,
    (unitaryGroup (Fin 2) ℂ).mul_mem ((unitaryGroup (Fin 2) ℂ).mul_mem g.uA (c.m t).uA) (inv_mem g.uA),
    (unitaryGroup (Fin 2) ℂ).mul_mem ((unitaryGroup (Fin 2) ℂ).mul_mem g.uB (c.m t).uB) (inv_mem g.uB)⟩
  a := g.A.1 * c.a * (g.A⁻¹).1
  b := g.B.1 * c.b * (g.B⁻¹).1
  w := 0
  sA := entry_smooth c.sA _ _
  sB := entry_smooth c.sB _ _
  sy := contDiff_const
  dA := entry_der c.dA _ _
  dB := entry_der c.dB _ _
  dy := hasDerivAt_const _ _
  z := ⟨by simp only [c.z.1, mul_one, mul_inv_cancel], by simp only [c.z.2.1, mul_one, mul_inv_cancel], rfl⟩

theorem euc_zero : euc 0 = 0 := by simp [euc]

theorem conj_cross {g : Mo} (hg : g.y = 0) {c : Crv} (hc : ∀ t, (c.m t).y = 0) (t : ℝ) : Cross g (c.m t) ((cjg g c).m t) where
  A := inv_mul_cancel_right _ _
  B := inv_mul_cancel_right _ _
  y := by simp only [hc, hg, cjg, euc_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem conj_rel {A : SL2} {a a1 a2 : M2} {r s : ℂ} (h : a * A.1 = r • (A.1 * a1) + s • (A.1 * a2)) :
    a = r • (A.1 * a1 * (A⁻¹).1) + s • (A.1 * a2 * (A⁻¹).1) := by
  have i : A.1 * (A⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have := congrArg (· * (A⁻¹).1) h
  simpa only [Matrix.mul_assoc, i, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul] using this

/-- The tangent vector of a turned word is a combination of turned tangent vectors, if the matrices say so. -/
theorem turn_tan (hT : OrbitTangent Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} {g : Mo} (hg : g.y = 0) (pF : Positive (mv o g F)) (c c1 c2 : Crv)
    (h1 : ∀ t, (c1.m t).y = 0) (h2 : ∀ t, (c2.m t).y = 0) (hw : c.w = 0) (r s : ℝ)
      (ha : c.a * g.A.1 = (r : ℂ) • (g.A.1 * c1.a) + (s : ℂ) • (g.A.1 * c2.a))
    (hb : c.b * g.B.1 = (r : ℂ) • (g.B.1 * c1.b) + (s : ℂ) • (g.B.1 * c2.b)) :
    tan K (mv o g F) c = (r : ℂ) • Tan K F g c1 + (s : ℂ) • Tan K F g c2 := by
  rw [Tan_cross K F (conj_cross hg h1), Tan_cross K F (conj_cross hg h2)]
  exact tan_lin hT ax K pF c _ _ r s (conj_rel ha) (conj_rel hb) (by rw [hw]; simp [cjg])

end Fr

end Recon
