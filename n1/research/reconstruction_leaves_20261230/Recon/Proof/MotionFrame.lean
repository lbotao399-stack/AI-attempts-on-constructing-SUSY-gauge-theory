import Recon.Proof.SpinFrame

/-! # The node `MotionFrameExists`

The frame is the closed span of `(cls F, -i ∂ε cls (C_ε F), -i ∂ε cls (F + ε e0), ∂ε cls (F + ε e3))` for the positive words `F`, where `C` is the
rotation in the plane `(x₀, x₃)`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon
namespace Fr

open Poin Rig Near

variable {S : Schwinger} {G : Points} {o : Ops}

/-! ## Rotations about a point -/

/-- The unit vector of the third axis. -/
def e3 : E4 := sp (Pi.single 2 1)

theorem sp_single (t : ℝ) : sp (Pi.single 2 t) = t • e3 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (0 : ℝ) = t * 0; rw [mul_zero]
  · change (Pi.single 2 t : Fin 3 → ℝ) j = t * (Pi.single 2 1 : Fin 3 → ℝ) j
    simp [Pi.single_apply]

theorem e_val : (e0 0 = 1 ∧ e0 1 = 0 ∧ e0 2 = 0 ∧ e0 3 = 0) ∧ e3 0 = 0 ∧ e3 1 = 0 ∧ e3 2 = 0 ∧ e3 3 = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
  · simp [e0]
  · simp [e0]
  · simp [e0]
  · simp [e0]
  · change (Pi.single 2 1 : Fin 3 → ℝ) 0 = 0; simp
  · change (Pi.single 2 1 : Fin 3 → ℝ) 1 = 0; simp
  · change (Pi.single 2 1 : Fin 3 → ℝ) 2 = 1; simp

theorem turn_val (t : ℝ) (v : E4) :
    Plane.turn ax3 t v = v + (Real.cos t - 1) • (v 0 • e0 + v 3 • e3) + Real.sin t • (v 3 • e0 - v 0 • e3) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := e_val
  have s : ∑ s : Fin 3, ax3 s * v s.succ = v 3 := by simp [ax3]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  fin_cases i
  · change Real.cos t * v 0 + Real.sin t * ∑ s : Fin 3, ax3 s * v s.succ = v 0 + (Real.cos t - 1) * (v 0 * e0 0 + v 3 * e3 0) +
      Real.sin t * (v 3 * e0 0 - v 0 * e3 0)
    rw [s, a0, b0]; ring
  · change v 1 + ((Real.cos t - 1) * ∑ s : Fin 3, ax3 s * v s.succ - Real.sin t * v 0) * 0 = v 1 + (Real.cos t - 1) * (v 0 * e0 1 + v 3 * e3 1) +
      Real.sin t * (v 3 * e0 1 - v 0 * e3 1)
    rw [a1, b1]; ring
  · change v 2 + ((Real.cos t - 1) * ∑ s : Fin 3, ax3 s * v s.succ - Real.sin t * v 0) * 0 = v 2 + (Real.cos t - 1) * (v 0 * e0 2 + v 3 * e3 2) +
      Real.sin t * (v 3 * e0 2 - v 0 * e3 2)
    rw [a2, b2]; ring
  · change v 3 + ((Real.cos t - 1) * ∑ s : Fin 3, ax3 s * v s.succ - Real.sin t * v 0) * 1 = v 3 + (Real.cos t - 1) * (v 0 * e0 3 + v 3 * e3 3) +
      Real.sin t * (v 3 * e0 3 - v 0 * e3 3)
    rw [s, a3, b3]; ring

/-- The rotation in the plane `(x₀, x₃)` about the point `v`. -/
def sC (v : E4) : Crv where
  m t := ⟨Ct t, Ct' t, v - Plane.turn ax3 t v, mem_Ct t, mem_Ct' t⟩
  a := d3
  b := d3
  w := v 0 • e3 - v 3 • e0
  sA := bC.sA
  sB := bC.sB
  sy := by
    simp only [turn_val]
    exact contDiff_const.sub ((contDiff_const.add ((Real.contDiff_cos.sub contDiff_const).smul contDiff_const)).add
      (Real.contDiff_sin.smul contDiff_const))
  dA := bC.dA
  dB := bC.dB
  dy := by
    simp only [turn_val]
    have c := ((Real.hasDerivAt_cos 0).sub_const 1).smul_const (v 0 • e0 + v 3 • e3)
    have s := (Real.hasDerivAt_sin 0).smul_const (v 3 • e0 - v 0 • e3)
    convert ((c.const_add v).add s).const_sub v using 1
    simp
  z := ⟨Ct_zero.1, Ct_zero.2, by simp [turn_val]⟩

theorem euc_smul (r : ℝ) (x : E4) : euc (r • x) = (r : ℂ) • euc x := by
  simp only [euc, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

/-- A rotation about a point is a translated rotation. -/
theorem cross_T (v : E4) (t : ℝ) : Cross (gT v) (bC.m t) ((sC v).m t) where
  A := by change Ct t * 1 = 1 * Ct t; rw [mul_one, one_mul]
  B := by change Ct' t * 1 = 1 * Ct' t; rw [mul_one, one_mul]
  y := by
    change euc (v - Plane.turn ax3 t v) + (Ct t).1 * euc v * (Ct' t).1ᵀ = (1 : M2) * euc 0 * (1 : M2)ᵀ + euc v
    rw [← euc_ct, ← euc_add, sub_add_cancel, euc_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add]

theorem cross_TT (v v' : E4) (t : ℝ) : Cross (gT v) ((tC v').m t) ((tC v').m t) where
  A := rfl
  B := rfl
  y := by
    change euc (t • v') + (1 : M2) * euc v * (1 : M2)ᵀ = (1 : M2) * euc (t • v') * (1 : M2)ᵀ + euc v
    simp

theorem cross_B (s : ℝ) (v : E4) (t : ℝ) : Cross (gB s) ((tC v).m t) ((tC (Plane.turn ax3 s v)).m t) where
  A := by change 1 * Ct s = Ct s * 1; rw [mul_one, one_mul]
  B := by change 1 * Ct' s = Ct' s * 1; rw [mul_one, one_mul]
  y := by
    change euc (t • Plane.turn ax3 s v) + (1 : M2) * euc 0 * (1 : M2)ᵀ = (Ct s).1 * euc (t • v) * (Ct' s).1ᵀ + euc 0
    rw [euc_smul, euc_ct, euc_smul, euc_zero]; simp

/-! ## The generators -/

/-- The generator of a word. -/
def motionV (K : Space S o) (F : Wd) : Fin 4 → K.H := ![K.cls F, -I • tan K F bC, -I • tan K F (tC e0), tan K F (tC e3)]

def MotionSet (K : Space S o) : Set (Fin 4 → K.H) := {p | ∃ F, Positive F ∧ p = motionV K F}

/-- The generators with the moved words written out; `motionGen_eq`: this is the same set. -/
def MotionGen (K : Space S o) : Set (Fin 4 → K.H) :=
  {p | ∃ (F : Wd) (Fb Ft Fy : ℝ → Wd), Positive F ∧ (∀ t : ℝ, Turned o (BoostFam.M 2 (t * I)) (BoostFam.N 2 (t * I)) F (Fb t)) ∧
    (∀ t : ℝ, Moved (t • e0) F (Ft t)) ∧ (∀ t : ℝ, Moved (sp (Pi.single 2 t)) F (Fy t)) ∧
    p = ![K.cls F, -I • deriv (fun t => K.cls (Fb t)) 0, -I • deriv (fun t => K.cls (Ft t)) 0, deriv (fun t => K.cls (Fy t)) 0]}

theorem motionGen_eq (K : Space S o) : MotionGen K = MotionSet K := by
  ext p
  constructor
  · rintro ⟨F, Fb, Ft, Fy, pF, h1, h2, h3, rfl⟩
    obtain rfl : (fun t => mv o (bC.m t) F) = Fb := funext fun t => mv_eq _ (Rig.of_turned (h1 t))
    obtain rfl : (fun t => mv o ((tC e0).m t) F) = Ft := funext fun t => mv_eq _ (Rig.of_moved (h2 t))
    obtain rfl : (fun t => mv o ((tC e3).m t) F) = Fy := funext fun t => mv_eq _ (Rig.of_moved (y := t • e3) (sp_single t ▸ h3 t))
    exact ⟨F, pF, rfl⟩
  · rintro ⟨F, pF, rfl⟩
    exact ⟨F, fun t => mv o (bC.m t) F, fun t => mv o ((tC e0).m t) F, fun t => mv o ((tC e3).m t) F, pF,
      fun t => Rig.to_turned (mv_spec (bC.m t) F), fun t => mv_gT _ F, fun t => (sp_single t).symm ▸ mv_gT (t • e3) F, rfl⟩

section
variable (hT : OrbitTangent) (ax : Axioms S G o) (K : Space S o) {F : Wd} (t : ℝ)
include hT ax

theorem motion_B (pF : Positive (mv o (gB t) F)) :
    tan K (mv o (gB t) F) (tC e0) = (Real.cos t : ℂ) • Tan K F (gB t) (tC e0) + (Real.sin t : ℂ) • Tan K F (gB t) (tC e3) ∧
    tan K (mv o (gB t) F) (tC e3) = (Real.cos t : ℂ) • Tan K F (gB t) (tC e3) + (-(Real.sin t : ℂ)) • Tan K F (gB t) (tC e0) := by
  obtain ⟨⟨a0, -, -, a3⟩, b0, -, -, b3⟩ := e_val
  have h := Real.cos_sq_add_sin_sq t
  have z (r s : ℝ) : (0 : M2) = (r : ℂ) • (0 : M2) + (s : ℂ) • (0 : M2) := by simp
  rw [Tan_cross K F (cross_B t e0), Tan_cross K F (cross_B t e3)]
  constructor
  · refine tan_lin hT ax K pF _ _ _ _ _ (z _ _) (z _ _) ?_
    change e0 = _ • Plane.turn ax3 t e0 + _ • Plane.turn ax3 t e3
    rw [turn_val, turn_val, a0, a3, b0, b3]
    match_scalars <;> first | ring1 | linear_combination -h
  · rw [← Complex.ofReal_neg]
    refine tan_lin hT ax K pF _ _ _ _ _ (z _ _) (z _ _) ?_
    change e3 = _ • Plane.turn ax3 t e3 + _ • Plane.turn ax3 t e0
    rw [turn_val, turn_val, a0, a3, b0, b3]
    match_scalars <;> first | ring1 | linear_combination -h

/-- A translation by `v` in the plane `(x₀, x₃)`. -/
theorem motion_T (v u : E4) (r : ℝ) (hv : v 0 • e3 - v 3 • e0 + r • u = 0) (pF : Positive (mv o (gT v) F)) :
    tan K (mv o (gT v) F) bC = Tan K F (gT v) bC + (r : ℂ) • Tan K F (gT v) (tC u) := by
  rw [Tan_cross K F (cross_T v), Tan_cross K F (cross_TT v u)]
  have := tan_lin hT ax K pF bC (sC v) (tC u) 1 r (by simp [bC, sC, tC]) (by simp [bC, sC, tC]) (by
    change 0 = (1 : ℝ) • (v 0 • e3 - v 3 • e0) + r • u
    rw [one_smul, hv])
  rwa [Complex.ofReal_one, one_smul] at this

end

theorem space_positive {y : E4} (hy : y 0 = 0) {F : Wd} (pF : Positive F) : Positive (mv o (gT y) F) := by
  rw [Late.moved_eq (mv_gT y F)]
  refine ⟨shw_ordered pF.1, fun q hq x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have := pF.2 r hr _ (sh_support hx)
  rwa [PiLp.sub_apply, hy, sub_zero] at this

end Fr

open Fr Poin

/-- **The node `MotionFrameExists`, from its tools.** -/
theorem motionFrameExists_of (hS : OrbitSmooth) (hT : OrbitTangent) (hD : StripDer) (hM : StripMem) (hG : GraphClosed) : MotionFrameExists := by
  intro S G o ax K P Y hY
  obtain ⟨⟨a0, -, -, a3⟩, b0, -, -, b3⟩ := e_val
  have aY (t : ℝ) (F : Wd) (pF : Positive F) : Y.u t (K.cls F) = K.cls (mv o (gT (t • e3)) F) := by
    rw [hY]; refine P.space _ _ _ pF ?_
    rw [sp_single]; exact mv_gT _ F
  refine ⟨Dc (MotionSet K), Dc_closed _, first_dense K fun F pF => ⟨_, ⟨F, pF, rfl⟩, rfl⟩, Dc_der hG P.B 1 ?_, Dc_der hG P.T 2 ?_, Dc_der hG Y 3 ?_,
    fun p hp t => ?_, fun p hp t => ?_, fun p hp t => ?_⟩
  · rintro _ ⟨F, pF, rfl⟩
    exact str_der hS ax (strB hD ax K P) bC (fun _ => rfl) pF
  · rintro _ ⟨F, pF, rfl⟩
    exact str_der hS ax (strT hD ax K P) (tC e0) (fun _ => rfl) pF
  · rintro _ ⟨F, pF, rfl⟩
    exact (tan_der hS ax K pF (tC e3)).2.congr_of_eventuallyEq (.of_forall fun t => aY t F pF)
  · let k : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, Complex.cosh t, -Complex.sinh t], ![0, 0, -Complex.sinh t, Complex.cosh t]]
    have := Dc_map (X := MotionSet K) (mix (P.B.u t) k) ?_ p hp
    · convert this using 1
      funext i; rw [mix_apply]
      fin_cases i <;> simp [k, Fin.sum_univ_four, sub_eq_add_neg, add_comm]
    · rintro _ ⟨F, pF, rfl⟩
      let q : Fin 3 → Fin 3 → ℂ → ℂ := ![![fun _ => -I, fun _ => 0, fun _ => 0],
        ![fun _ => 0, fun z => -I * Complex.cosh z, fun z => (-1) * Complex.sinh z],
        ![fun _ => 0, fun z => I * Complex.sinh z, Complex.cosh]]
      have := str_mem hM (strB hD ax K P) ⟨Ct_zero.1, Ct_zero.2, rfl⟩ (Dc_closed (MotionSet K)) pF
        ![bC, tC e0, tC e3] q (fun i j => ?_) (fun s ps => ?_) t
      · convert this using 1
        funext i; rw [mix_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [k, Fin.sum_univ_four, motionV]
        · rw [Fin.cons_succ]; congr 1
          fin_cases i <;> simp [k, q, Fin.sum_univ_four, Fin.sum_univ_three, motionV] <;> module
      · have c1 := Complex.differentiable_cosh
        have c2 := Complex.differentiable_sinh
        fin_cases i <;> fin_cases j <;> simp only [q] <;>
          first | exact c1 | exact differentiable_const _ | exact c1.const_mul _ | exact c2.const_mul _
      · obtain ⟨m2, m3⟩ := motion_B hT ax K s ps
        have m1 := (spin_B hT ax K s ps).1
        obtain ⟨h1, h2⟩ := cos_im s
        refine Dc_gen ⟨_, ps, ?_⟩
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        rw [Fin.cons_succ]
        fin_cases i
        · simp [q, Fin.sum_univ_three, motionV, m1]
        · simp [q, Fin.sum_univ_three, motionV, m2, h1, h2, -Complex.ofReal_cos, -Complex.ofReal_sin, smul_smul]
          match_scalars <;> simp only [Complex.coe_algebraMap, Complex.ofReal_cos, Complex.ofReal_sin] <;> ring
        · simp [q, Fin.sum_univ_three, motionV, m3, h1, h2, -Complex.ofReal_cos, -Complex.ofReal_sin, smul_smul]
          match_scalars <;> simp only [Complex.coe_algebraMap, Complex.ofReal_cos, Complex.ofReal_sin]
          linear_combination (Complex.sin s) * I_sq
  · let k : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, 0, (t : ℂ)], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    have := Dc_map (X := MotionSet K) (mix (P.T.u t) k) ?_ p hp
    · convert this using 1
      funext i; rw [mix_apply]
      fin_cases i <;> simp [k, Fin.sum_univ_four]
    · rintro _ ⟨F, pF, rfl⟩
      let q : Fin 3 → Fin 3 → ℂ → ℂ := ![![fun _ => -I, fun _ => 0, id], ![fun _ => 0, fun _ => -I, fun _ => 0],
        ![fun _ => 0, fun _ => 0, fun _ => 1]]
      have := str_mem hM (strT hD ax K P) ⟨rfl, rfl, zero_smul _ _⟩ (Dc_closed (MotionSet K)) pF
        ![bC, tC e0, tC e3] q (fun i j => ?_) (fun s ps => ?_) t
      · convert this using 1
        funext i; rw [mix_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [k, Fin.sum_univ_four, motionV]
        · rw [Fin.cons_succ]; congr 1
          fin_cases i <;> simp [k, q, Fin.sum_univ_four, Fin.sum_univ_three, motionV]
      · fin_cases i <;> fin_cases j <;> simp only [q] <;> first | exact differentiable_id | exact differentiable_const _
      · have m1 := motion_T hT ax K (s • e0) e3 (-s) (by simp [a0, a3]) ps
        have m2 := Tan_cross K F (cross_TT (s • e0) e0)
        have m3 := Tan_cross K F (cross_TT (s • e0) e3)
        refine Dc_gen ⟨_, ps, ?_⟩
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        rw [Fin.cons_succ]
        fin_cases i
        · simp [q, Fin.sum_univ_three, motionV, m1, smul_smul]
          match_scalars
          first | ring1 | (simp only [Complex.coe_algebraMap]; ring1)
        · simp [q, Fin.sum_univ_three, motionV, ← m2]
        · simp [q, Fin.sum_univ_three, motionV, ← m3]
  · let k : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, (t : ℂ), 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    have := Dc_map (X := MotionSet K) (mix (Y.u t) k) ?_ p hp
    · convert this using 1
      funext i; rw [mix_apply]
      fin_cases i <;> simp [k, Fin.sum_univ_four]
    · rintro _ ⟨F, pF, rfl⟩
      have pt : Positive (mv o (gT (t • e3)) F) := space_positive (by simp [b0]) pF
      refine Dc_gen ⟨_, pt, ?_⟩
      have m1 := motion_T hT ax K (t • e3) e0 t (by simp [b0, b3]) pt
      have m2 := Tan_cross K F (cross_TT (t • e3) e0)
      have m3 := Tan_cross K F (cross_TT (t • e3) e3)
      have u (c : Crv) : Y.u t (tan K F c) = Tan K F (gT (t • e3)) c := unit_tan hS ax K pF _ _ (aY t) c
      funext i; rw [mix_apply]
      fin_cases i
      · simp [k, Fin.sum_univ_four, motionV, aY t F pF]
      · simp [k, Fin.sum_univ_four, motionV, m1, u, -Complex.coe_smul]; module
      · simp [k, Fin.sum_univ_four, motionV, ← m2, u]
      · simp [k, Fin.sum_univ_four, motionV, ← m3, u]

example : OrbitSmooth → OrbitTangent → StripDer → StripMem → GraphClosed → MotionFrameExists := motionFrameExists_of

end Recon
