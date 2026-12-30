import Recon.Proof.FrameCurves

/-! # The node `SpinFrameExists`

The frame is the closed span of `(cls F, ∂ε cls (r_ε F), -i ∂ε cls (C_ε F), -i ∂ε cls (E_ε F))` for the positive words `F`, where `r` is the rotation
about the second axis and `C`, `E` are the rotations in the planes `(x₀, x₃)` and `(x₀, x₁)`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon
namespace Fr

open Poin Rig Near

variable {S : Schwinger} {G : Points} {o : Ops}

/-- The generator of a word. -/
def spinV (K : Space S o) (F : Wd) : Fin 4 → K.H := ![K.cls F, tan K F rC, -I • tan K F bC, -I • tan K F eC]

def SpinSet (K : Space S o) : Set (Fin 4 → K.H) := {p | ∃ F, Positive F ∧ p = spinV K F}

/-- The generators with the turned words written out; `spinGen_eq`: this is the same set. -/
def SpinGen (K : Space S o) : Set (Fin 4 → K.H) :=
  {p | ∃ (F : Wd) (Fr Fb Fx : ℝ → Wd), Positive F ∧ (∀ t : ℝ, Turned o (rr t) (cj (rr t)) F (Fr t)) ∧
    (∀ t : ℝ, Turned o (BoostFam.M 2 (t * I)) (BoostFam.N 2 (t * I)) F (Fb t)) ∧
    (∀ t : ℝ, Turned o (BoostFam.M 0 (t * I)) (BoostFam.N 0 (t * I)) F (Fx t)) ∧
    p = ![K.cls F, deriv (fun t => K.cls (Fr t)) 0, -I • deriv (fun t => K.cls (Fb t)) 0, -I • deriv (fun t => K.cls (Fx t)) 0]}

theorem spinGen_eq (K : Space S o) : SpinGen K = SpinSet K := by
  ext p
  constructor
  · rintro ⟨F, Fr, Fb, Fx, pF, h1, h2, h3, rfl⟩
    obtain rfl : (fun t => mv o (rC.m t) F) = Fr := funext fun t => mv_eq _ (Rig.of_turned (h1 t))
    obtain rfl : (fun t => mv o (bC.m t) F) = Fb := funext fun t => mv_eq _ (Rig.of_turned (h2 t))
    obtain rfl : (fun t => mv o (eC.m t) F) = Fx := funext fun t => mv_eq _ (Rig.of_turned (h3 t))
    exact ⟨F, pF, rfl⟩
  · rintro ⟨F, pF, rfl⟩
    exact ⟨F, fun t => mv o (rC.m t) F, fun t => mv o (bC.m t) F, fun t => mv o (eC.m t) F, pF, fun t => Rig.to_turned (mv_spec (rC.m t) F),
      fun t => Rig.to_turned (mv_spec (bC.m t) F), fun t => Rig.to_turned (mv_spec (eC.m t) F), rfl⟩

theorem Ct_comm (s t : ℝ) : Ct s * Ct t = Ct t * Ct s ∧ Ct' s * Ct' t = Ct' t * Ct' s := by
  constructor <;> refine Subtype.ext ?_ <;> rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] <;>
    simp only [(Ct_val _).1, (Ct_val _).2, Matrix.mul_fin_two] <;> simp [mul_comm]

section
variable (hT : OrbitTangent) (ax : Axioms S G o) (K : Space S o) {F : Wd} (t : ℝ)
include hT ax

/-- The tangent vectors of a word turned about the second axis. -/
theorem spin_R (pF : Positive (mv o (gR t) F)) : tan K (mv o (gR t) F) rC = Tan K F (gR t) rC ∧
    tan K (mv o (gR t) F) bC = (Real.cos t : ℂ) • Tan K F (gR t) bC + (-(Real.sin t : ℂ)) • Tan K F (gR t) eC ∧
    tan K (mv o (gR t) F) eC = (Real.cos t : ℂ) • Tan K F (gR t) eC + (Real.sin t : ℂ) • Tan K F (gR t) bC := by
  obtain ⟨h, hc, hs⟩ := half_angle t
  refine ⟨(Tan_cross K F (g := gR t) (c := rC) (d := rC) fun s => ⟨?_, ?_, ?_⟩).symm, ?_, ?_⟩
  · change rr s * rr t = rr t * rr s
    rw [← rr_add, ← rr_add, add_comm]
  · change cj (rr s) * cj (rr t) = cj (rr t) * cj (rr s)
    rw [cj_rr, cj_rr, ← rr_add, ← rr_add, add_comm]
  · simp [rC, gR, euc_zero]
  · have k : d3 * (rr t).1 = (Real.cos t : ℂ) • ((rr t).1 * d3) + ((-Real.sin t : ℝ) : ℂ) • ((rr t).1 * d1) := by
      rw [Complex.ofReal_neg, hc, hs]; exact rel_r3 h
    rw [← Complex.ofReal_neg]
    exact turn_tan hT ax K rfl pF bC bC eC (fun _ => rfl) (fun _ => rfl) rfl _ _ k
      (by change d3 * (cj (rr t)).1 = _; rw [cj_rr]; simpa [gR, cj_rr] using k)
  · have k : d1 * (rr t).1 = (Real.cos t : ℂ) • ((rr t).1 * d1) + (Real.sin t : ℂ) • ((rr t).1 * d3) := by
      rw [hc, hs]; exact rel_r1 h
    exact turn_tan hT ax K rfl pF eC eC bC (fun _ => rfl) (fun _ => rfl) rfl _ _ k
      (by change d1 * (cj (rr t)).1 = _; rw [cj_rr]; simpa [gR, cj_rr] using k)

/-- The tangent vectors of a word turned in the plane `(x₀, x₃)`. -/
theorem spin_B (pF : Positive (mv o (gB t) F)) : tan K (mv o (gB t) F) bC = Tan K F (gB t) bC ∧
    tan K (mv o (gB t) F) rC = (Real.cos t : ℂ) • Tan K F (gB t) rC + (Real.sin t : ℂ) • Tan K F (gB t) eC ∧
    tan K (mv o (gB t) F) eC = (Real.cos t : ℂ) • Tan K F (gB t) eC + (-(Real.sin t : ℂ)) • Tan K F (gB t) rC := by
  obtain ⟨h, hc, hs⟩ := half_angle t
  refine ⟨(Tan_cross K F (g := gB t) (c := bC) (d := bC) fun s => ⟨(Ct_comm s t).1, (Ct_comm s t).2, ?_⟩).symm, ?_, ?_⟩
  · simp [bC, gB, euc_zero]
  · refine turn_tan hT ax K rfl pF rC rC eC (fun _ => rfl) (fun _ => rfl) rfl _ _ ?_ ?_
    · change dR * (Ct t).1 = _ • ((Ct t).1 * dR) + _ • ((Ct t).1 * d1)
      rw [(Ct_val t).1, hc, hs]; exact rel_br h
    · change dR * (Ct' t).1 = _ • ((Ct' t).1 * dR) + _ • ((Ct' t).1 * d1)
      rw [(Ct_val t).2, hc, hs]; exact rel_br h
  · rw [← Complex.ofReal_neg]
    refine turn_tan hT ax K rfl pF eC eC rC (fun _ => rfl) (fun _ => rfl) rfl _ _ ?_ ?_
    · change d1 * (Ct t).1 = _ • ((Ct t).1 * d1) + _ • ((Ct t).1 * dR)
      rw [(Ct_val t).1, Complex.ofReal_neg, hc, hs]; exact rel_b1 h
    · change d1 * (Ct' t).1 = _ • ((Ct' t).1 * d1) + _ • ((Ct' t).1 * dR)
      rw [(Ct_val t).2, Complex.ofReal_neg, hc, hs]; exact rel_b1 h

end

theorem cos_im (s : ℝ) : Complex.cosh (s * I) = (Real.cos s : ℂ) ∧ Complex.sinh (s * I) = (Real.sin s : ℂ) * I := by
  rw [Complex.cosh_mul_I, Complex.sinh_mul_I]; push_cast; exact ⟨rfl, rfl⟩

end Fr

open Fr Poin

/-- **The node `SpinFrameExists`, from its tools.** -/
theorem spinFrameExists_of (hS : OrbitSmooth) (hT : OrbitTangent) (hD : StripDer) (hM : StripMem) (hG : GraphClosed) : SpinFrameExists := by
  intro S G o ax K P R hR
  have aR (t : ℝ) (F : Wd) (pF : Positive F) : R.u t (K.cls F) = K.cls (mv o (gR t) F) := by
    rw [hR]; exact P.rot _ _ _ (rr_unitary t) pF (Rig.to_turned (mv_spec (gR t) F))
  have pR (t : ℝ) {F : Wd} (pF : Positive F) : Positive (mv o (gR t) F) := turned_positive (rr_unitary t) (Rig.to_turned (mv_spec (gR t) F)) pF
  refine ⟨Dc (SpinSet K), Dc_closed _, first_dense K fun F pF => ⟨_, ⟨F, pF, rfl⟩, rfl⟩, Dc_der hG R 1 ?_, Dc_der hG P.B 2 ?_,
    fun p hp t => ?_, fun p hp t => ?_⟩
  · rintro _ ⟨F, pF, rfl⟩
    exact (tan_der hS ax K pF rC).2.congr_of_eventuallyEq (.of_forall fun t => aR t F pF)
  · rintro _ ⟨F, pF, rfl⟩
    exact str_der hS ax (strB hD ax K P) bC (fun _ => rfl) pF
  · let k : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, Complex.cos t, -Complex.sin t], ![0, 0, Complex.sin t, Complex.cos t]]
    have := Dc_map (X := SpinSet K) (mix (R.u t) k) ?_ p hp
    · convert this using 1
      funext i; rw [mix_apply]
      fin_cases i <;> simp [k, Fin.sum_univ_four, sub_eq_add_neg, add_comm]
    · rintro _ ⟨F, pF, rfl⟩
      refine Dc_gen ⟨mv o (gR t) F, pR t pF, ?_⟩
      obtain ⟨e1, e2, e3⟩ := spin_R hT ax K t (pR t pF)
      have u (c : Crv) : R.u t (tan K F c) = Tan K F (gR t) c := unit_tan hS ax K pF _ _ (aR t) c
      funext i; rw [mix_apply]
      fin_cases i
      · simp [k, Fin.sum_univ_four, spinV, aR t F pF]
      · simp [k, Fin.sum_univ_four, spinV, e1, u]
      · simp [k, Fin.sum_univ_four, spinV, e2, u]; module
      · simp [k, Fin.sum_univ_four, spinV, e3, u]; module
  · let k : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, Complex.cosh t, 0, Complex.sinh t], ![0, 0, 1, 0], ![0, Complex.sinh t, 0, Complex.cosh t]]
    have := Dc_map (X := SpinSet K) (mix (P.B.u t) k) ?_ p hp
    · convert this using 1
      funext i; rw [mix_apply]
      fin_cases i <;> simp [k, Fin.sum_univ_four, add_comm]
    · rintro _ ⟨F, pF, rfl⟩
      let q : Fin 3 → Fin 3 → ℂ → ℂ := ![![Complex.cosh, fun _ => 0, fun z => -I * Complex.sinh z], ![fun _ => 0, fun _ => -I, fun _ => 0],
        ![Complex.sinh, fun _ => 0, fun z => -I * Complex.cosh z]]
      have := str_mem hM (strB hD ax K P) ⟨Ct_zero.1, Ct_zero.2, rfl⟩ (Dc_closed (SpinSet K)) pF ![rC, bC, eC] q (fun i j => ?_) (fun s ps => ?_) t
      · convert this using 1
        funext i; rw [mix_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [k, Fin.sum_univ_four, spinV]
        · rw [Fin.cons_succ]; congr 1
          fin_cases i <;> simp [k, q, Fin.sum_univ_four, Fin.sum_univ_three, spinV] <;> module
      · have c1 := Complex.differentiable_cosh
        have c2 := Complex.differentiable_sinh
        fin_cases i <;> fin_cases j <;> simp only [q] <;>
          first | exact c1 | exact c2 | exact differentiable_const _ | exact c1.const_mul _ | exact c2.const_mul _
      · obtain ⟨e1, e2, e3⟩ := spin_B hT ax K s ps
        obtain ⟨h1, h2⟩ := cos_im s
        refine Dc_gen ⟨_, ps, ?_⟩
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        rw [Fin.cons_succ]
        fin_cases i
        · simp [q, Fin.sum_univ_three, spinV, e2, h1, h2, -Complex.ofReal_cos, -Complex.ofReal_sin, smul_smul]
          match_scalars
          simp only [Complex.coe_algebraMap, Complex.ofReal_cos, Complex.ofReal_sin]
          linear_combination (-Complex.sin s) * I_sq
        · simp [q, Fin.sum_univ_three, spinV, e1]
        · simp [q, Fin.sum_univ_three, spinV, e3, h1, h2, -Complex.ofReal_cos, -Complex.ofReal_sin, smul_smul]
          match_scalars <;> simp only [Complex.coe_algebraMap, Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

example : OrbitSmooth → OrbitTangent → StripDer → StripMem → GraphClosed → SpinFrameExists := spinFrameExists_of

end Recon
