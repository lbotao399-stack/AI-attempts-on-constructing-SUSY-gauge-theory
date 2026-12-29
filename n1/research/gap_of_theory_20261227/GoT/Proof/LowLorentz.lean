import GoT.Compat
import GoT.Lib.Band
import GoT.Lib.Lorentz
import GoT.Stmt.SymbolBound
import GoT.Stmt.LowEnergy
import GoT.Stmt.LowLorentz

/-!
# Lorentz maps and energy bands

A Lorentz map moves the symbol of a smear by the same map on momenta, and on the forward cone the
new energy is at most `c` times the old one, where `Aᴴ A ≤ c`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace ComplexOrder
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.LowLorentz

open PoincareRep

/-- `tr (M P) ≥ 0` for two positive 2 by 2 matrices, in entries. -/
theorem pair_nonneg {m n a b : ℝ} {u z : ℂ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hu : normSq u ≤ m * n) (hz : normSq z ≤ a * b) : 0 ≤ m * a + n * b + 2 * (u * z).re := by
  have h : (2 * (u * z).re) ^ 2 ≤ (m * a + n * b) ^ 2 := by
    have h1 : (u * z).re ^ 2 ≤ normSq u * normSq z := by
      rw [← normSq_mul, normSq_apply]; nlinarith [sq_nonneg (u * z).im]
    have h2 : normSq u * normSq z ≤ (m * n) * (a * b) :=
      mul_le_mul hu hz (normSq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (m * a - n * b)]
  have := abs_le_of_sq_le_sq h (by positivity)
  linarith [(abs_le.mp this).1]

theorem energy_le (A : SL2) (c : ℝ) (h : ((c : ℂ) • (1 : M2) - A.1ᴴ * A.1).PosSemidef) {p : E4}
    (hp : p ∈ forwardCone) : 0 ≤ c ∧ lorentz A p 0 ≤ c * p 0 := by
  obtain ⟨p0, ps⟩ := hp
  set M := (c : ℂ) • (1 : M2) - A.1ᴴ * A.1 with hM
  obtain ⟨e0, e1, e2, e3⟩ := Lorentz.mink_entries p
  have t := Lorentz.lorentz_time A p
  have d0 := h.diag_nonneg (i := 0)
  have d1 := h.diag_nonneg (i := 1)
  have dd := h.det_nonneg
  have H := h.isHermitian.apply 0 1
  rw [Matrix.det_fin_two] at dd
  rw [Complex.le_def] at d0 d1 dd
  have r0 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl (by simpa using d0.2.symm)
  have r1 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl (by simpa using d1.2.symm)
  have hu : normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
    have := dd.1
    rw [r0, r1, ← H] at this
    simp [Complex.mul_re] at this
    rw [normSq_apply, ← H]; simp; nlinarith
  have hs : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by
    simpa [spaceSq, Fin.sum_univ_three] using ps
  have h3 := abs_le.mp (abs_le_of_sq_le_sq (show p 3 ^ 2 ≤ p 0 ^ 2 by nlinarith) p0)
  have k := pair_nonneg (m := (M 0 0).re) (n := (M 1 1).re) (a := p 0 + p 3) (b := p 0 - p 3)
    (u := M 0 1) (z := ⟨p 1, p 2⟩) d0.1 d1.1 (by linarith) (by linarith) hu
    (by rw [normSq_apply]; nlinarith)
  have T : ((2 * (c * p 0) : ℝ) : ℂ) - ((2 * lorentz A p 0 : ℝ) : ℂ) =
      M 0 0 * mink p 0 0 + M 1 1 * mink p 1 1 + (M 0 1 * mink p 1 0 + M 1 0 * mink p 0 1) := by
    rw [t]
    simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, e0, e1]
    push_cast
    simp
    ring
  have T' := congrArg Complex.re T
  rw [e0, e1, e2, e3, r0, r1, ← H] at T'
  rw [← H] at k
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, star_def, conj_re, conj_im] at T' k
  refine ⟨?_, by nlinarith⟩
  have q := d0.1
  simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.one_apply] at q
  simp at q
  nlinarith [sq_nonneg (A.1 0 0).re, sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 1 0).re,
    sq_nonneg (A.1 1 0).im]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

theorem low (sp : U.SpectrumIn forwardCone) (A : SL2) (c : ℝ)
    (h : ((c : ℂ) • (1 : M2) - A.1ᴴ * A.1).PosSemidef) (E : ℝ) (v : H) (hv : v ∈ U.low E) :
    U.lor A v ∈ U.low (c * E) := by
  intro f hf
  let g : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lorentz.lorE A) f
  have gA (x) : g x = f (lorentz A x) := rfl
  obtain ⟨J, J0, hJ⟩ := Lorentz.integral_lin (F := ℂ) (Lorentz.lorE A)
  obtain ⟨K, K0, hK⟩ := Lorentz.integral_lin (F := H) (Lorentz.lorE A)
  have s (p : E4) : symbol g p = J • symbol f (Lorentz.lorE A p) := by
    rw [Lorentz.symbol_eq, Lorentz.symbol_eq, ← hJ]
    simp only [gA, Lorentz.lorE_apply, Lorentz.mdot_lorentz]
  have s' : tsupport (symbol g) ⊆ Lorentz.lorE A ⁻¹' tsupport (symbol f) := by
    have e : symbol g = (fun z : ℂ => J • z) ∘ symbol f ∘ Lorentz.lorE A := funext s
    have t := tsupport_comp_eq_preimage (symbol f) (Lorentz.lorE A).toHomeomorph
    change tsupport (symbol f ∘ Lorentz.lorE A) = Lorentz.lorE A ⁻¹' _ at t
    rw [e, ← t]
    exact closure_mono (Function.support_comp_subset (by simp) _)
  have z := Band.smear_low_eq_zero U Band.isClosed_forwardCone subset_rfl sp hv g
    (Set.disjoint_left.mpr fun p hp hq => by
      obtain ⟨c0, le⟩ := energy_le A c h hq.1
      exact Set.disjoint_left.mp hf (s' hp)
        (le.trans (mul_le_mul_of_nonneg_left hq.2 c0)))
  have k := hK fun x => f x • U.trans x (U.lor A v)
  simp only [Lorentz.lorE_apply, ← U.covariant] at k
  have i := (U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (U.smear_integrable g v)
  change ∫ y, U.lor A (g y • U.trans y v) = U.lor A (Band.smear U g v) at i
  simp only [LinearIsometryEquiv.map_smul, gA] at i
  rw [i, z, map_zero] at k
  exact (smul_eq_zero.mp k.symm).resolve_left K0

end GoT.LowLorentz

theorem GoT.Proof.LowLorentz :
    GoT.Stmt.SymbolBound → GoT.Stmt.LowEnergy → GoT.Stmt.LowLorentz :=
  fun _ _ _ _ _ _ U sp A c h E _ v hv => LowLorentz.low U sp A c h E v hv
