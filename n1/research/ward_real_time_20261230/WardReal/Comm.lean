import WardReal.Reg
import Recon.Proof.NearReal

/-! # The Ward identity between vectors at Euclidean points

The regulated commutator of the smeared current and the field is, up to an error of the order of the regulator, the smeared varied field. The bound comes from
the flux through the sides, which stay spacelike to the field. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Set Function Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge Recon.Pairing
open RealFlux (X3 Pt e4 e4L r3 integral_on)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {κ : ℝ → Test} {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth} {k m : ℕ}

/-- Lattice labels for the fields on the left side. -/
def lef (B : Built S G o M) (V : Fin k → M.T.L) : Fin k → Label := fun j => sec M B.onto (M.T.star (V j.rev))
/-- Lattice labels for the fields on the right side. -/
def rig (B : Built S G o M) (V' : Fin m → M.T.L) : Fin m → Label := fun j => sec M B.onto (V' j)

theorem lab_two (B : Built S G o M) (V : Fin k → M.T.L) (V' : Fin m → M.T.L) (P Q : Label) :
    (fun j => M.read (lb (lef B V) P Q (rig B V') j)) =
      Fin.append (fun j => M.T.star (V j.rev)) (Fin.cons (M.read P) (Fin.cons (M.read Q) V') : Fin (m + 1 + 1) → M.T.L) := by
  rw [read_lb]; simp only [lef, rig, read_sec]; rfl

section elements
variable (B : Built S G o M) (hκ : IsHeat κ) (hA : PointField M.T κ A) (V : Fin k → M.T.L) (V' : Fin m → M.T.L) {z : Fin k → Fin 4 → ℂ}
  {z' : Fin m → Fin 4 → ℂ} (hz : z ∈ tubeP k) (hz' : z' ∈ tubeP m) {R : ℝ} (fit : ∀ σ : ℝ, 0 ≤ σ → Fit R (bra z) (upAll σ z')) {ε : ℝ} (hε : 0 < ε)
  (hR : 3 * ε < R) {P Q : Label} {s : ℂ} (t u : ℝ) (x y : X3)
include B hκ hA hz hz' fit hε hR

theorem elem_before (st : Statistics o Q P s) : ⟪(A k V z : M.T.H), (A (m + 1 + 1) (Fin.cons (M.read P) (Fin.cons (M.read Q) V'))
      (PairB.two ε (upAll ε z') (e4 (t, x)) (e4 (u, y))) : M.T.H)⟫_ℂ =
    two (M.W _) (lef B V) P Q (rig B V') s (bra z) (upAll (3 * ε) z') (t + ε * I) (u + 2 * ε * I) x y := by
  rw [pair_value B hκ hA V _ hz (PairB.two_mem hε (up_mem hz' hε.le) _ _) (lb (lef B V) P Q (rig B V')) (lab_two B V V' P Q), reg_before,
    two_before (fit _ (by positivity)) (sign_sq st) (by simp; linarith) (by simp; linarith) (by simp; linarith)]

theorem elem_after : s * ⟪(A k V z : M.T.H), (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read P) V'))
      (upAll ε (PairB.two ε z' (e4 (u, y)) (e4 (t, x)))) : M.T.H)⟫_ℂ =
    two (M.W _) (lef B V) P Q (rig B V') s (bra z) (upAll (3 * ε) z') (t + 3 * ε * I) (u + 2 * ε * I) x y := by
  rw [pair_value B hκ hA V _ hz (up_mem (PairB.two_mem hε hz' _ _) hε.le) (lb (lef B V) Q P (rig B V')) (lab_two B V V' Q P), reg_after,
    two_after (fit _ (by positivity)) (by simp; linarith) (by simp; linarith) (by simp; linarith)]

omit fit hR in
theorem elem_one (Q' : Label) : ⟪(A k V z : M.T.H), (A (m + 1) (Fin.cons (M.read Q') V')
      (Fin.cons (Recon.up (2 * ε) (e4 (u, y))) (upAll (2 * ε) (upAll ε z'))) : M.T.H)⟫_ℂ =
    one (M.W _) (lef B V) Q' (rig B V') (bra z) (upAll (3 * ε) z') (u + 2 * ε * I) y := by
  rw [pair_value B hκ hA V _ hz (step_mem (up_mem hz' hε.le) _ (by positivity)) (Fin.append (lef B V) (Fin.cons Q' (rig B V'))) ?_, reg_one]
  · rfl
  · funext l
    refine Fin.addCases (fun l => ?_) (fun l => Fin.cases ?_ (fun l => ?_) l) l <;> simp [lef, rig, read_sec]

end elements

/-- **The commutator between two vectors at Euclidean points.** -/
theorem element (ax : Axioms S G o) (B : Built S G o M) (hκ : IsHeat κ) (hA : PointField M.T κ A) {P : Fin 4 → Label} {Q Q' : Label} {s : ℂ}
    (oP : ∀ μ, M.T.par (M.read (P μ)) = -M.read (P μ)) (dP : ∑ μ, M.T.der μ (M.read (P μ)) = 0) {om : Word M.T.L → ℂ} {δ : Module.End ℂ M.T.L}
    (rep : Rep (kernelOf G M B.onto) om) (w : Ward M.T om (fun μ => M.read (P μ)) δ) (hQ : Homg M.T (M.read Q)) (hQ' : M.read Q' = δ (M.read Q))
    (st : ∀ μ, Statistics o Q (P μ) s) (V : Fin k → M.T.L) (V' : Fin m → M.T.L) {x : Fin k → E4} (hx : x ∈ later k) {x' : Fin m → E4} (hx' : x' ∈ later m)
    {f h : Test} {ρ τ r : ℝ} (hh : InDiamond ρ h) (ch : HasCompactSupport h) (hr : 2 * ρ + τ < r) (hf : ChargeProfile τ r f) :
    ⟪(A k V (euclid x) : M.T.H), (M.T.field (M.read (P 0)) f (M.T.field (M.read Q) h (A m V' (euclid x'))) : M.T.H)⟫_ℂ -
      s * ⟪(A k V (euclid x) : M.T.H), (M.T.field (M.read Q) h (M.T.field (M.read (P 0)) f (A m V' (euclid x'))) : M.T.H)⟫_ℂ =
    ⟪(A k V (euclid x) : M.T.H), (M.T.field (M.read Q') h (A m V' (euclid x')) : M.T.H)⟫_ℂ := by
  have hT : Core M.T := WedgeT.core B.fields B.relativity.spectrum
  have hz := euclid_memP hx
  have hz' := euclid_memP hx'
  have cf : HasCompactSupport f := hf.1
  set z := euclid x with hzd
  set z' := euclid x' with hzd'
  set u : M.T.H := (A k V z : M.T.H) with hu
  obtain ⟨R, R0, fit⟩ := exists_fit hz hz'
  obtain ⟨η, χ, sp, cη, out, oη, hχ, cχ, χ1⟩ := profile_split hf
  obtain ⟨cS, S0, near⟩ := profile_shell cχ χ1
  obtain ⟨C, hC⟩ := sid_bound (La := lef B V) (Lb := rig B V') ax B st R0 fit hχ cS hr fun x hx => hx.2
  have l1 := lim_before hT hκ hA V' hz' (M.read (P 0)) (M.read Q) cf ch u
  have l2 := lim_after hT hκ hA V' hz' (M.read (P 0)) (M.read Q) cf ch u
  have l3 := lim_one hT hκ hA V' hz' (M.read Q') ch u
  have lim := (l1.sub (l2.const_mul s)).sub l3
  suffices h0 : Tendsto (fun ε : ℝ => (∫ x : E4, ∫ y : E4, f x * h y * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read (P 0)) (Fin.cons (M.read Q) V'))
        (PairB.two ε (upAll ε z') x y) : M.T.H)⟫_ℂ) -
      s * (∫ y : E4, ∫ x : E4, h y * f x * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V')) (upAll ε (PairB.two ε z' y x)) : M.T.H)⟫_ℂ) -
      ∫ y : E4, h y * ⟪u, (A (m + 1) (Fin.cons (M.read Q') V') (Fin.cons (Recon.up (2 * ε) y) (upAll (2 * ε) (upAll ε z'))) : M.T.H)⟫_ℂ) (𝓝[>] 0) (𝓝 0) from
    sub_eq_zero.1 (tendsto_nhds_unique lim h0)
  have small : Tendsto (fun ε : ℝ => (∫ y, ‖h y‖) * ((∫ t, ‖η t‖) * (2 * |C| * ε))) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun ε : ℝ => (∫ y, ‖h y‖) * ((∫ t, ‖η t‖) * (2 * |C| * ε)) := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine squeeze_zero_norm' ?_ small
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R / 6 := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 3 := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with ε e1 e2 hε
  have hε : 0 < ε := hε
  have hR : 3 * ε < R := by linarith
  have pull : s * (∫ y : E4, ∫ x : E4, h y * f x * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V'))
        (upAll ε (PairB.two ε z' y x)) : M.T.H)⟫_ℂ) =
      ∫ y : E4, ∫ x : E4, h y * f x * (s * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V')) (upAll ε (PairB.two ε z' y x)) : M.T.H)⟫_ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [pull]
  refine smear_close cf ch sp cη out oη
    (Φ₁ := fun X Y => ⟪u, (A (m + 1 + 1) (Fin.cons (M.read (P 0)) (Fin.cons (M.read Q) V')) (PairB.two ε (upAll ε z') X Y) : M.T.H)⟫_ℂ)
    (Φ₂ := fun X Y => s * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V')) (upAll ε (PairB.two ε z' Y X)) : M.T.H)⟫_ℂ)
    (Ψ := fun Y => ⟪u, (A (m + 1) (Fin.cons (M.read Q') V') (Fin.cons (Recon.up (2 * ε) Y) (upAll (2 * ε) (upAll ε z'))) : M.T.H)⟫_ℂ) ?_ ?_ ?_ ?_
  · exact continuous_const.inner ((hA.cont _ _).comp_continuous (PairB.two_cont ε _) fun q => PairB.two_mem hε (up_mem hz' hε.le) q.1 q.2)
  · refine continuous_const.mul (continuous_const.inner ((hA.cont _ _).comp_continuous (f := fun q : E4 × E4 => upAll ε (PairB.two ε z' q.2 q.1)) ?_ fun q =>
      up_mem (PairB.two_mem hε hz' q.2 q.1) hε.le))
    exact (upAll_diff ε).continuous.comp ((PairB.two_cont ε z').comp continuous_swap)
  · exact continuous_const.inner ((hA.cont _ _).comp_continuous (one_cont (2 * ε) _) fun y => step_mem (up_mem hz' hε.le) y (by positivity))
  -- the estimate at one point
  intro Y hY t ht
  obtain ⟨⟨u0, ys⟩, rfl⟩ := e4L.surjective Y
  have dm : |u0| + r3 ys < ρ := hh _ hY
  have r0 := RealFlux.r3_nonneg ys
  have a0 := abs_nonneg u0
  have τ0 := (abs_nonneg t).trans ht
  -- the hypotheses about the charge
  have ea : bra z = euclid _ := bra_euclid x
  have eb : upAll (3 * ε) z' = euclid _ := Recon.Near.upAll_euclid (3 * ε) x'
  have fit' := fit (3 * ε) (by positivity)
  rw [ea, eb] at fit'
  have chr := charge_of (La := lef B V) (Lb := rig B V') (y := ys) (N := r - ρ) ax B oP dP rep w hQ hQ' st fit' hχ cχ cS S0 (near ys (by linarith)) fun x hx => by
    have := r3_dist x ys
    have : r ≤ r3 x := hx.2
    linarith
  rw [← ea, ← eb] at chr
  have dt : |t - u0| < r - ρ := by have := abs_sub t u0; linarith
  have im1 : ((u0 : ℂ) + 2 * ε * I).im = 2 * ε := by simp
  have key := jmp_bound (ζ := (u0 : ℂ) + 2 * ε * I) (t := t - u0) (e := ε) (C := |C|) chr dt (by rw [im1, abs_of_pos (by positivity)]; linarith)
    (fun q hq => ?_) (a := ε) ⟨hε, le_rfl⟩
  · -- the bound applies to the three integrals
    have v1 : (u0 : ℂ) + 2 * ε * I + (t - u0 : ℝ) - ε * I = t + ε * I := by push_cast; ring
    have v2 : (u0 : ℂ) + 2 * ε * I + (t - u0 : ℝ) + ε * I = t + 3 * ε * I := by push_cast; ring
    rw [jmp, v1, v2] at key
    have c1 : ∫ x, χ x * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read (P 0)) (Fin.cons (M.read Q) V')) (PairB.two ε (upAll ε z') (e4 (t, x)) (e4 (u0, ys))) : M.T.H)⟫_ℂ =
        chg (M.W _) (lef B V) P Q (rig B V') s (bra z) (upAll (3 * ε) z') χ (t + ε * I) (u0 + 2 * ε * I) ys := by
      rw [chg, wt, integral_on fun x hx => by rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hu, elem_before B hκ hA V V' hz hz' fit hε hR _ _ _ _ (st 0), mul_comm]
    have c2 : ∫ x, χ x * (s * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V')) (upAll ε (PairB.two ε z' (e4 (u0, ys)) (e4 (t, x)))) : M.T.H)⟫_ℂ) =
        chg (M.W _) (lef B V) P Q (rig B V') s (bra z) (upAll (3 * ε) z') χ (t + 3 * ε * I) (u0 + 2 * ε * I) ys := by
      rw [chg, wt, integral_on fun x hx => by rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hu, elem_after B hκ hA V V' hz hz' fit hε hR, mul_comm]
    have c3 := elem_one B hκ hA V V' hz hz' hε u0 ys Q'
    show ‖(∫ x, χ x * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read (P 0)) (Fin.cons (M.read Q) V')) (PairB.two ε (upAll ε z') (e4 (t, x)) (e4 (u0, ys))) : M.T.H)⟫_ℂ) -
      (∫ x, χ x * (s * ⟪u, (A (m + 1 + 1) (Fin.cons (M.read Q) (Fin.cons (M.read (P 0)) V')) (upAll ε (PairB.two ε z' (e4 (u0, ys)) (e4 (t, x)))) : M.T.H)⟫_ℂ)) -
      ⟪u, (A (m + 1) (Fin.cons (M.read Q') V') (Fin.cons (Recon.up (2 * ε) (e4 (u0, ys))) (upAll (2 * ε) (upAll ε z'))) : M.T.H)⟫_ℂ‖ ≤ 2 * |C| * ε
    rw [c1, c2, hu, c3]
    exact key
  · -- the flux through the sides
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    refine (hC _ _ ys (3 * ε) ?_ ?_ ?_ ?_ (by linarith) (by positivity) (by linarith)).trans (le_abs_self C)
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [im1]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · have : ((u0 : ℂ) + 2 * ε * I + (t - u0 : ℝ) + q * I).re = t := by simp
      rw [this]; exact ht
    · have : ((u0 : ℂ) + 2 * ε * I).re = u0 := by simp
      rw [this]; linarith

end WardReal
