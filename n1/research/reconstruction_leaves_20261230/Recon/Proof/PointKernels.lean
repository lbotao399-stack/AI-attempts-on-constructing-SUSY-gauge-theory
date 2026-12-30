import Recon.Compose.Kernels
import Recon.Proof.Tools
import Recon.Proof.Cutoff
import Recon.Proof.ConeDecay
import Recon.Proof.ExpFactor
import Recon.Proof.ExpFamily
import Recon.Proof.Transform

/-! # The node `PointKernels`

`R k z y = ∏ j, K (z_j - z_{j-1}) (y_j - y_{j-1})` with `z_{-1} = y_{-1} = 0`, where `K ζ` is the one-point function with the symbol
`β(p) e^{i⟨p,ζ⟩}`. The product form is an identity of functions. Together with `K (ζ + a) y = K ζ (y - a)` it gives the two algebraic clauses. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology GoT.FourierTransform
open MeasureTheory Filter Complex GoT LatticeGap

namespace Recon.PointK

/-- The complex vectors with imaginary part in the open forward cone. -/
def Cone : Set (Fin 4 → ℂ) := {ζ | 0 < (ζ 0).im ∧ ∑ s : Fin 3, (ζ s.succ).im ^ 2 < (ζ 0).im ^ 2}

/-- The exponent for one momentum. -/
def ph (ζ : Fin 4 → ℂ) (p : E4) : ℂ := I * ((p 0 : ℂ) * ζ 0 - ∑ s : Fin 3, (p s.succ : ℂ) * ζ s.succ)

/-- The family with zero in front. -/
def lead {M : Type} [Zero M] {k : ℕ} (z : Fin k → M) : Fin (k + 1) → M := Fin.cons 0 z

/-- The steps from one point to the next, the first one from zero. -/
def gap {M : Type} [AddGroup M] {k : ℕ} (z : Fin k → M) (j : Fin k) : M := lead z j.succ - lead z j.castSucc

theorem gap_zero {M : Type} [AddGroup M] {k : ℕ} (z : Fin (k + 1) → M) : gap z 0 = z 0 := sub_zero (z 0)

theorem gap_succ {M : Type} [AddGroup M] {k : ℕ} (z : Fin (k + 1) → M) (j : Fin k) : gap z j.succ = z j.succ - z j.castSucc := rfl

theorem gap_mem {k : ℕ} {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) (j : Fin k) : gap z j ∈ Cone := hz j.castSucc j.succ (by simp)

theorem phase_lead {k : ℕ} (z : Fin k → Fin 4 → ℂ) (p : Fin k → E4) : phase (lead z) p = ∑ j, ph (gap z j) (p j) := phase_sum _ _

/-- One point in the cone is a point of the tube. -/
theorem single_mem {ζ : Fin 4 → ℂ} (h : ζ ∈ Cone) : (fun _ : Fin 1 => ζ) ∈ tubeP 1 := by
  intro i j ij
  have hi : i = 0 := Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega)
  have hj : j = 1 := Fin.ext (by subst hi; simpa using ij.symm)
  subst hi hj
  simpa [Fin.cons_one] using h

/-- The change of variables from the points to their steps. -/
theorem exists_steps (k : ℕ) : ∃ D : 𝓢(Fin k → E4, ℂ) →L[ℂ] 𝓢(Fin k → E4, ℂ), ∀ P y, D P y = P (gap y) := by
  let c : Fin (k + 1) → ((Fin k → E4) →L[ℝ] E4) := Fin.cons 0 fun j => .proj j
  have hc (i : Fin (k + 1)) (y : Fin k → E4) : c i y = lead y i := by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  let L : (Fin k → E4) →L[ℝ] (Fin k → E4) := ContinuousLinearMap.pi fun j => c j.succ - c j.castSucc
  have hL (y : Fin k → E4) : L y = gap y := funext fun j => by
    change c j.succ y - c j.castSucc y = _
    rw [hc, hc]; rfl
  have inj : ∀ y, L y = 0 → y = 0 := fun y hy => by
    have z (i : Fin (k + 1)) : lead y i = 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => exact (sub_eq_zero.mp (congrFun ((hL y).symm.trans hy) j)).trans ih
    exact funext fun j => z j.succ
  obtain ⟨K, -, hK⟩ := (L : (Fin k → E4) →ₗ[ℝ] (Fin k → E4)).exists_antilipschitzWith (LinearMap.ker_eq_bot'.mpr inj)
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ L.hasTemperateGrowth hK, fun P y => congrArg P (hL y)⟩

/-- Zero in front, as a linear map. -/
def leadL (k : ℕ) : (Fin k → Fin 4 → ℂ) →L[ℂ] (Fin (k + 1) → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi (Fin.cons 0 fun j => .proj j)

theorem leadL_apply {k : ℕ} (z : Fin k → Fin 4 → ℂ) : leadL k z = lead z := funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The kernels as products of one-point functions. -/
theorem exists_product : ∃ β : E4 → ℂ, (∀ p ∈ forwardCone, β p = 1) ∧ ∃ K : (Fin 4 → ℂ) → Test,
    (∀ ζ ∈ Cone, ∀ p, PoincareRep.symbol (K ζ) p = β p * cexp (ph ζ p)) ∧ ∀ k, ∃ R : (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ),
      ContinuousOn R (tubeP k) ∧ (∀ w : 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => w (R z)) (tubeP k)) ∧
      ∀ z ∈ tubeP k, ∀ y, R z y = ∏ j, K (gap z j) (gap y j) := by
  obtain ⟨β, β1, βt, C, βC⟩ := cutoff
  have dec (n : ℕ) (z) (hz : z ∈ tubeP n) : phaseL (leadL n z) ∈ Decaying fun p : Fin n → E4 => ∏ j, β (p j) := by
    obtain ⟨c, c0, C', h⟩ := coneDecay n C (leadL n z) (by rw [leadL_apply]; exact hz)
    exact ⟨c, c0, C', fun p hp => h p fun j => βC _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j))⟩
  have B (n : ℕ) := expFamily_of expFactor (Fin n → E4) (fun p => ∏ j, β (p j)) (βt n)
  have one (ζ : Fin 4 → ℂ) (h : ζ ∈ Cone) : ∃ s : Test, ∀ p, s p = β p * cexp (ph ζ p) := by
    obtain ⟨E, e, -, -⟩ := B 1
    let ι : E4 ≃L[ℝ] (Fin 1 → E4) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ E4).symm
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ι (E (phaseL (leadL 1 fun _ => ζ))), fun p => ?_⟩
    change E (phaseL (leadL 1 fun _ => ζ)) (fun _ => p) = _
    rw [e _ (dec 1 _ (single_mem h)), phaseL_apply, leadL_apply, phase_lead]
    simp [gap_zero]
  choose! s hs using one
  refine ⟨β, β1, fun ζ => Band.ofSym (s ζ), fun ζ h p => by rw [← Band.coe_sym, Band.sym_ofSym]; exact hs ζ h p, fun n => ?_⟩
  obtain ⟨E, e, cE, dE⟩ := B n
  obtain ⟨F, hF⟩ := transform n
  obtain ⟨D, hD⟩ := exists_steps n
  have dl : Differentiable ℂ fun z => phaseL (leadL n z) := (phase_diff n).comp (leadL n).differentiable
  refine ⟨fun z => D (F (E (phaseL (leadL n z)))), ?_, fun w => ?_, fun z hz y => ?_⟩
  · exact (D.comp F).continuous.comp_continuousOn (cE.comp dl.continuous.continuousOn (dec n))
  · exact (dE (w.comp (D.comp F))).comp dl.differentiableOn (dec n)
  · change D (F (E (phaseL (leadL n z)))) y = _
    rw [hD, hF (fun j => s (gap z j)) _ fun p => ?_]
    rw [e _ (dec n z hz), phaseL_apply, leadL_apply, phase_lead, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (hs _ (gap_mem hz j) _).symm

/-- A real translation of the complex point is a translation of the one-point function. -/
theorem shift {β : E4 → ℂ} {K : (Fin 4 → ℂ) → Test} (hK : ∀ ζ ∈ Cone, ∀ p, PoincareRep.symbol (K ζ) p = β p * cexp (ph ζ p))
    {ζ ζ' : Fin 4 → ℂ} (h : ζ ∈ Cone) (a : E4) (e : ∀ μ, ζ' μ = ζ μ + a μ) (y : E4) : K ζ' y = K ζ (y - a) := by
  have h' : ζ' ∈ Cone := by simpa [Cone, e] using h
  have : K ζ' = SchwartzMap.compSubConstCLM ℂ a (K ζ) := by
    rw [← Band.ofSym_sym (K ζ'), ← Band.ofSym_sym (SchwartzMap.compSubConstCLM ℂ a (K ζ))]
    congr 1; ext p
    rw [Band.coe_sym, Band.coe_sym, symbol_tr, hK ζ h, hK ζ' h', mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [ph, e, Fin.sum_univ_three]; push_cast; ring
  rw [this, SchwartzMap.compSubConstCLM_apply]

end Recon.PointK

namespace Recon
open PointK

/-- **The node `PointKernels`.** -/
theorem pointKernels : PointKernels := by
  obtain ⟨β, β1, K, hK, h⟩ := exists_product
  choose R cR dR pR using h
  have up_mem {σ : ℝ} (h : 0 < σ) : up σ 0 ∈ Cone := by simp [Cone, up, Fin.succ_ne_zero, h, pow_pos h 2]
  refine ⟨fun σ => K (up σ 0), ⟨β, β1, fun ε h p => ?_⟩, R, fun z y => ?_, fun k => ⟨cR k, dR k⟩, fun k a z hz => ?_, fun k σ h z hz x y => ?_⟩
  · rw [hK _ (up_mem h)]
    congr 2
    simp only [ph, up, Fin.succ_ne_zero, if_true, if_false, Fin.sum_univ_three, PiLp.zero_apply]
    push_cast
    linear_combination (p 0 * ε : ℂ) * I_sq
  · rw [pR 0 z (fun i j ij => absurd ij (by have := i.2; have := j.2; omega))]; rfl
  · have hz' : (fun j μ => z j μ + a μ) ∈ tubeP k := by
      intro i j ij
      have := hz i j ij
      revert this ij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
    ext y
    rw [pR k _ hz', SchwartzMap.compSubConstCLM_apply, pR k z hz]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases k with
    | zero => exact j.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [gap_zero]
        exact shift hK (by simpa only [gap_zero] using gap_mem hz 0) a (fun _ => rfl) _
      · simp only [gap_succ, Pi.sub_apply, sub_sub_sub_cancel_right]
        congr 2; funext μ; simp
  · rw [pR _ _ (step_mem hz x h), Fin.prod_univ_succ, pR k z hz]
    congr 1
    · simp only [gap_zero, Fin.cons_zero]
      exact shift hK (up_mem h) x (fun μ => by simp [up, add_comm]) _
    refine Finset.prod_congr rfl fun j _ => ?_
    cases k with
    | zero => exact j.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [gap_zero, gap_succ, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
        rw [shift hK (by simpa only [gap_zero] using gap_mem hz 0) (-x) (fun μ => by simp [up, upAll]; ring)]
        congr 1; abel
      · simp only [gap_succ, Fin.cons_succ, ← Fin.succ_castSucc, sub_sub_sub_cancel_right]
        congr 2; funext μ; simp [upAll]

example : PointKernels := pointKernels

end Recon
