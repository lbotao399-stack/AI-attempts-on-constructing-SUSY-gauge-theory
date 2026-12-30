import Recon.Proof.Tools
import Recon.Proof.InsertionTools

/-! # The node `PointChain`

Induction on the number of fields, for every vector `u` on the left. `PointField.step` integrates the first point; the operator `e^{-εH} φ(h)` that it
gives moves to `u`, so no operator has to commute with an integral. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon

/-- The real points `x j`, moved by `iε (j + 1)` in time. -/
def pts (ε : ℝ) {k : ℕ} (x : Fin k → E4) : Fin k → Fin 4 → ℂ :=
  fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * (j.val + 1) : ℝ) * I else 0

theorem pts_cons (ε : ℝ) {k : ℕ} (a : E4) (y : Fin k → E4) :
    pts ε (Fin.cons a y : Fin (k + 1) → E4) = Fin.cons (up ε a) (upAll ε (pts ε y)) := by
  funext j μ
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [pts, up]
  · simp only [pts, upAll, Fin.cons_succ, Fin.val_succ]
    split_ifs
    · push_cast; ring
    · simp

theorem tubeP_zero (z : Fin 0 → Fin 4 → ℂ) : z ∈ tubeP 0 := fun i j ij => by omega

theorem pts_mem {ε : ℝ} (hε : 0 < ε) : ∀ {k : ℕ} (x : Fin k → E4), pts ε x ∈ tubeP k
  | 0, _ => tubeP_zero _
  | k + 1, x => by
    rw [← Fin.cons_self_tail x, pts_cons]
    exact step_mem (pts_mem hε _) _ hε

theorem pts_continuous (ε : ℝ) {k : ℕ} : Continuous (pts ε : (Fin k → E4) → _) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  unfold pts
  fun_prop

/-- The integral over the first point can be done first. -/
theorem integral_front {n : ℕ} {F : (Fin (n + 1) → E4) → ℂ} (hF : Integrable F) :
    ∫ a, F a = ∫ b : Fin n → E4, ∫ x : E4, F (Fin.cons x b) := by
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E4) 0).symm
  have e (p : E4 × (Fin n → E4)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E4) 0).symm p = Fin.cons p.1 p.2 :=
    Fin.insertNth_zero' _ _
  have i := (m.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  rw [← m.integral_comp' F]
  simp only [Function.comp_def, e] at i ⊢
  exact integral_prod_symm _ i

/-- A smear moves to the left side as the smear with another test function. -/
theorem exists_adjoint (f : Test) : ∃ g : Test, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (v w : H), ⟪v, Band.smear U f w⟫_ℂ = ⟪Band.smear U g v, w⟫_ℂ :=
  ⟨GoT.Deriv.cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f), fun U v w =>
    (Smear.smear_adjoint U _ f (fun x => by
      show f x = conj (conj (f (-(-x))))
      rw [neg_neg, Complex.conj_conj]) v w).symm⟩

section
variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The integrand of `PointChain` is continuous with compact support. -/
theorem point_integrable (hA : PointField T κ A) {k : ℕ} (V : Fin k → T.L) (h : Fin k → Test) (ch : ∀ j, HasCompactSupport (h j)) {ε : ℝ}
    (hε : 0 < ε) (u : T.H) : Integrable fun x : Fin k → E4 => (∏ j, h j (x j)) * ⟪u, (A k V (pts ε x) : T.H)⟫_ℂ := by
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Fin k → E4)) := by
    haveI := Measure.pi.isAddHaarMeasure fun _ : Fin k => (volume : Measure E4)
    exact inferInstanceAs (IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin k => (volume : Measure E4)))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro (isCompact_univ_pi ch) fun x hx => ?_)
  · exact (continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)).mul
      (continuous_const.inner ((hA.cont k V).comp_continuous (pts_continuous ε) (pts_mem hε)))
  · simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := h j) hj), zero_mul]

/-- The integral over the first point. -/
theorem point_front (hA : PointField T κ A) {k : ℕ} (V : Fin (k + 1) → T.L) (h : Fin (k + 1) → Test) (ch : ∀ j, HasCompactSupport (h j)) {ε : ℝ}
    (hε : 0 < ε) (u : T.H) : ∫ x : Fin (k + 1) → E4, (∏ j, h j (x j)) * ⟪u, (A (k + 1) V (pts ε x) : T.H)⟫_ℂ =
      ∫ y : Fin k → E4, (∏ j, h j.succ (y j)) * ⟪u, Band.smear T.U (κ ε) (T.field (V 0) (h 0) (A k (fun j => V j.succ) (pts ε y)))⟫_ℂ := by
  rw [integral_front (point_integrable hA V h ch hε u)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pts_cons]
  rw [← hA.step k V (h 0) (ch 0) ε hε _ (pts_mem hε y) u, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem point_chain (hT : FieldLaws T) (hA : PointField T κ A) {ε : ℝ} (hε : 0 < ε) : ∀ (n : ℕ) (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test),
    (∀ j, HasCompactSupport (h j)) → ∀ u : T.H, ∫ x : Fin (n + 1) → E4, (∏ j, h j (x j)) * ⟪u, (A (n + 1) V (pts ε x) : T.H)⟫_ℂ =
      ⟪u, Band.smear T.U (κ ε) (chain T n V h fun _ => κ ε)⟫_ℂ
  | 0, V, h, ch, u => by
    rw [point_front hA V h ch hε u, integral_unique]
    simp [hA.zero, chain, Measure.real, volume_pi]
  | n + 1, V, h, ch, u => by
    obtain ⟨g, hg⟩ := exists_adjoint (κ ε)
    have mv (c : T.U.smooth) : ⟪u, Band.smear T.U (κ ε) (T.field (V 0) (h 0) c)⟫_ℂ =
        ⟪(T.field (T.star (V 0)) (GoT.Deriv.cj (h 0)) ⟨Band.smear T.U g u, Band.smear_mem_smooth T.U g u⟩ : T.H), (c : T.H)⟫_ℂ := by
      rw [hg]
      exact hT.field_star (V 0) (h 0) _ (fun _ => rfl) c ⟨Band.smear T.U g u, _⟩
    rw [point_front hA V h ch hε u]
    simp only [mv]
    refine (point_chain hT hA hε n (fun j => V j.succ) (fun j => h j.succ) (fun j => ch j.succ) _).trans ?_
    exact (mv (Energy.act T.U (κ ε) (chain T n (fun j => V j.succ) (fun j => h j.succ) fun _ => κ ε))).symm

end

/-- **The node `PointChain`.** -/
theorem pointChain : PointChain := fun _ hT _ _ _ hA n V h ch _ hε u => point_chain hT.laws hA hε n V h ch u

example : PointChain := pointChain

end Recon
