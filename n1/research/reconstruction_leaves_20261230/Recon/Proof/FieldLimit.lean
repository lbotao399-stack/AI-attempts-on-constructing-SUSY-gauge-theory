import Recon.Stmt.Forms
import Recon.Proof.Damping
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # `FieldLimit` and the laws of the field that follow from it: `FieldLinear`, `StarOfForm`, `DerOfForm` -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

theorem form_int (B : H →L[ℂ] H) (h : Test) (u v : H) : Integrable fun x => h x * ⟪U.trans (-x) u, B (U.trans (-x) v)⟫_ℂ := by
  have c (w : H) : Continuous fun x => U.trans (-x) w := (U.trans_continuous w).comp continuous_neg
  have i := (h.integrable (μ := volume)).bdd_mul ((c u).inner (𝕜 := ℂ) (B.continuous.comp (c v))).aestronglyMeasurable ⟨‖B‖ * ‖u‖ * ‖v‖, fun x => ?_⟩
  · exact i.congr (Eventually.of_forall fun x => mul_comm _ _)
  refine (norm_inner_le_norm _ _).trans ?_
  have := B.le_opNorm (U.trans (-x) v)
  rw [LinearIsometryEquiv.norm_map] at this ⊢
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg u)).trans (by ring_nf; rfl)

theorem form_P_trans (μ : Fin 4) (y : E4) (v : U.smooth) : U.P μ (U.move y v) = U.move y (U.P μ v) := by
  have g (e : E4) : (U.gen e (U.move y v) : H) = U.trans y (U.gen e v) := by
    have a := (((U.trans y).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) (Energy.gen_hasFDerivAt U v)
    have b := Energy.gen_hasFDerivAt U (U.move y v)
    have q : (fun x => U.trans x (U.move y v : H)) = fun x => U.trans y (U.trans x (v : H)) :=
      funext fun x => by change U.trans x (U.trans y (v : H)) = _; rw [← U.trans_add, ← U.trans_add, add_comm]
    rw [q] at b
    have c := b.unique a
    change fderiv ℝ (fun x => U.trans x (U.move y v : H)) 0 e = _
    rw [q]
    exact congrArg (fun T : E4 →L[ℝ] H => T e) c
  refine Subtype.ext ?_
  change _ • (U.gen _ (U.move y v) : H) = U.trans y (_ • (U.gen _ v : H))
  rw [g, map_smul]

theorem form_pow_trans (n : ℕ) (y : E4) (v : U.smooth) : (U.P 0 ^ n) (U.move y v) = U.move y ((U.P 0 ^ n) v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, form_P_trans]

theorem form_pow_symm (n : ℕ) (u v : U.smooth) : ⟪(u : H), ((U.P 0 ^ n) v : H)⟫_ℂ = ⟪((U.P 0 ^ n) u : H), (v : H)⟫_ℂ := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, Energy.P_symm, ← Module.End.mul_apply, ← pow_succ']; rw [pow_succ]
end

theorem fieldLimit : FieldLimit := by
  intro H _ _ _ U sp κ hκ P φ b g h u v
  obtain ⟨β, h1, h2⟩ := hκ
  have D := (damping H U sp β κ h1 h2).2
  obtain ⟨N, hN⟩ := b.bound
  obtain ⟨C, s, hC⟩ := hN 0
  have t : Tendsto (fun ε => (φ h (Energy.act U (κ ε) v) : H)) (𝓝[>] 0) (𝓝 (φ h v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun ε => C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖Band.smear U (κ ε) (U.energy N v : H) - (U.energy N v : H)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (D (U.energy N v : H))).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) z
    have e := hC h (Energy.act U (κ ε) v - v)
    rw [zero_add, map_sub (U.energy N), Energy.energy_act, map_sub (φ h)] at e
    simpa [PoincareRep.energy] using e
  refine ((D u).inner t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact g h ε hε u v _ rfl

theorem fieldLinear : FieldLinear := by
  intro H _ _ _ U sp κ hκ P Q R φ φ' ψ _ _ b b' b'' g g' g'' a e h
  refine LinearMap.ext fun v => Subtype.ext (ext_inner_left ℂ fun u => ?_)
  have l := ((fieldLimit H U sp κ hκ P φ b g h u v).const_mul a).add (fieldLimit H U sp κ hκ Q φ' b' g' h u v)
  have r := fieldLimit H U sp κ hκ R ψ b'' g'' h u v
  have k := tendsto_nhds_unique (r.congr' ?_) l
  · simpa [inner_add_right, inner_smul_right] using k
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_const_mul, ← integral_add ((form_int U (P ε) h u v).const_mul a) (form_int U (Q ε) h u v)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [e ε hε, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right]
  ring

theorem starOfForm : StarOfForm := by
  intro H _ _ _ U sp κ hκ P Q φ ψ b b' g g' e h h' hh v w
  have l := fieldLimit H U sp κ hκ P φ b g h w v
  have r := (continuous_conj.tendsto _).comp (fieldLimit H U sp κ hκ Q ψ b' g' h' v w)
  rw [inner_conj_symm] at r
  refine tendsto_nhds_unique l (r.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Function.comp_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, hh, conj_conj, inner_conj_symm, e ε hε]

theorem derOfForm : DerOfForm := by
  intro H _ _ _ U sp κ hκ P Q φ ψ μ c _ _ b b' g g' d h h' hh
  refine LinearMap.ext fun v => Subtype.ext (ext_inner_left ℂ fun u => ?_)
  have l := (fieldLimit H U sp κ hκ Q (ψ ·) b' g' h u v).const_mul c
  have r := (fieldLimit H U sp κ hκ P (φ ·) b g h' u v).neg
  have k := tendsto_nhds_unique (l.congr' ?_) r
  · simpa [inner_neg_right, inner_smul_right] using k
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have i := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure E4)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := h) (f' := h') (g := fun x => ⟪U.trans (-x) u, P ε (U.trans (-x) (v : H))⟫_ℂ)
    (g' := fun x => c * ⟪U.trans (-x) u, Q ε (U.trans (-x) (v : H))⟫_ℂ) (v := EuclideanSpace.single μ (1 : ℝ))
    (form_int U (P ε) h' u v) (by simpa [mul_left_comm] using (form_int U (Q ε) h u v).const_mul c) (form_int U (P ε) h u v)
    (fun x => by rw [hh]; exact (h.differentiableAt.hasFDerivAt).hasLineDerivAt _) (fun x => by
      have := d ε hε (U.trans (-x) u) (U.trans (-x) v)
      simp only [← U.trans_add] at this
      simpa [HasLineDerivAt, neg_add_rev, add_comm] using this)
  simp only [ContinuousLinearMap.mul_apply'] at i
  rw [← i, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

example : FieldLinear := fieldLinear
example : StarOfForm := starOfForm
example : DerOfForm := derOfForm

end Recon
