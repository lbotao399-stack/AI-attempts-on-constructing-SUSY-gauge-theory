import LatticeGap.Final

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT

namespace LatticeGap

variable {T : Theory}

/-- The vacuum value of a field is a number times the integral. Only `Wightman` is used. -/
theorem vacuum_value (W : Wightman T) (V : T.L) : ∃ c : ℂ, ∀ h : Test,
    ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = c * ∫ x, h x := by
  obtain ⟨N, hN⟩ := W.field_bound V
  obtain ⟨C, s, hC⟩ := hN 0
  have b : ∀ f, ‖VacuumValue.om T V f‖ ≤
      (C * ‖(T.U.energy (0 + N) T.Ω : T.H)‖) * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
    intro f
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    rw [W.vacuum_norm, one_mul]
    have := hC f T.Ω
    rw [PoincareRep.energy, pow_zero, Module.End.one_apply] at this
    exact this.trans (le_of_eq (by ring))
  have sh : ∀ (y : E4) f, VacuumValue.om T V (f.compSubConstCLM ℂ y) = VacuumValue.om T V f := by
    intro y f
    have e := W.field_trans V y f (f.compSubConstCLM ℂ y) (fun x => by simp) T.Ω
    have v : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
      Subtype.ext (W.vacuum_trans y)
    rw [v] at e
    change ⟪(T.Ω : T.H), (T.field V _ T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ
    rw [← e]
    conv_lhs => rw [← W.vacuum_trans y]
    exact (T.U.trans y).inner_map_map _ _
  obtain ⟨e, he⟩ := exists_shrinks 0
  refine ⟨VacuumValue.om T V (e 0), fun h => ?_⟩
  have := VacuumValue.eq_integral (VacuumValue.om T V)
    (fun μ f => VacuumValue.invariant_dt _ _ s b sh μ f) (e 0) (he 0).2.1 h
  rw [smul_eq_mul, mul_comm] at this
  exact this

/-- A smooth vector other than zero, orthogonal to the vacuum. -/
theorem exists_excited (W : Wightman T) (N : NoNumber T) (hV : ∃ V : T.L, V ≠ 0) :
    ∃ v : T.U.smooth, v ≠ 0 ∧ ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨V, hV⟩ := hV
  have n1 : ⟪(T.Ω : T.H), (T.Ω : T.H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, W.vacuum_norm]; simp
  have all (v : T.U.smooth) : v = ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ • T.Ω := by
    by_contra h
    refine hn (v - ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ • T.Ω) (sub_ne_zero.mpr h) ?_
    rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right, n1, mul_one, sub_self]
  obtain ⟨c, hc⟩ := vacuum_value W V
  refine hV (N V c fun h v => ?_)
  have a := all v
  have b := all (T.field V h T.Ω)
  rw [hc] at b
  generalize ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = z at a
  rw [a, map_smul, b, smul_smul, smul_smul, mul_comm]

/-- The correlation function of no field is one. -/
theorem corr_one (hΩ : ‖(T.Ω : T.H)‖ = 1) (V : Fin 0 → T.L) (F : (Fin 0 → Fin 4 → ℂ) → ℂ)
    (h : Continues T V F) (z : Fin 0 → Fin 4 → ℂ) : F z = 1 := by
  have n1 : ⟪(T.Ω : T.H), (T.Ω : T.H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  have := h.2 (fun j => j.elim0) (fun j => j.elim0)
  have e (ε : ℝ) : (∫ x : Fin 0 → E4,
      F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) *
        ∏ j : Fin 0, (j.elim0 : Test) (x j)) = F z := by
    have q (x : Fin 0 → E4) : (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) = z :=
      Subsingleton.elim _ _
    simp only [q, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp [MeasureTheory.measureReal_def, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty]
  simp only [e] at this
  have k := tendsto_nhds_unique this tendsto_const_nhds
  simpa [n1] using k.symm

end LatticeGap

