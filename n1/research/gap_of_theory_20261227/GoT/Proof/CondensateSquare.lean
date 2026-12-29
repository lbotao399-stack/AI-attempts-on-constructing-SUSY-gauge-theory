import GoT.Compat
import GoT.Lib.Shrink
import GoT.Stmt.ChiralPair
import GoT.Stmt.VacuumValue
import GoT.Stmt.CondensateSquare

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

open Theory

theorem Proof.CondensateSquare (CP : Stmt.ChiralPair) (VV : Stmt.VacuumValue) : Stmt.CondensateSquare := by
  rintro T h S ξ v ⟨Y, E, δ, K, δ0, -, dec, -, ⟨C₁, hC₁⟩, hE⟩ hv
  obtain ⟨vev, val, -, dl, rt, -⟩ := VV T h
  obtain ⟨C₂, hC₂⟩ := hE vev
  obtain ⟨C₃, hC₃⟩ := S.remainder 1 T.φ h.φ_dim.1 T.φ h.φ_dim.1
  set M := ‖(T.U.energy S.weight T.Ω : T.H)‖
  have ns : ∀ V ∈ T.nonscalar, vev V = 0 := by
    intro V hV
    refine Submodule.span_induction (p := fun V _ => vev V = 0) ?_ (map_zero _) ?_ ?_ hV
    · rintro _ ⟨g, W, rfl⟩; rw [map_sub, rt, sub_self]
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have key : ∀ s, 0 < s → s ≤ 1 → s ≤ S.r₀ 1 →
      ‖v ^ 2 - ξ‖ ≤ C₃ * s ^ S.δ * M * M + C₁ * s ^ δ + C₂ * s ^ δ := by
    intro s s0 s1 sr
    have vd : vev (S.D (pair s) (-pair s) T.φ T.φ) = vev (E s) := by
      have := ns _ (dec s s0)
      rw [map_sub, map_sub, (dl 0 _).2, sub_zero, sub_eq_zero] at this
      exact this
    have nm : ‖pair s‖ = s / 2 := by
      rw [pair, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity)]
    have di : dist (pair s) (-pair s) = s := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
    have sh : (pair s, -pair s) ∈ Shape 1 (S.r₀ 1) := by
      refine ⟨fun e => ?_, by rw [di]; exact sr, ?_, ?_⟩
      · have e' : -pair s = pair s := Eq.symm e
        rw [e', dist_self] at di
        exact s0.ne di
      · change ‖pair s‖ ≤ 1 * dist (pair s) (-pair s); rw [di, nm]; linarith
      · change ‖-pair s‖ ≤ 1 * dist (pair s) (-pair s); rw [di, norm_neg, nm]; linarith
    obtain ⟨f, hf⟩ := exists_shrinks (pair s)
    obtain ⟨g, hg⟩ := exists_shrinks (-pair s)
    obtain ⟨e, he⟩ := exists_shrinks 0
    have r : ‖v ^ 2 - S.c (pair s) (-pair s) T.φ T.φ - vev (E s)‖ ≤ C₃ * s ^ S.δ * M * M := by
      refine le_of_forall_pos_le_add fun t t0 => ?_
      obtain ⟨j, hj⟩ := (hC₃ _ _ sh (by simp [pair]) (by simp [pair]) f g e hf hg he T.Ω T.Ω t t0).exists
      rw [di] at hj
      refine le_trans (le_of_eq ?_) hj
      congr 1
      rw [Submodule.coe_sub, Submodule.coe_sub, inner_sub_right, inner_sub_right,
        CP T h v hv, Submodule.coe_smul, inner_smul_right,
        inner_self_eq_norm_sq_to_K, h.vacuum_norm, val, vd, (hf j).2.1, (hg j).2.1, (he j).2.1]
      simp
    have a := hC₁ s s0 s1
    have b := (hC₂ s s0 s1).1
    calc ‖v ^ 2 - ξ‖ = ‖(v ^ 2 - S.c (pair s) (-pair s) T.φ T.φ - vev (E s)) +
          (S.c (pair s) (-pair s) T.φ T.φ - ξ) + vev (E s)‖ := by congr 1; ring
      _ ≤ _ := (norm_add₃_le).trans (add_le_add_three r a b)
  have pw (d : ℝ) (d0 : 0 < d) : Tendsto (fun s : ℝ => s ^ d) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 d (Or.inr d0.le)).tendsto
    rw [Real.zero_rpow d0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun s : ℝ => C₃ * s ^ S.δ * M * M + C₁ * s ^ δ + C₂ * s ^ δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((pw _ S.δ_pos).const_mul C₃).mul_const M).mul_const M).add
      ((pw _ δ0).const_mul C₁) |>.add ((pw _ δ0).const_mul C₂)
  have : ‖v ^ 2 - ξ‖ ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (S.r₀ 1) from lt_min one_pos (S.r₀_pos 1))]
      with s hs
    exact key s hs.1 (hs.2.trans (min_le_left _ _)) (hs.2.trans (min_le_right _ _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end GoT
