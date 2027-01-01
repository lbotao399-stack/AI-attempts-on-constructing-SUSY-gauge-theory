import TargetReconstruction.Statements.AuxiliarySplit

namespace TargetReconstruction.Step05
open Matrix Filter Metric Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace MatrixFlow

/-- A closed set is invariant if the velocity at each point is realized by a forward curve. -/
lemma invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) (L : E →L[ℝ] E)
    (ht : ∀ y ∈ S, ∀ x : ℝ, ∃ g : ℝ → E, g x = y ∧ HasDerivAt g (L y) x ∧
      ∀ z > x, g z ∈ S)
    (f : ℝ → E) (hf : ∀ x, HasDerivAt f (L (f x)) x) (h0 : f 0 ∈ S)
    (u : ℝ) (hu : 0 ≤ u) : f u ∈ S := by
  let d := fun t => infDist (f t) S
  have ne : S.Nonempty := ⟨_, h0⟩
  have hc : Continuous d :=
    (continuous_infDist_pt S).comp (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)
  have hd : ∀ x ∈ Ico 0 u, ∀ r, ‖L‖ * d x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (d z - d x) < r := by
    intro x _ r hr
    obtain ⟨y, hy, he⟩ := hS.exists_infDist_eq_dist ne (f x)
    obtain ⟨g, hg, hg', hgs⟩ := ht y hy x
    have he' : d x = ‖f x - g x‖ := by rw [hg, ← dist_eq_norm]; exact he
    have hl : ‖L (f x) - L y‖ < r := by
      rw [← map_sub]
      apply lt_of_le_of_lt (L.le_opNorm _)
      rwa [← dist_eq_norm, ← he]
    have h := ((hf x).sub hg').hasDerivWithinAt.liminf_right_slope_norm_le hl
    refine (h.and_eventually self_mem_nhdsWithin).mono fun z ⟨hz, hxz⟩ => ?_
    have hzx : x < z := hxz
    have hle : d z ≤ ‖f z - g z‖ := by
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (hgs z hzx)
    rw [he']
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr hzx.le))) hz
  have h := le_gronwallBound_of_liminf_deriv_right_le (f' := fun t => ‖L‖ * d t)
    (K := ‖L‖) (ε := 0) hc.continuousOn hd (infDist_zero_of_mem h0).le
    (fun _ _ => le_of_eq (add_zero _).symm) u ⟨hu, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at h
  exact (hS.mem_iff_infDist_zero ne).mpr (le_antisymm h infDist_nonneg)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℕ}

/-- The real linear generator on matrices. -/
def gen (G : Matrix κ κ ℂ) (V : Fin c → Matrix κ κ ℂ) :
    Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => G * M + M * Gᴴ + ∑ e, V e * M * (V e)ᴴ
    map_add' := by
      intro M N
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro t M
      simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.smul_sum] }

lemma closed : IsClosed {M : Matrix κ κ ℂ | M.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.setOf_and, Set.setOf_forall]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun v => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact isClosed_le continuous_const (by fun_prop)

lemma tangent (G : Matrix κ κ ℂ) (V : Fin c → Matrix κ κ ℂ)
    (Y : Matrix κ κ ℂ) (hy : Y.PosSemidef) (x : ℝ) :
    ∃ g : ℝ → Matrix κ κ ℂ, g x = Y ∧ HasDerivAt g (gen G V Y) x ∧
      ∀ z > x, (g z).PosSemidef := by
  let B := ∑ e, V e * Y * (V e)ᴴ
  refine ⟨fun z => Y + (z-x) • gen G V Y + ((z-x)*(z-x)) • (G * Y * Gᴴ), by simp, ?_, ?_⟩
  · have hd := (hasDerivAt_id' x).sub_const x
    simpa using! ((hd.smul_const (gen G V Y)).const_add Y).add
      ((hd.mul hd).smul_const (G * Y * Gᴴ))
  · intro z hz
    have hb : B.PosSemidef :=
      posSemidef_sum _ fun e _ => hy.mul_mul_conjTranspose_same (V e)
    have h := (hy.mul_mul_conjTranspose_same (1 + (z-x) • G)).add
      (hb.smul (sub_nonneg.mpr hz.le))
    change (Y + (z-x) • (G * Y + Y * Gᴴ + B) + _).PosSemidef
    convert h using 1
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    abel

end MatrixFlow

theorem matrixFlow : MatrixFlow := by
  intro κ _ _ c G V M hd h0 u hu
  refine MatrixFlow.invariant MatrixFlow.closed (MatrixFlow.gen G V)
    (MatrixFlow.tangent G V) M ?_ h0 u hu
  intro t
  let L : (κ → κ → ℂ) →L[ℝ] Matrix κ κ ℂ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h : HasDerivAt (fun s a b => M s a b) (fun a b => MatrixFlow.gen G V (M t) a b) t :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hd a b t
  exact L.hasFDerivAt.comp_hasDerivAt t h

end
end TargetReconstruction.Step05
