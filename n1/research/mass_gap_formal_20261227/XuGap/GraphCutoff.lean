import XuGap.AffiliatedScale

/-!
# Local smooth spectral cutoff in D.3

For a closed field S the lower diagonal corner of the projection onto
the graph of S/t is the effect S S* / (t² + S S*). We use the graph
description throughout, including for the off-diagonal approximation.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def graphIn (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℂ] GraphSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp (inl ℂ H H)

def graphOut (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℂ] GraphSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp (inr ℂ H H)

def graphLast (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    GraphSpace H →L[ℂ] H :=
  (snd ℂ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

variable [CompleteSpace H] (S : FieldGraph H)

def FieldGraph.effect (t : ℝ) : H →L[ℂ] H :=
  (graphLast H).comp ((S.proj t).comp (graphOut H))

def FieldGraph.approx (t : ℝ) : H →L[ℂ] H :=
  (t : ℂ) • (graphLast H).comp ((S.proj t).comp (graphIn H))

theorem FieldGraph.effect_apply (t : ℝ) (y : H) :
    S.effect t y = (S.proj t (graphPair 0 y)).snd := rfl

theorem FieldGraph.approx_apply (t : ℝ) (x : H) :
    S.approx t x = (t : ℂ) • (S.proj t (graphPair x 0)).snd := rfl

theorem FieldGraph.effect_contract (t : ℝ) : ‖S.effect t‖ ≤ 1 := by
  refine (S.effect t).opNorm_le_bound zero_le_one ?_
  intro y
  rw [one_mul, S.effect_apply]
  exact (WithLp.norm_snd_le H _).trans ((S.proj_norm t _).trans_eq (graphPair_right y))

theorem FieldGraph.effect_pair (t : ℝ) (y : H) :
    (⟪y, S.effect t y⟫_ℂ).re = ‖S.proj t (graphPair 0 y)‖^2 := by
  have h := S.proj_energy t (graphPair 0 y)
  rw [WithLp.prod_inner_apply] at h
  change (⟪(0 : H), _⟫_ℂ + ⟪y, S.effect t y⟫_ℂ).re = _ at h
  simpa only [inner_zero_left, zero_add] using h

theorem FieldGraph.effect_square (t : ℝ) (y : H) :
    ‖S.effect t y‖^2 ≤ (⟪y, S.effect t y⟫_ℂ).re := by
  rw [S.effect_pair, S.effect_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le H _) _

theorem FieldGraph.effect_symm (t : ℝ) (x y : H) :
    ⟪S.effect t x, y⟫_ℂ = ⟪x, S.effect t y⟫_ℂ := by
  have h := S.proj_symm t (graphPair 0 x) (graphPair 0 y)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪_,(0 : H)⟫_ℂ + ⟪S.effect t x,y⟫_ℂ =
    ⟪(0 : H),_⟫_ℂ + ⟪x,S.effect t y⟫_ℂ at h
  simpa only [inner_zero_left, inner_zero_right, zero_add] using h

theorem FieldGraph.local_blocks (t : ℝ) {U V : H →L[ℂ] H} (h : S.Stable U V)
    (k : S.Stable (adjoint U) (adjoint V)) (x : H) :
    S.effect t (V x) = V (S.effect t x) ∧ S.approx t (U x) = V (S.approx t x) := by
  have a := congrArg (fun u : GraphSpace H => u.snd) (S.intertwine t h k (graphPair 0 x))
  have b := congrArg (fun u : GraphSpace H => u.snd) (S.intertwine t h k (graphPair x 0))
  change (S.proj t (graphPair (U 0) (V x))).snd = V (S.effect t x) at a
  change (S.proj t (graphPair (U x) (V 0))).snd = V (S.proj t (graphPair x 0)).snd at b
  rw [map_zero] at a b
  refine ⟨a, ?_⟩
  rw [S.approx_apply, S.approx_apply, map_smul, b]

theorem FieldGraph.dual_bound {t : ℝ} (_ht : 0 < t) {y z : H} (h : S.Dual y z) :
    t * ‖S.proj t (graphPair 0 y)‖ ≤ ‖z‖ := by
  let a := S.proj t (graphPair 0 y)
  have ha := h a.fst ((t : ℂ) • a.snd) (S.proj_mem t (graphPair 0 y))
  rw [inner_smul_left, Complex.conj_ofReal] at ha
  have he : (⟪a.snd,y⟫_ℂ).re = ‖a‖^2 := by
    exact (inner_re_symm (𝕜 := ℂ) _ _).trans (S.effect_pair t y)
  have hk : t * ‖a‖^2 ≤ ‖a‖ * ‖z‖ := by
    rw [← he, ← Complex.re_ofReal_mul, ha]
    exact (re_inner_le_norm (𝕜 := ℂ) a.fst z).trans
      (mul_le_mul_of_nonneg_right (WithLp.norm_fst_le H a) (norm_nonneg _))
  change t * ‖a‖ ≤ _
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h0
  nlinarith

theorem FieldGraph.vacuum_cut {t : ℝ} (ht : 0 < t) {y z : H} (h : S.Dual y z) :
    (⟪y,S.effect t y⟫_ℂ).re ≤ (‖z‖ / t)^2 := by
  rw [S.effect_pair]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' ht).mpr (S.dual_bound ht h)) _

#print axioms XuGap.FieldGraph.effect_apply
#print axioms XuGap.FieldGraph.approx_apply
#print axioms XuGap.FieldGraph.effect_contract
#print axioms XuGap.FieldGraph.effect_pair
#print axioms XuGap.FieldGraph.effect_square
#print axioms XuGap.FieldGraph.effect_symm
#print axioms XuGap.FieldGraph.local_blocks
#print axioms XuGap.FieldGraph.dual_bound
#print axioms XuGap.FieldGraph.vacuum_cut

end XuGap
