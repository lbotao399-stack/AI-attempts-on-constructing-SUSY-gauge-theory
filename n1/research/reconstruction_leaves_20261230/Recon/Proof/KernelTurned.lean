import Recon.Proof.KernelMean
import LatticeDag.XiTransfer

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

/-- Rotated test functions: `turnT (f) (h x) = f x`. -/
theorem exists_turnT {h : SL2 × SL2} (hh : h ∈ Uni) : ∃ τ : Test → Test, (∀ f x, τ f (mv h x) = f x) ∧
    ∀ (x : E4) (F : ℕ → Test), ShrinksTo x F → ShrinksTo (mv h x) fun j => τ (F j) := by
  obtain ⟨A, B⟩ := h
  obtain ⟨R, hR⟩ := exists_rotation A B hh.1 hh.2
  have e (x) : mv (A, B) x = R x := mv_of (hR x)
  let τ : Test → Test := fun f => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f
  have v (f y) : τ f y = f (R.symm y) := rfl
  refine ⟨τ, fun f x => by rw [e, v, R.symm_apply_apply], fun x F hF n => ?_⟩
  obtain ⟨a, b, c⟩ := hF n
  refine ⟨fun y => a _, ?_, ?_⟩
  · simp only [v]; rw [← b]; exact R.symm.measurePreserving.integral_comp' (f := R.symm.toHomeomorph.toMeasurableEquiv) (F n)
  · intro y hy
    have t : tsupport (τ (F n) : E4 → ℂ) ⊆ R.symm ⁻¹' tsupport (F n : E4 → ℂ) := FieldNodes.tsupport_preimage (F n) (u := R.symm) R.symm.continuous
    have k := c (t hy)
    rw [Metric.mem_closedBall] at k ⊢
    rwa [e, ← R.apply_symm_apply y, R.dist_map]

theorem ball_free (l : List Test) (h : ∀ f ∈ l, (0 : E4) ∉ tsupport f) : ∃ r : ℝ, 0 < r ∧ ∀ f ∈ l, ∀ x : E4, ‖x‖ < r → x ∉ tsupport f := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons f l ih =>
    obtain ⟨r, r0, hr⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨s, s0, hs⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (f : E4 → ℂ)).isOpen_compl 0 (h f List.mem_cons_self)
    refine ⟨min r s, lt_min r0 s0, fun g hg x hx => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hs (by simpa using hx.trans_le (min_le_right _ _))
    · exact hr g hg x (hx.trans_le (min_le_left _ _))

theorem shrinks_cpt {x : E4} {f : ℕ → Test} (h : ShrinksTo x f) (j : ℕ) : HasCompactSupport (f j) :=
  (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) (h j).2.2

theorem small_supp {x : E4} {F : ℕ → Test} (h : ShrinksTo x F) {U : Set E4} (hU : U ∈ 𝓝 x) : ∀ᶠ j in atTop, tsupport (F j) ⊆ U := by
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt r0
  filter_upwards [eventually_ge_atTop N] with j hj
  exact (h j).2.2.trans ((Metric.closedBall_subset_ball
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)).trans_lt hN)).trans hr)

theorem free_supp (l : List Test) {x : E4} {F : ℕ → Test} (h : ShrinksTo x F) (hx : ∀ f ∈ l, x ∉ tsupport f) :
    ∀ᶠ j in atTop, ∀ f ∈ l, Disjoint (tsupport (F j)) (tsupport f) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    filter_upwards [ih fun f hf => hx f (List.mem_cons_of_mem _ hf),
      small_supp h ((isClosed_tsupport (g : E4 → ℂ)).isOpen_compl.mem_nhds (hx g List.mem_cons_self))] with j a b f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Set.disjoint_left.2 b
    · exact a f hf

theorem sep_one {l : List Test} (sl : SepA l) {x : E4} {F : ℕ → Test} (h : ShrinksTo x F) (hx : ∀ f ∈ l, x ∉ tsupport f) :
    ∀ᶠ j in atTop, SepA (F j :: l) := by
  filter_upwards [free_supp l h hx] with j a
  refine ⟨fun f hf => ?_, List.pairwise_cons.2 ⟨a, sl.2⟩⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact shrinks_cpt h j
  · exact sl.1 f hf

theorem sep_two {l : List Test} (sl : SepA l) {x y : E4} (ne : x ≠ y) {F G : ℕ → Test} (h : ShrinksTo x F) (h' : ShrinksTo y G)
    (hx : ∀ f ∈ l, x ∉ tsupport f) (hy : ∀ f ∈ l, y ∉ tsupport f) : ∀ᶠ j in atTop, SepA (F j :: G j :: l) := by
  obtain ⟨U, V, oU, oV, xU, yV, d⟩ := t2_separation ne
  filter_upwards [sep_one sl h' hy, free_supp l h hx, small_supp h (oU.mem_nhds xU), small_supp h' (oV.mem_nhds yV)] with j a b c c'
  refine ⟨fun f hf => ?_, List.pairwise_cons.2 ⟨fun f hf => ?_, a.2⟩⟩
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact shrinks_cpt h j
    · exact a.1 f hf
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact d.mono c c'
    · exact b f hf

theorem shape_near {κ ρ : ℝ} (ρ0 : 0 < ρ) {p : E4 × E4} (hp : p ∈ Shape κ (ρ / (2 * (|κ| + 1)))) : p ∈ Near ρ := by
  have q : (|κ| + 1) * (ρ / (2 * (|κ| + 1))) < ρ := by
    have e : (|κ| + 1) * (ρ / (2 * (|κ| + 1))) = ρ / 2 := by field_simp; ring
    linarith
  have b : κ * dist p.1 p.2 ≤ (|κ| + 1) * (ρ / (2 * (|κ| + 1))) :=
    mul_le_mul ((le_abs_self κ).trans (by linarith)) hp.2.1 dist_nonneg (by positivity)
  exact ⟨hp.1, (hp.2.2.1.trans b).trans_lt q, (hp.2.2.2.trans b).trans_lt q⟩

/-- R6. -/
theorem turned_close : TurnedClose := by
  intro T K ω cl rep l sl hl a ha ρ S ρ0 hS κ δ D' V W hw
  obtain ⟨C, r, r0, hC⟩ := hw l sl hl
  obtain ⟨s, s0, hs⟩ := ball_free (tests l) hl
  have m0 : 0 < min ρ s := lt_min ρ0 s0
  refine ⟨C, min r (min ρ s / (2 * (|κ| + 1))), lt_min r0 (by positivity), fun x y hp => ?_⟩
  have near : (x, y) ∈ Near (min ρ s) := shape_near m0 ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩
  refine ⟨near_mono (min_le_left _ _) near, fun g hg => ?_⟩
  have hh := inv_uni hg
  obtain ⟨τ, t1, t2⟩ := exists_turnT hh
  have hback (z : E4) : mv g⁻¹ (mv g z) = z := by
    rw [← mv_mul hh hg, inv_mul_cancel]; exact mv_of (by simp)
  have near' := mv_mem hg near
  obtain ⟨F, hF⟩ := exists_shrinks (mv g x)
  obtain ⟨G, hG⟩ := exists_shrinks (mv g y)
  obtain ⟨E, hE⟩ := exists_shrinks (0 : E4)
  have hF' := t2 _ F hF; have hG' := t2 _ G hG; have hE' := t2 _ E hE
  rw [hback] at hF' hG'
  have z : mv g⁻¹ 0 = 0 := norm_eq_zero.1 (by rw [(motion.1 _ hh 0).2, norm_zero])
  rw [z] at hE'
  -- the rotated word
  let R (p : T.L × Test) (q : T.L × Test) : Prop := q.1 = T.rot (g⁻¹.1, g⁻¹.2) p.1 ∧ ∀ x x', euc x' = g⁻¹.1.1 * euc x * g⁻¹.2.1ᵀ → q.2 x' = p.2 x
  have rτ (U : T.L) (f : Test) : R (U, f) (T.rot g⁻¹ U, τ f) := ⟨rfl, fun x x' e => by rw [← mv_of e]; exact t1 f x⟩
  have rτ' (U : T.L) (f : Test) : R (T.rot g U, f) (U, τ f) := by
    have := rτ (T.rot g U) f; rwa [← rot_mul, inv_mul_cancel, map_one] at this
  let l' : Word T.L := l.map fun p => (T.rot g⁻¹ p.1, τ p.2)
  have hl' : List.Forall₂ R l l' := by
    simp only [l', List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun p _ => rτ p.1 p.2
  have rot {u u' : Word T.L} (h : List.Forall₂ R u u') (su : SepA (tests u)) : ω u' = ω u := rotate cl rep g⁻¹.1 g⁻¹.2 hh.1 hh.2 u u' h su
  have lim := (hS.1 _ _ (near_mono (min_le_left _ _) near') (T.rot g V) (T.rot g W) F G hF hG).sub (ha (T.rot g (D' x y V W)) E hE)
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  refine le_of_tendsto lim.norm ?_
  have free {z : E4} (hz : ‖z‖ < min ρ s) : ∀ f ∈ tests l, z ∉ tsupport f := fun f hf => hs f hf z (hz.trans_le (min_le_right _ _))
  filter_upwards [hC g⁻¹.1 g⁻¹.2 hh.1 hh.2 l' hl' x y ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ _ _ _ hF' hG' hE' ε ε0,
    sep_two sl near'.1 hF hG (free near'.2.1) (free near'.2.2), sep_two (l := []) ⟨by simp, by simp⟩ near'.1 hF hG (by simp) (by simp),
    sep_one sl hE hl] with j b s2 s2' s1
  have e1 := rot (u := (T.rot g V, F j) :: (T.rot g W, G j) :: l) (.cons (rτ' V (F j)) (.cons (rτ' W (G j)) hl')) s2
  have e2 := rot (u := [(T.rot g V, F j), (T.rot g W, G j)]) (.cons (rτ' V (F j)) (.cons (rτ' W (G j)) .nil)) s2'
  have e3 := rot (u := (T.rot g (D' x y V W), E j) :: l) (.cons (rτ' _ (E j)) hl') s1
  have e4 := rot hl' sl
  rw [e1, e2, e3, e4] at b
  exact b

end Recon.Regular
#print axioms Recon.Regular.turned_close
