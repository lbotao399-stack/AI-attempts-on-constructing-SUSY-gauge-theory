import FixedWords.Reality
import Recon.Proof.TimeCut2

/-! Transfer a generator cut across a finite shift (Recon.Proof.TimeCut2). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open scoped Topology ContDiff
open Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel
open Recon.Smooth Recon.Smooth.TC

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem cut_core (hA : Basis R z D) (hT : LatticeTranslation R) (hL : LimitBdd R) (kern : TimeKernel R D) (s : Selection R) {cL cR : Cen} (hc : OC (cL ++ cR))
    (gL : ∀ p ∈ cL, p.1 ∈ D.G) (gR : ∀ p ∈ cR, p.1 ∈ D.G) {c δ : ℝ} (hδ : 0 < δ) (h1 : ∀ p ∈ cL, p.2 0 + c ≤ -(2 * δ)) (h2 : ∀ p ∈ cR, 2 * δ ≤ p.2 0 + c) :
    ∃ r > 0, ∃ m, ∀ l : ℕ, ∃ B : ℝ, ∀ u v, Near r cL u → Near r cR v →
      ‖iteratedDeriv l (fun t : ℝ => val s.S (u ++ mv (t • e0) v)) 0‖ ≤ B * (P m u * P m v) := by
  have hC := hA.conventions
  have θG : ∀ V ∈ D.G, D.θ 0 V ∈ D.G := fun V hV => by
    obtain ⟨𝓥, a, b, d⟩ := hC.orbit V hV
    exact b _ (d 0 V a)
  obtain ⟨oL, oR, -⟩ := List.pairwise_append.1 hc
  set cL' := mvC (c • e0) cL with eL
  set cR' := mvC ((c - δ) • e0) cR with eR
  have tL : ∀ p ∈ cL', p.2 0 ≤ -(2 * δ) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    dsimp only; rw [e0_time]; exact h1 q hq
  have tR : ∀ p ∈ cR', δ ≤ p.2 0 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    dsimp only; rw [e0_time]; linarith [h2 q hq]
  have tA : ∀ p ∈ reC D.θ cL', 2 * δ ≤ p.2 0 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    dsimp only; rw [flip_time]; linarith [tL q hq]
  have tB : ∀ p ∈ reC D.θ cR', p.2 0 ≤ -δ := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    dsimp only; rw [flip_time]; linarith [tR q hq]
  have gL' : ∀ p ∈ cL', p.1 ∈ D.G := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact gL q hq
  have gR' : ∀ p ∈ cR', p.1 ∈ D.G := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact gR q hq
  have gA : ∀ p ∈ reC D.θ cL', p.1 ∈ D.G := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp); exact θG _ (gL' q hq)
  have oL' : OC cL' := OC.mv oL _
  have oR' : OC cR' := OC.mv oR _
  obtain ⟨r₀, hr₀, m₀, C₀, -, b₀⟩ := wordBdd hL s hc
  obtain ⟨r₁, hr₁, m₁, C₁, hC₁, b₁⟩ := wordBdd hL s (oL'.append (oL'.refl D.θ) fun p hp q hq => by linarith [tL p hp, tA q hq])
  obtain ⟨r₂, hr₂, m₂, C₂, hC₂, b₂⟩ := wordBdd hL s ((oR'.refl D.θ).append oR' fun p hp q hq => by linarith [tB p hp, tR q hq])
  obtain ⟨K₁, hK₁, k₁⟩ := P_mv (c • e0) m₁
  obtain ⟨K₂, hK₂, k₂⟩ := P_mv ((c - δ) • e0) m₂
  refine ⟨min (r₀ / 2) (min (δ / 2) (min r₁ r₂)), by positivity, max m₁ m₂, fun l => ?_⟩
  set r := min (r₀ / 2) (min (δ / 2) (min r₁ r₂)) with hr
  have le0 : r ≤ r₀ / 2 := min_le_left _ _
  have le1 : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have le2 : r ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have le3 : r ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hC0, hk⟩ := kern l δ hδ
  refine ⟨C * ((√C₁ * K₁ ^ cL.length) * (√C₂ * K₂ ^ cR.length)), fun u v hu hv => ?_⟩
  have nu : Near r cL' (mv (c • e0) u) := hu.mv _
  have nb : Near r cR' (mv ((c - δ) • e0) v) := hv.mv _
  have na := nu.refl D.θ
  set u' := mv (c • e0) u with hu'
  set b := mv ((c - δ) • e0) v with hb
  set a := reflW D.θ 0 u' with ha
  have ea : reflW D.θ 0 a = u' := reflW_reflW fun p hp => hC.theta_theta 0 _ (nu.label gL' p hp)
  obtain ⟨o1, v1⟩ := b₁ _ ((nu.append na).mono le2)
  obtain ⟨o2, v2⟩ := b₂ _ (((nb.refl D.θ).append nb).mono le3)
  have pa : FieldNodes.Positive a := positive_of o1 (na.time fun p hp => by linarith [tA p hp])
  have pb : FieldNodes.Positive b := positive_of o2 (nb.time fun p hp => by linarith [tR p hp])
  have ev : (fun t : ℝ => val s.S (u ++ mv (t • e0) v)) =ᶠ[𝓝 0] fun t : ℝ => val s.S (reflW D.θ 0 a ++ mv ((t + δ) • e0) b) := by
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| < r₀ / 2 := by
      have := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at this
      exact this.eventually_lt_const (by positivity)
    filter_upwards [this] with t ht
    have n1 : Near r₀ (cL ++ cR) (u ++ mv (t • e0) v) :=
      (hu.mono (by linarith)).append (hv.mv' (by rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs]; linarith))
    rw [ea, ← val_move hA hT s (b₀ _ n1).1 (c • e0), mv_append, Recon.Smooth.TC.mv_mv, hb, Recon.Smooth.TC.mv_mv, ← add_smul, ← add_smul]
    congr 4; ring_nf
  rw [ev.iteratedDeriv_eq, iteratedDeriv_comp_add_const l (fun t : ℝ => val s.S (reflW D.θ 0 a ++ mv (t • e0) b)) δ]
  beta_reduce
  rw [zero_add]
  refine (hk s a b pa pb (na.label gA) (nb.label gR')).trans ?_
  rw [ea]
  have q1 : √(val s.S (u' ++ a)).re ≤ √C₁ * (K₁ ^ cL.length * P (max m₁ m₂) u) := by
    refine sqrt_le hC₁ (mul_nonneg (by positivity) (P_nonneg _ _)) (((Complex.re_le_norm _).trans v1).trans (mul_le_mul_of_nonneg_left ?_ hC₁))
    rw [P_append]
    have : P m₁ u' ≤ K₁ ^ cL.length * P (max m₁ m₂) u := by
      rw [← hu.length]; exact (k₁ u).trans (mul_le_mul_of_nonneg_left (P_mono (le_max_left _ _) u) (by positivity))
    exact mul_le_mul this ((P_refl _ _ _).trans this) (P_nonneg _ _) ((P_nonneg _ _).trans this)
  have q2 : √(val s.S (reflW D.θ 0 b ++ b)).re ≤ √C₂ * (K₂ ^ cR.length * P (max m₁ m₂) v) := by
    refine sqrt_le hC₂ (mul_nonneg (by positivity) (P_nonneg _ _)) (((Complex.re_le_norm _).trans v2).trans (mul_le_mul_of_nonneg_left ?_ hC₂))
    rw [P_append]
    have : P m₂ b ≤ K₂ ^ cR.length * P (max m₁ m₂) v := by
      rw [← hv.length]; exact (k₂ v).trans (mul_le_mul_of_nonneg_left (P_mono (le_max_right _ _) v) (by positivity))
    exact mul_le_mul ((P_refl _ _ _).trans this) this (P_nonneg _ _) ((P_nonneg _ _).trans this)
  calc _ ≤ C * ((√C₁ * (K₁ ^ cL.length * P (max m₁ m₂) u)) * (√C₂ * (K₂ ^ cR.length * P (max m₁ m₂) v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul q1 q2 (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans q1)) hC0
    _ = _ := by ring

theorem generate_cut (hA : Basis R z D) (hT : LatticeTranslation R) (kern : TimeKernel R D) (s : Selection R) {k : ℕ} (V : Fin k → Label) (hV : ∀ i, V i ∈ D.G)
    {y : Fin k → E4} (hy : y ∈ Later (k := k)) (j : Fin k) (hL : LimitBdd R) : ∃ r > 0, ∃ m, CutBdd y r m (s.S k V) j e0 := by
  obtain ⟨c, δ, hδ, h1, h2⟩ := exists_wall hy j
  set cen : Cen := List.ofFn fun i => (V i, y i) with hcen
  have oc : OC cen := by unfold OC; rw [hcen, List.pairwise_ofFn]; exact fun a b l => hy a b l
  have g : ∀ p ∈ cen, p.1 ∈ D.G := fun p hp => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV i
  have mL : ∀ p ∈ cen.take j, ∃ i < j, p = (V i, y i) := fun p hp => by
    obtain ⟨n, hn, rfl⟩ := List.mem_take_iff_getElem.1 hp
    have hn' : n < j ∧ n < k := by rw [hcen, List.length_ofFn] at hn; exact lt_min_iff.1 hn
    exact ⟨⟨n, hn'.2⟩, hn'.1, by simp [hcen]⟩
  have mR : ∀ p ∈ cen.drop j, ∃ i ≥ j, p = (V i, y i) := fun p hp => by
    obtain ⟨n, hn, rfl⟩ := List.mem_drop_iff_getElem.1 hp
    have hn' : n + j < k := by simpa [hcen] using hn
    exact ⟨⟨j + n, by omega⟩, by simp [Fin.le_def], by simp [hcen]⟩
  obtain ⟨r, hr, m, h⟩ := cut_core hA hT hL kern s (cL := cen.take j) (cR := cen.drop j) (by rwa [List.take_append_drop])
    (fun p hp => g p (List.mem_of_mem_take hp)) (fun p hp => g p (List.mem_of_mem_drop hp)) hδ
    (fun p hp => by obtain ⟨i, hi, rfl⟩ := mL p hp; exact h1 i hi) (fun p hp => by obtain ⟨i, hi, rfl⟩ := mR p hp; exact h2 i hi)
  refine ⟨r, hr, m, fun l => ?_⟩
  obtain ⟨B, hB⟩ := h l
  refine ⟨B, fun f hf => ?_⟩
  have n := near_ofFn (V := V) hf
  have := hB _ _ (List.forall₂_take j n) (List.forall₂_drop j n)
  rw [← P_append, List.take_append_drop, P_ofFn] at this
  simp only [← cut_word, val_ofFn] at this
  exact this

end FixedWords

#print axioms FixedWords.cut_core
#print axioms FixedWords.generate_cut
