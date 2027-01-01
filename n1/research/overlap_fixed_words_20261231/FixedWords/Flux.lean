import FixedWords.Ball
import LatticeDag.Energy.Flux

/-! Passage to the physical flux using only two fixed words, following Energy.Flux. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open scoped Topology SchwartzMap
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Energy

variable {tr : Trajectory}

theorem near_generators {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (b : Basis R z D) {f : Fin 2 → Test} (hf : Sp f)
    (V : Fin 2 → Label) (hV : ∀ j, V j ∈ D.G) : Near R D f V := by
  classical
  choose 𝓦 h1 h2 h3 using fun j => b.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  have h𝓥 : ∀ W ∈ 𝓥, W ∈ D.G := fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj
  obtain ⟨ε, hε, sep⟩ := sep_dist (hf.1 0) (hf.2 0 1 (by decide))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ := by
    obtain ⟨ρ, h⟩ := ((isCompact_iUnion fun j => (hf.1 j).isCompact).isBounded.subset_closedBall (0 : E4))
    exact ⟨ρ, fun j => (subset_iUnion (fun j => tsupport (f j)) j).trans h⟩
  obtain ⟨K, r, hK, hb⟩ := word_limit b.grid b.conventions b.translation b.reflection b.each b.mass 𝓥 h𝓥
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) 2 ρ ε hε
  obtain ⟨r', hm⟩ := b.mass 𝓥 2 ρ ε h𝓥 hε
  set R' := max r r'
  set t : Fin 2 → ℝ := fun j => (norms R').sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + 1 with ht
  have t0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms R').sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  let g : Fin 2 → Test := fun j => ((t j)⁻¹ : ℂ) • f j
  have hs : ∀ j, tsupport (g j) ⊆ tsupport (f j) := fun j => closure_mono fun x hx h => hx (by simp [g, h])
  have hg : f = fun j => (t j : ℂ) • g j := by
    funext j
    simp only [g]
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (t0 j).ne'), one_smul]
  have unit : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) :=
    { len := by simp [BoundsSplit.word]
      label := fun p hp => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV𝓥 j
      supp := fun p hp => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact (hs j).trans (hρ j)
      norm := fun p hp q hq => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        simp only [g]
        rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (t0 j).le, inv_mul_le_one₀ (t0 j)]
        exact (le_norms hq _).trans (by simp only [t]; linarith)
      sep := by
        unfold BoundsSplit.word
        rw [List.pairwise_ofFn]
        intro j j' hj x hx y hy
        have e0 : j = 0 := by omega
        have e1 : j' = 1 := by omega
        subst e0 e1
        exact sep x (hs 0 hx) y (hs 1 hy) }
  have ew : BoundsSplit.word V g = [(V 0, g 0), (V 1, g 1)] := by simp [BoundsSplit.word, List.ofFn_succ]
  have s1 : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) [(V 0, g 0)] := unit.sublist (by rw [ew]; simp)
  have s2 : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) [(V 1, g 1)] := unit.sublist (by rw [ew]; simp)
  rw [ew] at unit
  refine ⟨(∏ j, t j) * (K + K * K), mul_nonneg (Finset.prod_nonneg fun j _ => (t0 j).le) (by positivity), ?_⟩
  filter_upwards [hb, hm] with i hb hm
  have big : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal R z i N w‖ ≤ K := fun hw =>
    hb _ (hw.mono (le_max_left _ _) subset_rfl)
  have small : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w →
      Tendsto (fun N => wordVal R z i N w - wordVal D.R D.z i N w) atTop (𝓝 0) := fun {w} hw => by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hm (η / 2) (by positivity)] with N hN
    rw [dist_zero_right]
    linarith [hN w (hw.mono (le_max_right _ _) subset_rfl)]
  have sc : ∀ R₀ : Renormalization tr, ∀ N, R₀.corr i N V f = (∏ j, (t j : ℂ)) * R₀.corr i N V g := fun R₀ N => by
    conv_lhs => rw [hg]
    exact corr_scale R₀ i N V _ g
  have sc' : ∀ N, D.R.corr i N V f = (∏ j, (t j : ℂ)) * D.R.corr i N V g := fun N => by
    conv_lhs => rw [hg]
    exact corr_scale D.R i N V _ g
  constructor
  · filter_upwards [big unit, big s1, big s2] with N h0 h1 h2
    rw [sc, norm_mul, norm_prod, corr_two R z]
    have e : ∏ j, ‖(t j : ℂ)‖ = ∏ j, t j := Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (t0 j).le]
    rw [e]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h0 ?_)) (Finset.prod_nonneg fun j _ => (t0 j).le)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hK
  · have bd : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w →
        IsBoundedUnder (· ≤ ·) atTop fun N => ‖wordVal R z i N w‖ := fun hw => ⟨K, eventually_map.2 (big hw)⟩
    have l1 := (small s1).zero_mul_isBoundedUnder_le (bd s2)
    have l2 := (small s2).zero_mul_isBoundedUnder_le (bd s1)
    have l3 := (small s1).mul (small s2)
    have l := (((small unit).sub (l1.add l2)).add l3).const_mul (∏ j, (t j : ℂ))
    simp only [mul_zero, add_zero, sub_zero] at l
    refine l.congr fun N => ?_
    rw [sc, sc', corr_two R z, corr_two D.R D.z]
    ring

theorem near_fields {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (b : Basis R z D) {f : Fin 2 → Test} (hf : Sp f) :
    ∀ V : Fin 2 → Label, Near R D f V := by
  classical
  refine multi_ind _ D.G b.conventions.span (near_generators b hf) ?_ ?_ ?_
  · intro V a
    have h : ∀ {tr : Trajectory} (R : Renormalization tr) i N, R.corr i N (update V a 0) f = 0 := fun R i N => by
      have := corr_smul_left R i N V f a 0 0
      rwa [zero_mul, smul_zero] at this
    exact ⟨0, le_rfl, Eventually.of_forall fun i => ⟨Eventually.of_forall fun N => by rw [h, norm_zero], by simp [h]⟩⟩
  · rintro V a x y ⟨A, hA, hx⟩ ⟨A', hA', hy⟩
    refine ⟨A + A', add_nonneg hA hA', ?_⟩
    filter_upwards [hx, hy] with i hx hy
    constructor
    · filter_upwards [hx.1, hy.1] with N h1 h2
      rw [corr_add_left]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · have := hx.2.add hy.2
      rw [add_zero] at this
      refine this.congr fun N => ?_
      rw [corr_add_left, corr_add_left]; ring
  · rintro V a c x ⟨A, hA, hx⟩
    refine ⟨‖c‖ * A, by positivity, ?_⟩
    filter_upwards [hx] with i hx
    constructor
    · filter_upwards [hx.1] with N h1
      rw [corr_smul_left, norm_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    · have := hx.2.const_mul c
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      rw [corr_smul_left, corr_smul_left]; ring

variable {P : Programme} {n : Names}

theorem flux_formula {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (b : Basis P.R z D) (h : FluxFormula D n) : BoxFlux P n := by
  obtain ⟨κ, C, U, Ub, hκ, hU, hUb, h⟩ := h
  refine ⟨κ, C, hκ, fun μ α α' h₁ g cg pl ε hε => ?_⟩
  have t : Tiny fun i N => ∑ ν, (P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h₁, g] - D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g]) :=
    tiny_sum _ fun ν _ => tiny_labels (near_fields b (separated cg pl ν)) (hUb ν α') (hU μ α)
  filter_upwards [h μ α α' h₁ g cg pl, t (ε / 2) (by positivity)] with i h t r e r0 hr he
  have l := h r e r0 hr he
  filter_upwards [t, (tendsto_iff_norm_sub_tendsto_zero.1 l).eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)] with N t l
  rw [Finset.sum_sub_distrib] at t
  have := norm_add_le (∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h₁, g] - ∑ ν, D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g])
    (∑ ν, D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g] - κ i * e * tm μ α α' * ∫ x, g x)
  rw [sub_add_sub_cancel] at this
  linarith

end FixedWords

#print axioms FixedWords.near_generators
#print axioms FixedWords.near_fields
#print axioms FixedWords.flux_formula
