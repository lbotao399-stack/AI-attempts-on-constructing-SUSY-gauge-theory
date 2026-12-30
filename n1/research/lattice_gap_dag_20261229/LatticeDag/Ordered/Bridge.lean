import LatticeDag.Bounds
import LatticeDag.Xi

/-!
# Ordered fields and the bridge "contact is lower"

The notes order the letters of each field by themselves: they remove the contractions between two gluinos of one field. `LatticeGap.Final` uses the plain
polynomials. Both give the same limit theories, because the contractions of one field are fields of lower dimension [#1884,
`n1/research/overlap_contact_is_lower_20261230`]. So the leaves about the lattice are stated for ordered fields, as in the notes (`FilledCellsO`, ...), and
`ContactIsLower` carries them to the plain fields. The transports here are proved.
-/

open Filter Topology GoT LatticeGap Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.BoundsSplit
noncomputable section
namespace LatticeDag.Ordered

variable {n : ℕ} [NeZero n]

/-! ## The order inside one field -/

/-- The part of `⟨ψ_i ψ_j⟩` that is the same for all link fields: `C` at one site. -/
def contact : Op n := charge

/-- A word without the contractions between its letters: `:ψ_i w: = ψ_i :w: - Σ_j (-1)^j C_{i w_j} :w without w_j:`. -/
def orderWord : List (Slot n) → Obs n
  | [] => 1
  | i :: l => FreeAlgebra.ι ℂ i * orderWord l -
      ∑ j : Fin l.length, ((-1) ^ j.val * contact i l[j]) • orderWord (l.eraseIdx j)
termination_by l => l.length
decreasing_by all_goals simp_wf <;> (have := List.length_eraseIdx_le l j; omega)

/-- One linear map, the same for all link fields. -/
def order : Obs n →ₗ[ℂ] Obs n :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) => orderWord l.toList) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap

variable {tr : Trajectory}

/-- The normalized expectation of a word in the ordered fields of `R`. -/
def wordO (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : Word) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U =>
    (w.map fun p => order (R.smear i N p.1 p.2 U) - algebraMap ℂ _ (z i N p.1 p.2)).prod

/-! ## The bridge -/

/-- At most `n` fields with labels in `𝓥`, inside the period box, at distance `δ`, test functions bounded by `M` in `C^r`. -/
structure Plain (tr : Trajectory) (i : ℕ) (𝓥 : Finset Label) (n r : ℕ) (δ M : ℝ) (w : Word) : Prop where
  len : w.length ≤ n
  label : ∀ p ∈ w, p.1 ∈ 𝓥
  inside : Inside tr i δ w
  norm : ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ M
  sep : w.Pairwise (Sep δ)

/-- **Bridge.** On each period the words of the ordinary fields `R`, `z` and of the ordered fields `R'`, `z'` have the same cutoff limit,
uniformly in the words. Only words with labels in `G`: outside `G` nothing is known about the scalars, and then the uniform statement can be false. -/
def ContactIsLower (G : Set Label) (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (R' : Renormalization tr)
    (z' : ℕ → ℕ → Label → Test → ℂ) : Prop :=
  ∃ r : Finset Label → ℕ, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (n : ℕ) (δ M η : ℝ), (∀ V ∈ 𝓥, V ∈ G) → 0 < δ → 0 < η →
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 n (r 𝓥) δ M w → ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ η

/-- The bridge for words of bounded length: the number `r` of derivatives may depend on the number `n` of fields. This is enough wherever the length of the word is fixed first. -/
def ContactIsLowerN (G : Set Label) (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (R' : Renormalization tr)
    (z' : ℕ → ℕ → Label → Test → ℂ) : Prop :=
  ∃ r : Finset Label → ℕ → ℕ, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (n : ℕ) (δ M η : ℝ), (∀ V ∈ 𝓥, V ∈ G) → 0 < δ → 0 < η →
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 n (r 𝓥 n) δ M w → ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ η

theorem ContactIsLower.bounded {R R' : Renormalization tr} {z z'} {G : Set Label} (h : ContactIsLower G R z R' z') : ContactIsLowerN G R z R' z' :=
  let ⟨r, h⟩ := h
  ⟨fun 𝓥 _ => r 𝓥, h⟩

instance {R R' : Renormalization tr} {z z'} {G : Set Label} : Coe (ContactIsLower G R z R' z') (ContactIsLowerN G R z R' z') := ⟨ContactIsLower.bounded⟩

/-- The bridge for words that fill the torus, mass 0. The words are those of `FilledCells`: at most `k` fields in each cell, so their number grows with the period. The number `r` of derivatives depends on
the labels, on `k`, on the cell and on the distance, but not on the period. The difference of the plain and the ordered word is at most 1; it does not have to be small, because `FilledCells` is only a bound.
As in `Filled`, a cell may be empty and each test function keeps the distance `δ` from the walls of its cell. The first good period may depend on the labels, `k`, `m` and `δ`. -/
def ContactFilled (a₀ : ℝ) (G : Set Label) (R : Renormalization (massless tr)) (z : ℕ → ℕ → Label → Test → ℂ) (R' : Renormalization (massless tr))
    (z' : ℕ → ℕ → Label → Test → ℂ) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ G) → 0 < m → 0 < δ → ∃ r : ℕ, ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * a₀) → ∀ᶠ N in atTop, ∀ w : Word,
    Filled 𝓥 k r δ (2 * m * a₀) δ (grid H) w → ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ 1

/-! ## The leaves of the notes, for ordered fields -/

/-- **Leaf B6, the filled torus, mass 0, ordered fields.** The expectation of a word with at most `k` fields in each cell of the torus is at most
`K^(number of cells)`. `K` depends on neither the period nor the cutoff. The notes prove it, conditional on the renormalization group estimates of U03 and U04; those are the open part. The plain
version `BoundsSplit.FilledCells` follows (`filledCells_of_ordered`); its steps `VacuumLower` and `FilledNumerator` are as in `Bounds.lean`.
Paper: OA `overlap_schedule_limits_dec26.md` §3 (2)-(7) with OA `overlap_schedule_common_dec26.md` §1 (3), at a finite cutoff as here; or OA
`overlap_schedule_operators_dec26.md` Proposition 1 (11), after the cutoff limit; conditional on the November manuscript. With the averaged scalar: #1913 §1 (paper, accepted conditionally in #1920).
Owner: upstream; Dot claimed it on #1686 on 2026-12-29.
Closest merged theorem: the audit of §3 (2)-(7) in #1757, on paper,
`post100_actual_physical_source27_20261230/B7/U1-1686-1713-actual-filled-every-cell-undivided-source-audit-dec30.md`; the unshifted cells of
`post100_actual_physical_source33_20261230/B7` are ours. -/
def FilledCellsO (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ → ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) → ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → ‖wordO D.R D.z i N w‖ ≤ K ^ (2 * H) ^ 4

/-- **Leaf B4, reflection positivity in the cutoff limit, mass 0, ordered fields.** For words in the positive half the matrix of the reflected products is positive up to an
error that tends to 0 with the cutoff. Nothing is claimed at a finite cutoff: the notes say that the overlap action has no such positivity.
Paper: OA `overlap_schedule_reflection_dec26.md` §1, Claim (1), and §5 (13), (14), for the planes `(k + 1/2) a₀`; here it is the coordinate plane 0. #1913 §2, Proposition 2
(paper, accepted conditionally in #1920): the limit at a fixed period is invariant under all real translations (Translations §3), so any plane is as good as another; this needs the averaged scalar of
Translations §2, and a further subsequence on which the functional before averaging converges too (Limits §2; Translations (9)). For the limit statement here that is no loss. Conditional on the November manuscript. Owner: nobody. Closest merged theorem: none for the overlap action. -/
def ReflectionPositiveO (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → Word),
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧ (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧
      (w s).Pairwise (Sep δ)) →
    ∀ (c : Fin n → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η

/-- **Leaf B7, comparison of the masses, ordered fields.** At a fixed period the words of `R`, with the gluino mass of `tr` and the scalar `z`, and the words of
the notes, with mass 0, have the same limit. The test functions are bounded, the mass is `a ρ` with `ρ` smaller than every power of the cutoff logarithm. The two renormalizations differ:
the one for `m > 0` has additional subtractions of lower dimension.
Paper: #1628 `mass_gap_d01_common_residual_trajectory_20261229/products.md` §4 (4) and `limits.md` §1; conditional.
Owner: D01. Closest merged theorem: that packet, on paper. No Lean. It is trivial if `tr` has mass 0 and the two renormalizations agree. -/
def MassComparisonO (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < ε → ∃ r : ℕ, ∀ᶠ i in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ N in atTop, ∀ w : Word, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
      ‖wordO R z i N w - wordO D.R D.z i N w‖ ≤ η

/-! ## The present leaves follow -/

/-- The notes' data with other polynomials and another scalar. -/
def swap (D : Notes tr) (R : Renormalization (massless tr)) (z : ℕ → ℕ → Label → Test → ℂ) : Notes tr :=
  { D with R := R, z := z }

theorem Filled.length_le {𝓥 : Finset Label} {k r : ℕ} {ε ℓ δ : ℝ} {B : Finset (Fin 4 → ℤ)} {w : Word}
    (h : Filled 𝓥 k r ε ℓ δ B w) : w.length ≤ B.card * k := by
  obtain ⟨c, h1, h2⟩ := h
  have := congrArg Multiset.card h2
  rw [Multiset.coe_card] at this
  rw [this, ← smul_eq_mul]
  have e : (∑ n ∈ B, (c n : Multiset Mark)).card = ∑ n ∈ B, (c n).length := by
    induction B using Finset.cons_induction with
    | empty => simp
    | cons a B ha ih => rw [Finset.sum_cons, Multiset.card_add, Finset.sum_cons, Multiset.coe_card]
                        congr 1
                        clear * -
                        induction B using Finset.cons_induction with
                        | empty => simp
                        | cons a B ha ih => rw [Finset.sum_cons, Multiset.card_add, Finset.sum_cons, Multiset.coe_card, ih]
  rw [e]
  exact Finset.sum_le_card_nsmul _ _ _ fun n hn => (h1 n hn).len

theorem Filled.norm {𝓥 : Finset Label} {k r : ℕ} {ε ℓ δ : ℝ} {B : Finset (Fin 4 → ℤ)} {w : Word}
    (h : Filled 𝓥 k r ε ℓ δ B w) : ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1 := by
  intro p hp
  obtain ⟨c, h1, h2⟩ := h
  have : p ∈ (w : Multiset Mark) := hp
  rw [h2, Finset.mem_sum] at this
  obtain ⟨n, hn, hp⟩ := this
  exact (h1 n hn).norm p hp

theorem Filled.mono_r {𝓥 : Finset Label} {k r r' : ℕ} {ε ℓ δ : ℝ} {B : Finset (Fin 4 → ℤ)} {w : Word} (hr : r ≤ r')
    (h : Filled 𝓥 k r' ε ℓ δ B w) : Filled 𝓥 k r ε ℓ δ B w := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun n hn => ⟨(h1 n hn).len, (h1 n hn).label, (h1 n hn).supp, fun p hp j hj => (h1 n hn).norm p hp j (hj.trans hr),
    (h1 n hn).sep⟩, h2⟩

/-- One `r` for each set of labels is enough for the filled words. -/
theorem ContactIsLower.filled {a₀ : ℝ} {G : Set Label} {R R' : Renormalization (massless tr)} {z z'} (h : ContactIsLower G R z R' z') : ContactFilled a₀ G R z R' z' := by
  obtain ⟨r, h⟩ := h
  intro 𝓥 k m δ h𝓥 hm hδ
  refine ⟨r 𝓥, ?_⟩
  filter_upwards [h, tr.side_lim.eventually_gt_atTop 0] with i h hs H hH
  have hℓ : 0 ≤ 2 * (m : ℝ) * a₀ := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * H) (not_le.1 hn).le
    linarith
  filter_upwards [h 𝓥 ((grid H).card * k) δ 1 1 h𝓥 hδ one_pos] with N h w hw
  exact h w ⟨Filled.length_le hw, fun p hp => by obtain ⟨_, _, q, _⟩ := hw.mem hp; exact q,
    BoundsSplit.inside hℓ hH subset_rfl hw, Filled.norm hw, BoundsSplit.Filled.sep hℓ hδ hw⟩

theorem filledCells_of_ordered {D : Notes tr} {R z}
    (hc : ContactFilled D.a₀ D.G R z D.R D.z) (h : FilledCellsO D) : FilledCells (swap D R z) := by
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨K, r, hK, h⟩ := h 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r', hc⟩ := hc 𝓥 k m δ h𝓥 hm hδ
  refine ⟨K + 1, max r r', by linarith, ?_⟩
  filter_upwards [h, hc, tr.side_lim.eventually_gt_atTop 0] with i h1 h2 hs H hH
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH; linarith
  filter_upwards [h1 H hH, h2 H hH] with N h3 h4 w hw
  have a := h3 w (Filled.mono_r (le_max_left _ _) hw)
  have b := h4 w (Filled.mono_r (le_max_right _ _) hw)
  have e : (2 * H) ^ 4 ≠ 0 := by positivity
  calc _ ≤ ‖wordO D.R D.z i N w‖ + ‖wordVal R z i N w - wordO D.R D.z i N w‖ := by
        have := norm_add_le (wordO D.R D.z i N w) (wordVal R z i N w - wordO D.R D.z i N w)
        rwa [add_sub_cancel] at this
    _ ≤ K ^ (2 * H) ^ 4 + 1 ^ (2 * H) ^ 4 := by rw [one_pow]; exact add_le_add a b
    _ ≤ _ := pow_add_pow_le (by linarith) zero_le_one e

/-- `MassComparison` from the bridge for words of bounded length. -/
theorem massComparison_of_words {D : Notes tr} {R R' : Renormalization tr} {z z'} {S y}
    (hR : ContactIsLowerN D.G R z R' z') (hD : ContactIsLowerN (tr := massless tr) D.G S y D.R D.z) (h : MassComparisonO R' z' D) :
    MassComparison R z (swap D S y) := by
  obtain ⟨r1, h1⟩ := hR
  obtain ⟨r2, h2⟩ := hD
  intro 𝓥 k ρ ε h𝓥 hε
  obtain ⟨r, h⟩ := h 𝓥 k ρ ε h𝓥 hε
  refine ⟨max r (max (r1 𝓥 k) (r2 𝓥 k)), ?_⟩
  filter_upwards [h, h1, h2, tr.side_lim.eventually_ge_atTop (2 * (ρ + ε))] with i h h1 h2 hs η hη
  filter_upwards [h (η / 3) (by linarith), h1 𝓥 k ε 1 (η / 3) h𝓥 hε (by linarith), h2 𝓥 k ε 1 (η / 3) h𝓥 hε (by linarith)]
    with N h h1 h2 w hw
  have ins : Inside tr i ε w := fun p hp x hx μ => by
    have a := hw.supp p hp hx
    rw [mem_closedBall_zero_iff] at a
    have b := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at b
    linarith
  have m : ∀ {s}, s ≤ max r (max (r1 𝓥 k) (r2 𝓥 k)) → ∀ p ∈ w, ∀ j ≤ s, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1 :=
    fun hs p hp j hj => hw.norm p hp j (hj.trans hs)
  have a := h w ⟨hw.len, hw.label, hw.supp, m (le_max_left _ _), hw.sep⟩
  have b := h1 w ⟨hw.len, hw.label, ins, m ((le_max_left _ _).trans (le_max_right _ _)), hw.sep⟩
  have c := h2 w ⟨hw.len, hw.label, ins, m ((le_max_right _ _).trans (le_max_right _ _)), hw.sep⟩
  have e : wordVal R z i N w - wordVal S y i N w = (wordVal R z i N w - wordO R' z' i N w) +
      (wordO R' z' i N w - wordO D.R D.z i N w) - (wordVal S y i N w - wordO D.R D.z i N w) := by ring
  change ‖wordVal R z i N w - wordVal S y i N w‖ ≤ η
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (wordVal R z i N w - wordO R' z' i N w) (wordO R' z' i N w - wordO D.R D.z i N w)
  change ‖wordVal S y i N w - wordO D.R D.z i N w‖ ≤ η / 3 at c
  linarith

theorem massComparison_of_ordered {D : Notes tr} {R R' : Renormalization tr} {z z'} {S y}
    (hR : ContactIsLowerN D.G R z R' z') (hD : ContactIsLower (tr := massless tr) D.G S y D.R D.z) (h : MassComparisonO R' z' D) :
    MassComparison R z (swap D S y) := massComparison_of_words hR hD.bounded h

/-- One word, any test functions. -/
theorem ContactIsLowerN.tendsto {R R' : Renormalization tr} {z z'} {G : Set Label} (hc : ContactIsLowerN G R z R' z') :
    ∀ᶠ i in atTop, ∀ (δ : ℝ) (w : Word), (∀ p ∈ w, p.1 ∈ G) → 0 < δ → Inside tr i δ w → w.Pairwise (Sep δ) →
      Tendsto (fun N => wordVal R z i N w - wordO R' z' i N w) atTop (𝓝 0) := by
  classical
  obtain ⟨r, hc⟩ := hc
  filter_upwards [hc] with i hc δ w hG hδ hi hs
  rw [Metric.tendsto_nhds]
  intro η hη
  let 𝓥 := (w.map Prod.fst).toFinset
  let M : ℝ := (w.map fun p : Mark => ∑ j ∈ Finset.range (r 𝓥 w.length + 1), SchwartzMap.seminorm ℂ 0 j p.2).sum
  have h0 : ∀ p : Mark, 0 ≤ ∑ j ∈ Finset.range (r 𝓥 w.length + 1), SchwartzMap.seminorm ℂ 0 j p.2 := fun p =>
    Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  filter_upwards [hc 𝓥 w.length δ M (η / 2) (fun V hV => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV); exact hG p hp) hδ (by linarith)] with N h
  have := h w ⟨le_rfl, fun p hp => List.mem_toFinset.2 (List.mem_map_of_mem hp), hi, fun p hp j hj => ?_, hs⟩
  · rw [dist_zero_right]; linarith
  · refine le_trans (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℂ 0 j p.2) (fun _ _ => apply_nonneg _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) ?_
    exact List.single_le_sum (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact h0 q) _
      (List.mem_map_of_mem (f := fun p : Mark => ∑ j ∈ Finset.range (r 𝓥 w.length + 1), SchwartzMap.seminorm ℂ 0 j p.2) hp)

/-- One word, any test functions. -/
theorem ContactIsLower.tendsto {R R' : Renormalization tr} {z z'} {G : Set Label} (hc : ContactIsLower G R z R' z') :
    ∀ᶠ i in atTop, ∀ (δ : ℝ) (w : Word), (∀ p ∈ w, p.1 ∈ G) → 0 < δ → Inside tr i δ w → w.Pairwise (Sep δ) →
      Tendsto (fun N => wordVal R z i N w - wordO R' z' i N w) atTop (𝓝 0) := hc.bounded.tendsto

theorem reflectionPositive_of_ordered {D : Notes tr} {R z}
    (hθ : ∀ μ, ∀ V ∈ D.G, D.θ μ V ∈ D.G) (hc : ContactIsLowerN (tr := massless tr) D.G R z D.R D.z) (h : ReflectionPositiveO D) : ReflectionPositive (swap D R z) := by
  filter_upwards [h, hc.tendsto] with i h hc μ δ hδ n w hw c η hη
  have t : ∀ s s', Tendsto (fun N => wordVal R z i N (reflW D.θ μ (w s) ++ w s') - wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))
      atTop (𝓝 0) := fun s s' => by
    obtain ⟨a1, a2, a3, a4⟩ := hw s
    obtain ⟨b1, b2, b3, b4⟩ := hw s'
    have in1 : Inside tr i δ (reflW D.θ μ (w s)) := fun p hp x hx ν => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      have := a2 q hq _ (reflT_supp hx) ν
      rw [BoundsSplit.flip_apply] at this
      split at this
      · rwa [abs_neg] at this
      · exact this
    refine hc δ _ (fun p hp => ?_) hδ (fun p hp => ?_) ?_
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        exact hθ _ _ (a1 q hq)
      · exact b1 p hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact in1 p hp
      · exact b2 p hp
    · refine List.pairwise_append.2 ⟨?_, b4, fun p hp q hq x hx y hy => ?_⟩
      · unfold reflW
        rw [List.pairwise_reverse, List.pairwise_map]
        refine a4.imp fun {p q} hpq x hx y hy => ?_
        have := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
        rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        have h1 := a3 p' hp' _ (reflT_supp hx)
        have h2 := b3 q hq y hy
        rw [BoundsSplit.flip_apply, if_pos rfl] at h1
        have := PiLp.norm_apply_le (x - y) μ
        rw [PiLp.sub_apply, Real.norm_eq_abs] at this
        refine le_trans ?_ this
        rw [le_abs]; right; linarith
  have t' : Tendsto (fun N => ∑ s, ∑ s', star (c s) * c s' * (wordVal R z i N (reflW D.θ μ (w s) ++ w s') -
      wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))) atTop (𝓝 0) := by
    have := tendsto_finset_sum Finset.univ fun s _ => tendsto_finset_sum Finset.univ fun s' _ => (t s s').const_mul (star (c s) * c s')
    simpa using this
  filter_upwards [h μ δ hδ n w hw c (η / 2) (by linarith), (Metric.tendsto_nhds.1 t') (η / 2) (by linarith)] with N h1 h2
  obtain ⟨t, h0, h1⟩ := h1
  refine ⟨t, h0, ?_⟩
  rw [dist_zero_right] at h2
  simp only [mul_sub, Finset.sum_sub_distrib] at h2
  have := norm_add_le (∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t)
    ((∑ s, ∑ s', star (c s) * c s' * wordVal R z i N (reflW D.θ μ (w s) ++ w s')) -
      ∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))
  rw [add_comm, sub_add_sub_cancel] at this
  change ‖∑ s, ∑ s', star (c s) * c s' * wordVal R z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η
  linarith

end LatticeDag.Ordered
