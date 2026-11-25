-- SPDX-License-Identifier: Apache-2.0
import CalibrationBasis
import YM.TraceExtension.WilsonTrace

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Filter Table OPE OPE.Orbits
open scoped BigOperators Topology Classical

variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}
    (F : Spec.Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    {I J : Type} [Fintype I] [Fintype J] {d : I → ℕ} {e : J → ℕ}

private lemma clear_inj {o : E4} {y : J → E4} {δ : ℝ} (hδ : 0 < δ)
    (h : ClearOf o y δ) : Injective (beside (sole o) y) := by
  refine beside_distinct.mpr ⟨injective_of_subsingleton _, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hle := h.spread i j hne
    rw [hij, sub_self, norm_zero] at hle
    exact hδ.not_ge hle
  · intro u j he
    have hle := h.openSpace j
    change o = y j at he
    rw [he, sub_self, norm_zero] at hle
    exact hδ.not_ge hle

include F in
/-- On a separated exterior word the quotient-field product is the raw word
read by the original mixed hierarchy. -/
private lemma raw_word_whole (w : Exterior C.book) (x : I → E4) (a : Labels S d)
    (hx : Injective (beside x (bearing w))) :
    Prescription.reading S x (names a) 0 w = whole S x a (bearing w) (fields S w) := by
  unfold Prescription.reading
  simp only [sub_zero, if_pos hx]
  rw [whole_observed]
  have ht (q : I ⊕ Fin w.n) :
      S.classTokens (beside (names a) w.letter q) =
      S.classTokens (beside (names a) (names (fields S w)) q) := by
    rcases q with q|q
    · rfl
    · simp only [beside_right, names, fields, expo]
      change (⟨_, S.project _ _⟩ : S.Tag) = (⟨_, S.project _ _⟩ : S.Tag)
      erw [S.rep]
      rfl
  unfold observe worded
  rw [S.readAt, S.readAt, ← S.at_project S F.room.kernel.laws.toSymmetric
    (fun _ => le_rfl) (runs_conf.mpr hx), ← S.at_project S F.room.kernel.laws.toSymmetric
    (fun _ => le_rfl) (runs_conf.mpr hx)]
  exact congr_arg (S.useAt S _) (funext fun q => ht (runNames (I ⊕ Fin w.n) q))

include F in
private lemma word_upon (w : Exterior C.book) (field : S.Field 4) :
    upon S 4 0 (bearing w) (fields S w) field = S.spectra 4 field w := by
  have h := raw_word_whole F w (sole (0 : E4))
    (sole field : Labels S (fun _ : Unit => 4)) (bearing_clear w)
  change whole S (sole 0) (sole field : Labels S (fun _ : Unit => 4)) _ _ = _
  rw [← h]
  change Prescription.reading S (sole 0) (sole ⟨4, S.representative 4 field⟩) 0 w = _
  rw [Prescription.one_test 4 w _ F.room.kernel, S.rep]

private lemma word_room (w : Exterior C.book) : ∃ δ : ℝ, 0 < δ ∧ ClearOf 0 (bearing w) δ := by
  obtain ⟨_, hi, hn⟩ := beside_distinct.mp (bearing_clear w)
  have small (v : ℝ) (hv : 0 < v) : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ v :=
    (ge_mem_nhds hv).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin w.n, r ≤ ‖(0 : E4) - bearing w i‖ :=
    eventually_all.mpr fun i => small _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hn () i)))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : Fin w.n, i ≠ j → r ≤ ‖bearing w i - bearing w j‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
      small _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne h)))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨δ, hd, h₁, h₂⟩ := (Filter.Eventually.and hpos (Filter.Eventually.and h₁ h₂)).exists
  exact ⟨δ, hd, h₁, h₂⟩

private lemma close_word_inj (w : Exterior C.book) {x : I → E4} {r δ : ℝ}
    (hc : ClearOf 0 (bearing w) δ)
    (hr : 0 < r) (hlt : r < δ) (hx : WithinRoom r 1 1 x 0) :
    Injective (beside x (bearing w)) := by
  have hi := beside_distinct.mp (bearing_clear w)
  refine beside_distinct.mpr ⟨?_, hi.2.1, ?_⟩
  · intro i j he
    by_contra hn
    have h := hx.spaced i j hn
    rw [he, sub_self, norm_zero, one_mul] at h
    exact hr.not_ge h
  · intro i j he
    have h := hx.span i
    rw [he, sub_zero, one_mul] at h
    have k := hc.openSpace j
    simp only [zero_sub, norm_neg] at k
    exact (not_le_of_gt hlt) (k.trans h)

/-- The actual mixed raw separated-word kernel tests the common packet with
its own spectral row; its error uses the original OPE reader. -/
private lemma reference_error (h : Nonperturbative.Headline.SeparatedOPE F Q)
    (w : Exterior C.book) (a : Labels S d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : I → E4, WithinRoom r 1 1 x 0 →
      ‖Prescription.reading S x (names a) 0 w - S.spectra 4 (Q.packet 4 x a 0) w‖ ≤
        r ^ ((4 : ℝ) + 1 - weight d - ε) := by
  obtain ⟨δ, hd, hc⟩ := word_room w
  filter_upwards [h.remainder a (fields S w) (M := 1) (η := 1)
    zero_le_one zero_lt_one hd he 4,
    (gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hbound hr hpos
  intro x hx
  rw [raw_word_whole F w x a (close_word_inj w hc hpos hr hx), ← word_upon F w]
  have hp := packet_read F Q x 0 a (bearing w) (fields S w) none 4 (bearing_clear w)
  change upon S 4 0 (bearing w) (fields S w) (Q.packet 4 x a 0) = _ at hp
  rw [hp]
  exact hbound x 0 (bearing w) hx hc none

/-- The 22 actual mixed raw kernels cancel the degree-four packet of two
centered physical stress traces in every phase at fixed separated spectators. -/
theorem calibrated_centered_trace_remainder (hg : G.Simple)
    (h : Nonperturbative.Headline.SeparatedOPE F Q) :
    ∃ words : Fin 22 → Exterior C.book,
      ∀ (s : Viewers F) (y : J → E4) (b : Labels S e) (δ : ℝ),
        0 < δ → ClearOf 0 y δ → ∃ c : Fin 22 → ℂ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : Fin 2 → E4, WithinRoom r 1 1 x 0 →
          ‖whole (d := fun _ : Fin 2 => 4) (spectator F s) x (fun _ : Fin 2 => TraceExtension.center F) y b -
            ∑ i : Fin 22, c i * Prescription.reading S x
              (names (d := fun _ : Fin 2 => 4) (fun _ => TraceExtension.center F)) 0 (words i)‖ ≤
          (1 + ∑ i : Fin 22, ‖c i‖) * r ^ ((-3 : ℝ) - ε) := by
  obtain ⟨words, span⟩ := physical_degree_four_calibration F hg
  refine ⟨words, ?_⟩
  intro s y b δ hd hc
  obtain ⟨c, calibrate⟩ := span (upon (spectator F s) 4 0 y b)
  refine ⟨c, ?_⟩
  intro ε he
  let a : Labels S (fun _ : Fin 2 => 4) := fun _ => TraceExtension.center F
  have hw : weight (fun _ : Fin 2 => 4) = 8 := by norm_num [weight, Fin.sum_univ_two]
  have hexp : (4 : ℝ) + 1 - weight (fun _ : Fin 2 => 4) - ε = -3 - ε := by rw [hw]; ring
  filter_upwards [h.remainder a b (M := 1) (η := 1) zero_le_one zero_lt_one hd he 4,
    eventually_all.mpr (fun i : Fin 22 => reference_error F Q h (words i) a he)]
    with r ht href
  intro x hx
  let packet := Q.packet 4 x a 0
  let K := fun i : Fin 22 => Prescription.reading S x (names a) 0 (words i)
  let v := fun i : Fin 22 => S.spectra 4 packet (words i)
  let z := whole (spectator F s) x a y b
  have target : ‖z - ∑ i : Fin 22, c i * v i‖ ≤ r ^ ((-3 : ℝ) - ε) := by
    rw [← hexp, ← calibrate packet, packet_read F Q x 0 a y b s 4 (clear_inj hd hc)]
    exact ht x 0 y hx hc s
  have refs (i : Fin 22) : ‖v i - K i‖ ≤ r ^ ((-3 : ℝ) - ε) := by
    rw [norm_sub_rev, ← hexp]
    exact href i x hx
  change ‖z - ∑ i : Fin 22, c i * K i‖ ≤ _
  calc
    _ = ‖(z - ∑ i : Fin 22, c i * v i) + ∑ i : Fin 22, c i * (v i - K i)‖ := by
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
      abel
    _ ≤ ‖z - ∑ i : Fin 22, c i * v i‖ + ∑ i : Fin 22, ‖c i * (v i - K i)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ r ^ ((-3 : ℝ) - ε) + ∑ i : Fin 22, ‖c i‖ * r ^ ((-3 : ℝ) - ε) := by
      apply add_le_add target
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (refs i) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, add_mul, one_mul]

end YM.OctoberReview
#print axioms YM.OctoberReview.calibrated_centered_trace_remainder
