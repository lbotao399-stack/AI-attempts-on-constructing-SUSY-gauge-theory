-- SPDX-License-Identifier: Apache-2.0
import YM.Nonperturbative.HeadlineSpec
import YM.UVNext.FREE_STRESS_CERTIFICATE.Size

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Filter Table OPE OPE.Orbits
open scoped BigOperators Topology
variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}
    (F : Spec.Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    {I J : Type} [Fintype I] [Fintype J] {d : I → ℕ} {e : J → ℕ}

/-- The degree-three packet of the physical reader has one scalar coordinate.
Its coefficient is fixed before choosing the phase or any exterior fields. -/
theorem grade_three_packet_scalar (hg : G.Simple) (x : I → E4) (a : Labels S d) (o : E4) :
    ∃ z : ℂ, Q.packet 3 x a o = z • S.unit 3 := by
  obtain ⟨_, compare⟩ := F.phase.transport.comparator
  obtain ⟨equiv, _, _⟩ := compare 3
  have rank : Module.finrank ℂ (S.Field 3) = 1 :=
    equiv.finrank_eq.trans (UVNext.FreeStress.dim_before _ hg (by decide))
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (S.unit 3)
    (S.alive 3 F.room.kernel.laws)).1 rank (Q.packet 3 x a o)
  exact ⟨z, hz.symm⟩

/-- Any such scalar coordinate factors out of the actual truncated physical
correlator in each phase and on the unselected table. -/
theorem grade_three_truncated (x : I → E4) (a : Labels S d) (o : E4)
    {z : ℂ} (hz : Q.packet 3 x a o = z • S.unit 3)
    (s : Viewers F) (y : J → E4) (b : Labels S e) (hy : Injective (beside (sole o) y)) :
    trunc (spectator F s) F Q 3 x o a y b = z * observe (spectator F s) y (names b) := by
  classical
  have ht := (spectate F s).laws
  have hs := spectate_respects F s
  rw [← packet_read F Q x o a y b s 3 hy, hz, map_smul, smul_eq_mul]
  congr 1
  rw [upon_observe 3 b (spectate F s) hs hy]
  change observeOne S (spectator F s) o y (names b) 3 (S.project 3 (C.book.scalar 3)) = _
  rw [projectedOne _ _ _ _ ht.toSymmetric hs hy]
  exact local_one_mem _ 3 (names b) y ht hy

/-- After all lower grades have been assembled, a single tested scalar gives
the separated OPE through grade three for all spectator positions and phases. -/
theorem grade_three_factorization (hg : G.Simple) (h : Nonperturbative.Headline.SeparatedOPE F Q)
    (a : Labels S d) (b : Labels S e) {M η c ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → E4) (o : E4), WithinRoom r M η x o →
      ∃ z : ℂ, Q.packet 3 x a o = z • S.unit 3 ∧
        ∀ (y : J → E4), ClearOf o y c → ∀ s : Viewers F,
          ‖whole (spectator F s) x a y b - z * observe (spectator F s) y (names b)‖ ≤
          r ^ (4 - weight d - ε) := by
  filter_upwards [h.remainder a b hM hη hc hε 3] with r bound
  intro x o hx
  obtain ⟨z, hz⟩ := grade_three_packet_scalar F Q hg x a o
  refine ⟨z, hz, fun y hy s => ?_⟩
  have hi : Injective (beside (sole o) y) := by
    refine beside_distinct.mpr ⟨injective_of_subsingleton _, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hle := hy.spread i j hne
      rw [hij, sub_self, norm_zero] at hle
      exact hc.not_ge hle
    · intro u j he
      have hle := hy.openSpace j
      change o = y j at he
      rw [he, sub_self, norm_zero] at hle
      exact hc.not_ge hle
  rw [← grade_three_truncated F Q x a o hz s y b hi]
  exact_mod_cast bound x o y hx hy s
end YM.OctoberReview

#print axioms YM.OctoberReview.grade_three_packet_scalar
#print axioms YM.OctoberReview.grade_three_truncated
#print axioms YM.OctoberReview.grade_three_factorization
