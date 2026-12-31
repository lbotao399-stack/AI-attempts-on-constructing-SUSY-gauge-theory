import ChargeLimit.LongPair
import ChargeLimit.AxialRank
import ChargeLimit.AxialComparison

/-! One cofinal lattice family, the same conjugate bilinear pair
at two scales, and the supplied rank and Ward hypotheses. The rank
is a hypothesis about the vacuum quotient, not about the number of
input theories. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Ordered
open GNS Physical Tubes

variable {L : Regulators} {g : Test}

lemma single_odd (f : Test) : OddProduct (singleWord f) := by
  refine ⟨?_,⟨0,rfl⟩⟩
  intro e he
  rw [singleWord,List.mem_singleton] at he
  simp [he,Paper.Field.fermionic]

theorem AggregateLimit.axial (h : AggregateLimit L 2) (hp : Finite.Protected L)
    (hg : Before g) (ho : RankAtMost L.table.moment 1 ∨ LongPair L g) : AxialLimit L := by
  refine ⟨h.converges,hp,h.regular,h.spectral,?_⟩
  apply (axial_projection_iff h.spectral (axial_zeros hp h.converges)).mp
  exact ho.imp_right fun hl => ⟨h.rank,_,single_compact hg,single_odd _,(h.long_pair hg).mp hl⟩

theorem LongPair.two (he : LongPair L g) (h : AggregateLimit L 2) (hp : Finite.Protected L)
    (hg : Before g) (A : Split L.table.moment 2) :
    A.Broken ∧ ∀ i, A.M i (singleWord g) ≠ 0 := by
  have ha := h.axial hp hg (.inr he)
  have ht := (h.long_pair hg).mp he
  rw [A.vanishes (compact_ket (single_compact hg))] at ht
  simp only [read_ket] at ht
  obtain ⟨j,hj⟩ := not_forall.mp ht
  have hn (i : Fin A.n) : A.M i (singleWord g) ≠ 0 := by
    rcases A.two_signs ha.frame ha.zeros (single_odd g) i j with he' | he'
    · exact he'.symm ▸ hj
    rw [he']
    exact neg_ne_zero.mpr hj
  refine ⟨?_,hn⟩
  exact (A.dichotomy ha.frame ha.zeros).resolve_left (fun hs =>
    hj (by rw [(hs.2 j).2,ha.zeros _ (single_odd g)]))

/-- A sufficient scalar input on the actual finite lattice family.
If the quotient already has rank at most one, the long-range lower
bound is unnecessary. -/
def TwoScaleConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (g : Test), AggregateLimit L 2 ∧ Finite.Protected L ∧
    Before g ∧ (∫ x, g x) ≠ 0 ∧
    (RankAtMost L.table.moment 1 ∨ LongPair L g) ∧
    PairWindow L g 2 ∧ Passes B (measurements B L.table)

theorem two_scales_suffice (B : TestFamily) :
    TwoScaleConstruction B → Paper.SuperYangMills := by
  rintro ⟨L,g,h,hp,hg,hi,ho,hw,hz⟩
  exact (h.axial hp hg ho).construct B hg hi (by norm_num) hw hz

theorem two_scales_free (B : TestFamily) (h : AggregateLimit L 2) (hp : Finite.Protected L)
    (hg : Free.Probe g) (ho : RankAtMost L.table.moment 1 ∨ LongPair L g)
    {r z : ℕ → ℝ} (hm : Free.Matched r z) (hs : Free.PairComparison L g r z)
    (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  Free.construct_pair B (h.axial hp hg.toBefore ho) hg hm hs hw

end ChargeLimit.Ordered
