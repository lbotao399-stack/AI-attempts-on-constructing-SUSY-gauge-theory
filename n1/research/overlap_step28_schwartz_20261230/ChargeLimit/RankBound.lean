import ChargeLimit.VacuumRank
import ChargeLimit.FiniteLaw

/-! A numerical rank bound on the reference table forces any
dominated mixture of basic sectors to have at most that many distinct
ordered tables. The index space may be uncountable. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS

variable {k : ℕ} {ι : Type} {B : TestFamily}

lemma finite_independence [Fintype ι] {D : ι → Data} (hs : ∀ i, BasicData (D i))
    (hi : Function.Injective fun i => (D i).key) {v : ι → Fin k → ℂ}
    {a : B.Code → Fin k → ℂ} (he : ∀ i, ∀ w : B.Code,
      (D i).moment (B.decode w) = ∑ j, a w j * v i j) : LinearIndependent ℂ v := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun p hp i => ?_
  have hz : NullWeights D p := by
    intro w
    refine B.extend_word (fun u => ∑ i, p i * (D i).moment u = 0) ?_ ?_ w
    · intro u t l
      exact isClosed_eq (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hs j).regular.word_form l u t).continuous) continuous_const
    · intro b
      simp_rw [he _ b,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have hx : ∑ i, p i * v i j = 0 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
          congrFun hp j
      simp only [mul_left_comm (p _) (a b j),← Finset.mul_sum,hx,mul_zero]
  have hx := hz.isolate hs (D i).moment
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),if_pos rfl] at hx
  · exact hx
  · intro j _ hj
    exact if_neg fun h => hj (hi (key_eq.mpr ((agrees_iff (hs j).regular (hs i).regular).mpr h)))

theorem coordinate_independence {D : ι → Data} (hs : ∀ i, BasicData (D i))
    (hi : Function.Injective fun i => (D i).key) {v : ι → Fin k → ℂ}
    {a : B.Code → Fin k → ℂ} (he : ∀ i, ∀ w : B.Code,
      (D i).moment (B.decode w) = ∑ j, a w j * v i j) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro I p hp i hi'
  have hl : LinearIndependent ℂ (fun j : ↥I => v j.val) :=
    finite_independence (B:=B) (D:=fun j : ↥I => D j.val)
      (fun j => hs j.val) (hi.comp Subtype.val_injective) (a:=a) (fun j => he j.val)
  have hx : ∑ j : ↥I, p j.val • v j.val = 0 := (I.sum_coe_sort (fun j => p j • v j)).trans hp
  exact Fintype.linearIndependent_iff.mp hl (fun j => p j.val) hx ⟨i,hi'⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
    {b : Word → ℂ} {C : ℝ}

def AtMostTables (P : Measure S) (D : S → Data) (k : ℕ) : Prop :=
  ∃ U : Set (Observation → ℂ), U.Finite ∧ Nat.card U ≤ k ∧ ∀ᵐ s ∂P, (D s).key ∈ U

theorem AtMostTables.finite (h : AtMostTables P D k) : FiniteTables P D := by
  obtain ⟨U,hU,_,hu⟩ := h
  exact ⟨U,hU,hu⟩

theorem rank_bound (h : Dominates P (fun s => (D s).moment) b C)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hr : RankAtMost b k) :
    AtMostTables P D k := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨v,a,he⟩ := h.coordinates (hs.mono fun _ g => g.numbers.state) hr B
  let good (s : S) := BasicData (D s) ∧
    ∀ w : B.Code, (D s).moment (B.decode w) = ∑ i, a w i * v s i
  let U := {u : Observation → ℂ | ∃ s, good s ∧ (D s).key = u}
  choose r hg hh using fun u : ↥U => u.property
  have hi : Function.Injective (fun i => (D (r i)).key) := by
    intro i j h'
    exact Subtype.ext ((hh i).symm.trans (h'.trans (hh j)))
  have hl := coordinate_independence (B:=B) (D:=fun i => D (r i)) (v:=fun i => v (r i))
    (a:=a) (fun i => (hg i).1) hi (fun i => (hg i).2)
  haveI := hl.finite
  letI := Fintype.ofFinite (↥U)
  refine ⟨U,Set.finite_coe_iff.mp inferInstance,?_,(hs.and he).mono fun s g => ⟨s,g,rfl⟩⟩
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi,Fintype.card_fin] using
    hl.fintype_card_le_finrank

end ChargeLimit.Ordered
