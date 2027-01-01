import NullTwist.Switch

/-! Glue the switches along the dimension filtration. The constructed map agrees with one map in the exterior algebra at every cutoff and with the other map literally on each fixed label eventually. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R S : Renormalization tr} {F G H K : Fam}

theorem same.plus (a : same tr F G) (b : same tr H K) : same tr (F + H) (G + K) := by
  intro i N γ U x
  simp only [Pi.add_apply,Finsupp.add_apply,map_add,a i N γ U x,b i N γ U x]

theorem eventuallyRaw.plus (a : eventuallyRaw F G) (b : eventuallyRaw H K) :
    eventuallyRaw (F + H) (G + K) := by
  filter_upwards [a,b] with i r s
  filter_upwards [r,s] with N t u
  simp only [Pi.add_apply,t,u]

theorem patch (h : ∀ V, fam S V - fam R V ∈ tails tr) :
    ∃ T : Renormalization tr, Equivalent T R ∧ ∀ V, eventuallyRaw (fam T V) (fam S V) := by
  let M := switchMap R S
  choose p hp _ _ using split_filtration
  have pdim : ∀ k n, ∀ V ∈ Label.dim n, p k V ∈ Label.dim n := by
    intro k n V hv
    rcases le_total k n with e | e
    · exact dim_mono e ((hp k).1 V)
    · rwa [(hp k).2 V (dim_mono e hv)]
  have ren : ∀ k, IsRen tr (glued M p k) := by
    intro k
    induction k with
    | zero => exact isRen_switch 0
    | succ k ih =>
      intro n V hv
      exact (ih n _ (pdim k n V hv)).add
        (isRen_switch (R := R) (S := S) (k + 1) n _ (sub_mem hv (pdim k n V hv)))
  have step : ∀ k, ∀ V ∈ Label.dim (0 + k), glued M p (k + 1) V = glued M p k V := by
    intro k V hv
    rw [zero_add] at hv
    rw [glued_succ,(hp k).2 V hv,sub_self,map_zero,add_zero]
  have matchAt : ∀ k, ∀ V ∈ Label.dim k, same tr (glued M p k V) (fam R V) ∧
      eventuallyRaw (glued M p k V) (fam S V) := by
    intro k
    induction k with
    | zero => exact fun V hv => ⟨switch_same 0 V hv, switch_raw h 0 V⟩
    | succ k ih =>
      intro V hv
      have old := ih _ ((hp k).1 V)
      have rest := sub_mem hv (pdim k _ V hv)
      have a := old.1.plus (switch_same (R := R) (S := S) (k+1) _ rest)
      have b := old.2.plus (switch_raw h (k+1) (V - p k V))
      rw [← map_add,add_sub_cancel] at a b
      rw [glued_succ]
      exact ⟨a,b⟩
  obtain ⟨Q,hQ⟩ := exists_glue 0 _ step
  simp only [zero_add] at hQ
  have hr : IsRen tr Q := by
    intro n V hv
    rw [hQ n V hv]
    exact ren n n V hv
  obtain ⟨T,rfl⟩ := hr.exists_ren
  have both (V : Label) : same tr (fam T V) (fam R V) ∧
      eventuallyRaw (fam T V) (fam S V) := by
    obtain ⟨k,hv⟩ := exists_dim V
    rw [hQ k V hv]
    exact matchAt k V hv
  exact ⟨T,fun V => (both V).1,fun V => (both V).2⟩

end NullTwist

#print axioms NullTwist.same.plus
#print axioms NullTwist.eventuallyRaw.plus
#print axioms NullTwist.patch
