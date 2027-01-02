import TargetThinNull.Slots

/-! The test is split before taking the quotient. Each partial sum must still be insertable in the same gap. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetReconstruction.Periodic.WordN TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℕ → ℝ}
  {T : ℕ → Word V → ℂ} {W : Word V → ℂ} {v : V} {U : Set Space}
  {l : ℕ} {g : Fin l → Test} {f : Test} {L : List (Word V)} {P : Word V → Prop}

theorem partial_read (per : PeriodicLaws o d T) (lim : Limits T W)
    {q : Word V} (ok : ∀ t : Test, tsupport t ⊆ U → Disjoined ((v,t) :: q))
    (hg : ∀ j, tsupport (g j) ⊆ U) (I : Finset (Fin l)) :
    tsupport ⇑(∑ j ∈ I, g j) ⊆ U ∧
    W ((v, ∑ j ∈ I, g j) :: q) = ∑ j ∈ I, W ((v,g j) :: q) := by
  have a := laws per lim
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have z : tsupport (0 : Test) ⊆ U := by simp [tsupport,FunLike.coe_zero]
    have b := a.linear_test [] q 1 v 0 0 (ok _ z) (ok _ z)
    rw [one_smul,zero_add,one_mul] at b
    exact ⟨z,add_left_cancel (b.symm.trans (add_zero _).symm)⟩
  | insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih.2]
    refine ⟨(tsupport_add (⇑(g i)) (⇑(∑ j ∈ I, g j))).trans (Set.union_subset (hg i) ih.1),?_⟩
    simpa only [List.nil_append,one_smul,one_mul] using
      a.linear_test [] q 1 v (g i) (∑ j ∈ I, g j) (ok _ (hg i)) (ok _ ih.1)

theorem future_insert (v : V) (cp : IsCompact (closure U)) (ab : above U)
    {w : Word V} (s : future w ∧ Beside U w) (b : tsupport f ⊆ U) :
    future ((v,f) :: w) :=
  inside_future ab s.1 s.2 (TargetGenerationWords.single (M := ⊤) (v := v)
    (cp.of_isClosed_subset (isClosed_tsupport f) (b.trans subset_closure)) b Submodule.mem_top)

end
end TargetThinNull

#print axioms TargetThinNull.partial_read
#print axioms TargetThinNull.future_insert
