import ChargeLimit.RowCalibration

/-! One countable set of formal sums tests any closed condition on a
linear image whose word evaluations are separately continuous. This
also works in graph norms, without assuming an operator is bounded. -/
noncomputable section
open Paper Set
namespace ChargeLimit.Physical.TestFamily
open Ordered GNS
variable (B : TestFamily)

abbrev Trial := Finset B.Code × ℕ

lemma trial_countable : Countable B.Trial := by unfold Trial; infer_instance

def scalars (s : Finset B.Code) : ℕ → (↥s → ℂ) :=
  (TopologicalSpace.exists_dense_seq (↥s → ℂ)).choose

lemma scalars_dense (s : Finset B.Code) : DenseRange (B.scalars s) :=
  (TopologicalSpace.exists_dense_seq (↥s → ℂ)).choose_spec

def trial (i : B.Trial) : Formal := ∑ j : ↥i.1, B.scalars i.1 i.2 j • ket (B.decode j.val)

lemma compact_trial (i : B.Trial) : B.trial i ∈ compactSums :=
  compactSums.sum_mem fun _ _ => compactSums.smul_mem _ (compact_ket (B.compact _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem transfer (A : Formal →ₗ[ℂ] E)
    (hc : ∀ (a b : Word) (l : Paper.Field), Continuous fun f => A (ket (a ++ (l,f)::b)))
    {S : Set E} (hs : IsClosed S) (ht : ∀ i : B.Trial, A (B.trial i) ∈ S) (v : Formal) :
    A v ∈ S := by
  let g := fun j => A (ket (B.decode j))
  let U := Submodule.span ℂ (range g)
  have hu : (U : Set E) ⊆ S := by
    intro y hy
    obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    let L := fun z : ↥a.support → ℂ => ∑ i : ↥a.support, z i • g i.val
    have hl : Continuous L :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    have he : a.sum (fun j c => c • g j) = L (fun i => a i.val) := by
      exact (Finset.sum_attach _ (fun i => a i • g i)).symm
    rw [he]
    refine (B.scalars_dense a.support).induction_on (fun i => a i.val) (hs.preimage hl) fun n => ?_
    change L _ ∈ S
    simpa only [L,trial,g,map_sum,map_smul] using ht (a.support,n)
  have hw : ∀ w : Word, A (ket w) ∈ U.topologicalClosure :=
    B.extend_word _ (fun a b l => U.isClosed_topologicalClosure.preimage (hc a b l))
      fun w => U.le_topologicalClosure (Submodule.subset_span ⟨w,rfl⟩)
  apply closure_minimal hu hs
  change A v ∈ U.topologicalClosure
  induction v using atom_induction with
  | hz => rw [map_zero]; exact Submodule.zero_mem _
  | ha _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | hs z w => rw [map_smul]; exact Submodule.smul_mem _ z (hw w)

theorem extend_tuple {k : ℕ} (P : (Fin k → Test) → Prop)
    (hc : ∀ f i, IsClosed {g | P (Function.update f i g)})
    (ht : ∀ f : Fin k → ↥B.letters, P (fun i => (f i).val)) (f : Fin k → Test) : P f := by
  suffices h : ∀ s : Finset (Fin k), ∀ v : Fin k → Test, (∀ i ∉ s, v i ∈ B.letters) → P v from
    h Finset.univ f (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v hv => ht fun i => ⟨v i,hv i (by simp)⟩
  | @insert i s _ ih =>
    intro v hv
    rw [← Function.update_eq_self i v]
    apply closure_minimal _ (hc v i) (B.dense_letters (v i))
    intro g hg
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j; simpa using hg
    rw [Function.update_of_ne he]
    exact hv j (by simp [he,hj])

end ChargeLimit.Physical.TestFamily
