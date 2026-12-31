import ChargeLimit.WardWords

/-! Strong continuity in the varying compact slot. Move any additional
fixed operators to the bra using their domain adjoints. All derivatives
are derivatives of Schwartz tests. No spectrum assumption is used. -/
noncomputable section
open Paper LineDeriv
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

namespace OperatorPath
variable {A B : Test → Op T}

lemma sub (h : OperatorPath A) (k : OperatorPath B) :
    OperatorPath fun f => A f - B f := fun v => (h v).sub (k v)

lemma scale (h : OperatorPath A) (z : ℂ) :
    OperatorPath fun f => z • A f := fun v => (h v).scale z

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Test → Op T}
    (h : ∀ i ∈ s, OperatorPath (F i)) : OperatorPath fun f => ∑ i ∈ s, F i f := by
  intro v P P' hp
  simp only [LinearMap.sum_apply,map_sum,Submodule.coe_sum]
  exact continuous_finsetSum _ fun i hi => h i hi v P P' hp

lemma derivative (h : OperatorPath A) (μ : Fin 4) :
    OperatorPath fun f => A (partialTest f μ) :=
  fun v P P' hp => (h v P P' hp).comp
    (lineDerivOpCLM ℝ Test (EuclideanSpace.single μ (1:ℝ)) : Test →L[ℝ] Test).continuous

lemma bracket {J K : ℕ → Op T} (h : ∀ i, ∃ J', Adj (J i) J')
    (k : ∀ i, ∃ K', Adj (K i) K') (W : SectorBase T) (n : ℕ) (l : Paper.Field) :
    OperatorPath (doubleAt J K n l) := by
  have ha : OperatorPath (T.field l) := regular_field W l
  let s := sign (parity l)
  exact ((ha.action (k (innerIndex n)).choose_spec s).action
    (h (outerIndex n)).choose_spec (-s)).add ((ha.action (h (innerIndex n)).choose_spec s).action
      (k (outerIndex n)).choose_spec (-s))

end OperatorPath

theorem path_insertion (W : SectorBase T) (z y w : ℂ) (n : ℕ) (s : Slot) :
    OperatorPath fun f => Moment.operator n f z y w 1 s T := by
  have hh (α : Fin 2) (i : ℕ) : ∃ J', Adj (leftTest T z y α i) J' :=
    ⟨_,current_adj (kinBase W) z y 3 (Fin.castAdd 2 α) (standard i)⟩
  have hk (α : Fin 2) (i : ℕ) : ∃ K', Adj (rightTest T z y α i) K' :=
    ⟨_,(current_adj (kinBase W) z y 3 (Fin.castAdd 2 α) (standard i)).symm⟩
  have ha (l : Paper.Field) : OperatorPath (T.field l) := regular_field W l
  cases s with
  | div α =>
    simp only [Moment.operator,divCurrent,QuantumTheory.supercurrent]
    iterate 4
      apply OperatorPath.sum
      intro _ _
    exact ((ha _).derivative _).scale _
  | single α b =>
    apply OperatorPath.sub ((ha _).action (hh α (innerIndex n)).choose_spec 1)
    cases b
    · intro v P P' _
      simp [Moment.rhs,varied]
      exact continuous_const
    simp only [Moment.rhs,varied,if_true]
    apply OperatorPath.scale
    iterate 3
      apply OperatorPath.sum
      intro _ _
    exact (ha _).scale _
  | mixed α β l =>
    simp only [Moment.operator,Pi.sub_apply,one_smul,driftField]
    apply (OperatorPath.bracket (hh α) (hk β) W n l).sub
    apply OperatorPath.sum
    exact fun _ _ => ((ha l).derivative _).scale _
  | pure α β l => exact OperatorPath.bracket (hh α) (hh β) W n l

end ChargeLimit.Physical
