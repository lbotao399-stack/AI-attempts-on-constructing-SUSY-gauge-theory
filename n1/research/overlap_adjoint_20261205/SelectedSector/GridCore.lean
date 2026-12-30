import SelectedSector.GridDual

/-! The Hilbert span of the translated measurements is dense
in the graph norm. Each test uses the very same grid as selection. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A : CoreField S.resolution.smooth}
    {w : ℕ → S.resolution.smooth} {x y : H}

def gridPairs (S : JointSpectrum H) (A : CoreField S.resolution.smooth)
    (w : ℕ → S.resolution.smooth) : Set (GraphSpace H) :=
  {z | ∃ i n j k, z = graphPair (S.U (difference n j k) (w i))
    (S.U (difference n j k) (A.act (w i)))}

theorem grid_core [CompleteSpace H]
    (hd : Dense (↑(Submodule.span ℂ (range fun i => (w i:H))) : Set H))
    (ha : CutPreserving r A) (hb : CutPreserving r A.reverse)
    (ht : ∀ p, (A.closure S.resolution.dense).Stable (S.U p) (S.U p)) :
    (Submodule.span ℂ (gridPairs S A w)).topologicalClosure =
      (A.closure S.resolution.dense).space := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (A.closure S.resolution.dense).closed
    apply Submodule.span_le.mpr
    rintro _ ⟨i,n,j,k,rfl⟩
    exact ht _ _ _ (A.closure_act _ (w i))
  rw [←Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  rw [Submodule.mem_orthogonal]
  intro u hu
  have he : GridDual S A w u.snd (-u.fst) := by
    intro i n j k
    have hv := (Submodule.mem_orthogonal _ _).mp hu _
      (Submodule.subset_span (show graphPair (S.U (difference n j k) (w i))
        (S.U (difference n j k) (A.act (w i))) ∈ gridPairs S A w from ⟨i,n,j,k,rfl⟩))
    rw [inner_neg_right]
    rw [WithLp.prod_inner_apply] at hv
    exact eq_neg_of_add_eq_zero_right hv
  have ha' := (adjoint_graph r A (fun h => ha h) (fun h => hb h)).mpr (he.reverse hd hb)
  have h₀ := ha' z.fst z.snd hz
  rw [inner_neg_right] at h₀
  apply inner_eq_zero_symm.mp
  rw [WithLp.prod_inner_apply,h₀,add_neg_cancel]

#print axioms XuGap.SelectedSector.gridPairs
#print axioms XuGap.SelectedSector.grid_core
end XuGap.SelectedSector
