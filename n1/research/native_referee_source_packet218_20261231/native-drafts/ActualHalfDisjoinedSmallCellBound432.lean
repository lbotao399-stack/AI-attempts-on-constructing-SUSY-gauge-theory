import ActualHalfDisjoinedShiftContinuity432

/-! Actual all-disjoined prepoint local seminorm, direct from
the pinned chessboard cell law and exact plane placement. Fixed
finite label roster and pair gap, no G or Momentum. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V→ℂ}

theorem smallDisjoinedBound {ℓ ρ δ ε : ℝ}
    (hℓ : 0<ℓ) (hρ : 0<ρ) (hε : 0<ε) (heρ : ε≤ρ)
    (heδ : ε≤δ) (he1 : ε≤1)
    (law : Words.SmearedLaws W) (C : Constants V)
    (bound : ∀ κ c w,InCells ℓ κ c w→‖W w‖≤C.factors κ c w)
    (A : Finset V) (w : Word V)
    (hw : Disjoined w) (hA : ∀ p∈w,p.1∈A)
    (hsep : w.Pairwise (Sep δ)) (small : ∀ p∈w,Near ρ p)
    (hq : (w.length+1)*(4*ρ)≤ℓ) :
    ‖W w‖ ≤ (w.map fun p=>factor C ⟨A,ε⟩*size (C.r A) p.2).prod := by
  classical
  obtain ⟨y,_,hy⟩ := place (u:=w) (v:=[]) (q:=w.length) (by simp)
    hℓ hρ heρ hq (by simpa using small) 0 0
  have hy' : ∀ p∈w.map (move (-y)),(∃ n,tsupport p.2⊆Cell ℓ ε n) ∧
      ∃ q∈w,p.1=q.1 ∧ ∀ j,size j p.2≤size j q.2 := by
    simpa [back] using hy
  let κ := fun _ : Fin 4→ℤ=>(⟨A,ε⟩:Kind V)
  let c := fun p : V×Test=>cellOf ℓ (tsupport p.2)
  have hc : InCells ℓ κ c (w.map (move (-y))) := by
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hA q hq
    · exact fun _ _=>⟨hε,he1⟩
    · exact fun p hp=>sub_cellOf hℓ hε (hy' p hp).1
    · refine (sep_move hsep (-y)).imp fun hpq _ x hx y hy=>?_
      exact heδ.trans (hpq x hx y hy)
  have hm : List.Forall₂ (ShiftOf (-y)) w (w.map (move (-y))) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun p _=>⟨rfl,fun x=>by simp [move,shift_apply]⟩)
  rw [←law.translation (-y) _ _ hw hm]
  refine (bound κ c _ hc).trans ?_
  unfold Constants.factors
  rw [List.map_map]
  have hp : 0≤factor C ⟨A,ε⟩ := (factor_pos C hε).le
  exact List.prod_map_le_prod_map₀ _ _ (fun _ _=>mul_nonneg hp (size_nonneg _ _))
    fun p _=>mul_le_mul_of_nonneg_left (size_shift (-y) p.2 _) hp

end
end TargetReconstruction.Periodic.Chain.Broad
#print axioms TargetReconstruction.Periodic.Chain.Broad.smallDisjoinedBound
