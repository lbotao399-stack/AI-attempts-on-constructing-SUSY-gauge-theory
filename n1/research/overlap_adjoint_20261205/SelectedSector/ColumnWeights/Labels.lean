import ColumnWeights.Selected

/-! Encode each retained label by a positive fine coordinate and finite labels independent of the period. Recover the coarse noise bond by the centered cell map. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

open ActualStoredFaceSelectorPrice851 (anchor)
open PhysicalWindows (distance)
variable (odd : l = 2*(l/2)+1)

abbrev Tags (H : Type) :=
  H × (({ij : Fin 4 × Fin 4 // ij.1 < ij.2} × Fin 2) ⊕ Unit)

def encode : Label H (l*m) m → Coordinate (l*m) × Tags H
  | (i,.inl (p,j,c)) => (((p.1,p.2.val.1),c),i,.inl (p.2,j))
  | (i,.inr (e,c)) => (((root l e.1,e.2),c),i,.inr ())

def recover (t : Coordinate (l*m) × Tags H) : Label H (l*m) m :=
  (t.2.1, match t.2.2 with
    | .inl u => .inl ((t.1.1.1,u.1),u.2,t.1.2)
    | .inr _ => .inr ((project (l := l) (m := m) t.1,t.1.1.2),t.1.2))

omit [Fintype H] in
include odd in
theorem recover_encode :
    Function.LeftInverse (recover (l := l) (m := m) (H := H)) encode := by
  rintro ⟨i,⟨p,j,c⟩|⟨e,c⟩⟩
  · rfl
  simp only [recover,encode,project,AxialCopies.root_cell odd]

include odd in
theorem count (s : Finset (Label H (l*m) m))
    (f : Coordinate (l*m) → ℝ) (nn : ∀ z, 0 ≤ f z) :
    ∑ r : s, f (encode (l := l) r.val).1 ≤ (Fintype.card (Tags H):ℝ) * ∑ z, f z := by
  let e : ↥s ↪ Coordinate (l*m) × Tags H :=
    ⟨fun r => encode (l := l) r.val, (recover_encode odd).injective.comp Subtype.val_injective⟩
  change (∑ x, f (e x).1) ≤ _
  rw [← Finset.sum_map Finset.univ e (fun a => f a.1)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun t _ _ => nn t.1)).trans_eq ?_
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Tags
#print axioms XuGap.ColumnWeights.encode
#print axioms XuGap.ColumnWeights.recover
#print axioms XuGap.ColumnWeights.recover_encode
#print axioms XuGap.ColumnWeights.count
