import ColumnWeights.Offset

/-! Both components of a fine parent and the noise row retain the same channel amplitude. The source on the reversed bond uses the reversed anchor. -/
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

variable (sq : Squares a M)
    (take : (i,Sum.inl (p,j,c)) ∈ parents live (potential a.read))
    (use : (i,Sum.inr (e,c)) ∈ parents live (potential a.read))

include b sq take in
theorem face_source :
    priced N (0:E) (rate N P W D*tau P o (faceSite a i p)) (t*affine N P B ρ Z k)
      (fun v => (rows (X v)).f (i,Sum.inl (p,j,c))) := by
  obtain ⟨u,v,w,hu,hv,_,eq⟩ := b.weights i
  have m := b.face_rows i p j c take
  by_cases h : j = 0
  · subst j
    simp only [rows,PatchGap.constant,if_true,(eq _).1,(eq _).2.1]
    exact direct_offset b hu hv (SourceWeights.target_source b.toBounds sq take (Or.inl rfl) c) m.1
  simp only [rows,PatchGap.constant,h,if_false,(eq _).1]
  have p' := m.2.1
  rw [mul_left_comm _ t] at p'
  exact difference b hu p' m.1 (SourceWeights.transportRate_nn b.rate b.velocity _ _)
    (le_max_left _ _) (le_max_right _ _)

include b use in
theorem noise_source :
    priced N (0:E) (rate N P W D*tau P o (bondSite a i e)) (t*affine N P B ρ Z k)
      (fun v => (rows (X v)).f (i,Sum.inr (e,c))) := by
  obtain ⟨u,v,w,hu,_,hw,eq⟩ := b.weights i
  simp only [rows,PatchGap.constant,(eq _).1,(eq _).2.2]
  exact direct_offset b hu hw (SourceWeights.unit_source b.rate (SourceWeights.bond_shift a i e)
    (b.bond i e c use c).1) (b.noise_rows i e c use).1

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.face_source
#print axioms XuGap.ColumnWeights.noise_source
