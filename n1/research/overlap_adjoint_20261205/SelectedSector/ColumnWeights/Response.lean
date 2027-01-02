import ColumnWeights.Scale

/-! The direct and transported fine coefficients share one price. The oriented noise derivative retains its negative sign in the positive-link column basis. -/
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
theorem face_linear (z : Coordinate (l*m)) :
    marked N (0:E) t (rate N P W D*tau P o (faceSite a i p))
      (response N P B₀ A ρ Z *
        Real.exp (-ρ*SourceWeights.dist (faceSite a i p) (cell l m (center l) z.1.1)))
      (fun v => (rows (X v)).L (i,Sum.inl (p,j,c)) z) := by
  obtain ⟨u,v,w,hu,hv,_,eq⟩ := b.weights i
  by_cases h : j = 0
  · simp only [rows,PatchGap.coeff,h,if_true,(eq _).1,(eq _).2.1]
    exact direct b hu hv (SourceWeights.target_linear b.toBounds sq take (Or.inl rfl) c z)
      (show (2:ℝ) ≤ (B₀:ℝ)+2 from le_add_of_nonneg_left (Nat.cast_nonneg _))
      fun outside => SourceWeights.target_zero b.toBounds sq z outside c
  simp only [rows,PatchGap.coeff,h,if_false,(eq _).1]
  exact channel b hu ((b.face_rows i p j c take).2.2 z)
    (SourceWeights.transportRate_nn b.rate b.velocity _ _)
    (le_max_left _ _) (le_max_right _ _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

include b use in
theorem noise_linear (z : Coordinate (l*m)) :
    marked N (0:E) t (rate N P W D*tau P o (bondSite a i e))
      (response N P B₀ A ρ Z *
        Real.exp (-ρ*SourceWeights.dist (bondSite a i e) (cell l m (center l) z.1.1)))
      (fun v => (rows (X v)).L (i,Sum.inr (e,c)) z) := by
  obtain ⟨u,v,w,hu,_,hw,eq⟩ := b.weights i
  simp only [rows,PatchGap.coeff,(eq _).1,(eq _).2.2,← neg_mul]
  have k := SourceWeights.unit_linear b.pos.le b.rate (SourceWeights.bond_shift a i e)
    ((b.bond i e c use c).2 z)
  exact direct b hu (show ‖-w‖ ≤ Z by rwa [norm_neg]) k
    (show (B₀:ℝ)+1 ≤ (B₀:ℝ)+2 by linarith)
    ((b.noise_rows i e c use).2 z)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.face_linear
#print axioms XuGap.ColumnWeights.noise_linear
