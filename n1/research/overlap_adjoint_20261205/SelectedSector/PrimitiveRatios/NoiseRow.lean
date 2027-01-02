import PrimitiveRatios.SquareRow

/-! Local recovery of the actual oriented noise mismatch, predictor derivative and transported source after both frame choices. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}
open SourceWeights (Kernels Costs faceSite bondSite inspect)
open AxialCopies (Geometry Terms Bonds Squares Admitted entries)
open PatchGap (Bond potential rows)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
variable {H : Type} {a₀ : Geometry H l m S T J K I} {G : Kernels H l m}
  {i : H} {M B F C R : ℕ} {e : Link (l*m)} {p : Plaquette (l*m)} {d : Link m}
  {X Y : Config m} {k r₀ t : ℝ} {h : H} {s : Finset (Bond S T I)}
  {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
  (sq : Squares a₀ M) (g : Costs a₀ G cut ρ Z)
  (ad : Admitted a₀ (G.actual cut δ σ X) X seeds h F C R B s t δ r₀ k)
  (bs : Bonds a₀ F C R s) (hδ : 0 < δ) (hσ : 0 < σ)
variable (hr : 5 ≤ r) (hc : cut ≤ r) (hi : inspect δ σ ≤ r) (hm : 2*(M+1)+B ≤ r)

variable (w : Within X Y (bondSite a₀ i d) (4*r-1))

include ad g hδ hσ w hr hc hi in
theorem noise_source (c : Fin 3) :
    (G.actual cut δ σ X).z i d c = (G.actual cut δ σ Y).z i d c := by
  have a := pull (U:=X) (V:=Y) (cut:=cut) (g.prime i) hδ hσ ad.odd (g.noiseMap i d)
  rw [AxialCopies.root_cell ad.odd] at a
  exact a (below w (ceiling hr hc hi)) c

include ad bs g hδ hσ w hr hc hi hm in
theorem noise_row (c : Fin 3) :
    let r₁ := rows (entries a₀ (G.actual cut δ σ X) X)
    let r₂ := rows (entries a₀ (G.actual cut δ σ Y) Y)
    let u : PatchGap.Label H (l*m) m := (i,Sum.inr (d,c))
    r₁.L u = r₂.L u ∧ r₁.f u = r₂.f u := by
  have u := noise_links ad bs (below w (show (B:ℝ)+1 ≤ 4*r-1 by linarith [show (B:ℝ)+2 ≤ r by exact_mod_cast (by omega : B+2 ≤ r)]))
  have a := predict _ u
  have b := right _ u (a₀.forward i d) c
  have v := noise_source g ad hδ hσ hr hc hi w c
  have e : X d = Y d := w d ((show SourceWeights.dist _ d.1 ≤ 1 by
    unfold SourceWeights.dist; exact_mod_cast SourceWeights.bond_shift a₀ i d).trans
      (by linarith [show (5:ℝ) ≤ r by exact_mod_cast hr]))
  dsimp only [rows,PatchGap.coeff,PatchGap.constant,entries,AxialCopies.output,AxialCopies.Geometry.Q]
  constructor
  · funext z
    dsimp only [PatchGap.coeff]
    unfold AxialCopies.Geometry.Q
    rw [b z]; rfl
  rw [a,v,e]; rfl

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.noise_source
#print axioms XuGap.PrimitiveRatios.noise_row
