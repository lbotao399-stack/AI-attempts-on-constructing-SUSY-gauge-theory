import PrimitiveRatios.Centers

/-! The same field fixes the pulled source, all retained color transports, and the copied square through each geometric target. -/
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

variable (w : Within X Y (faceSite a₀ i p) (4*r-1))

include ad g hδ hσ w hr hc hi in
theorem fine_source (j : Fin 2) (c : Fin 3) :
    (G.actual cut δ σ X).v i p j c = (G.actual cut δ σ Y).v i p j c :=
  pull (g.prime i) hδ hσ ad.odd (g.fineMap i p j) (below w (ceiling hr hc hi)) c

omit [Fintype S] [Fintype T] in
include g w hc hr in
theorem transported (c : Fin 3) (q : Plaquette (l*m)) (j : Fin 3) :
    (G.actual cut δ σ X).ell i p c q j = (G.actual cut δ σ Y).ell i p c q j :=
  value ((g.fine.flat i p).ends q)
    (lift (below w (by linarith [Nat.cast_le (α:=ℝ) |>.mpr hc,show (5:ℝ) ≤ r by exact_mod_cast hr]))) c j

include sq w hr hm in
theorem direct (q : Plaquette (l*m)) (hq : q = p ∨ q ∈ a₀.target i p) :
    ∀ e ∈ a₀.read.square i q,
      copied l (AxialCopies.center l) X e = copied l (AxialCopies.center l) Y e := by
  apply square_links sq
  have v : (5:ℝ) ≤ r := by exact_mod_cast hr
  rcases hq with rfl|h
  · exact below w (by linarith)
  exact move w (by linarith only [targets sq h,v,show (M:ℝ) ≤ r by exact_mod_cast
    (by omega : M ≤ r)])

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.fine_source
#print axioms XuGap.PrimitiveRatios.transported
#print axioms XuGap.PrimitiveRatios.direct
