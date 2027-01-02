import PrimitiveRatios.NoiseRow

/-! One five-radius link condition suffices for all incident unselected scalar rows, even if the active mask changes. -/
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

include sq g ad bs hδ hσ hr hc hi hm in
theorem incident (u : Coordinate (l*m))
    (w : Within X Y (cell l m (AxialCopies.center l) u.1.1) (5*r-1)) :
    LocalRatios.Incident (rows (entries a₀ (G.actual cut δ σ X) X))
      (rows (entries a₀ (G.actual cut δ σ Y) Y)) (potential a₀.read) u := by
  rintro ⟨i,⟨p,j,c⟩|⟨b,c⟩⟩ he
  · exact square_row sq g ad hδ hσ hr hc hi hm
      (at_face (i:=i) (p:=p) sq hm he w) j c
  exact noise_row g ad bs hδ hσ hr hc hi hm
    (at_bond (i:=i) (d:=b) ad bs hm he w) c

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.incident
