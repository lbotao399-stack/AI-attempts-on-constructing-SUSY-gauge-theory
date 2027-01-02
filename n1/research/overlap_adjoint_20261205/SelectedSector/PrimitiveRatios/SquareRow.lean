import PrimitiveRatios.Fine

/-! Both affine entries of every physical direct or transported square row agree. Zero target weights require no access to the discarded fields. -/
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

include sq ad g hδ hσ w hr hc hi hm in
theorem square_row (j : Fin 2) (c : Fin 3) :
    let r₁ := rows (entries a₀ (G.actual cut δ σ X) X)
    let r₂ := rows (entries a₀ (G.actual cut δ σ Y) Y)
    let u : PatchGap.Label H (l*m) m := (i,Sum.inl (p,j,c))
    r₁.L u = r₂.L u ∧ r₁.f u = r₂.f u := by
  have a := direct sq hr hm w p (Or.inl rfl)
  have b := fun q h => direct sq hr hm w q (Or.inr h)
  have k := path a
  have l₁ := tangent a
  have v₁ := fine_source g ad hδ hσ hr hc hi w j c
  have m₁ := transported (δ:=δ) (σ:=σ) g hr hc w c
  dsimp only [rows,PatchGap.coeff,PatchGap.constant,entries]
  constructor
  · funext z
    dsimp only [PatchGap.coeff]
    split
    · rw [l₁]; rfl
    apply congrArg (G.channel i * ·)
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    split
    next h => rw [m₁,tangent (b q h)]
    rw [zero_mul,zero_mul]
  rw [v₁]
  apply congrArg (G.channel i * ·)
  apply congrArg (· - _)
  split
  · rw [k]; rfl
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
  split
  next h => rw [m₁,path (b q h)]
  rw [zero_mul,zero_mul]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.square_row
