import XuGap.LocalBoost

/-!
# Odd shell families for localized products

The rotated origin readings and growth constants can depend on
the component. The degree, coefficient and test of the frame can
be fixed for every separation in a family.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {w : LiftGrowth (S.cut e) Y m C} {j E : ℝ}
    {D : ℝ → H →L[ℂ] H} {g : L} {R : Spatial ≃ₗᵢ[ℝ] Spatial}

structure OddWord (X : ContinuumSector S L ι) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (j : ℝ) (m : ℕ) (C : ℝ) (f : ContDiffBump (0:ℝ)) where
  Y : ℕ → H →L[ℂ] H
  growth : LiftGrowth (S.cut e) Y m C
  support : LocalColumns X growth f
  weight : ∀ E : ℝ, 0 < E → E ≤ 1 →
    ∃ (g : L) (R : Spatial ≃ₗᵢ[ℝ] Spatial), X.action.Adapted g E R ∧ X.localWeight e D Y g E j

variable (a : OddWord X e D j m C f) (hf : 4*1*f.rOut ≤ 1)
include a hf in
theorem OddWord.frame (he : 0 < E) (hu : E ≤ 1) :
    Nonempty (OddBoost E j (columnBoxCost C m f)
      (fun x => (S.rescale e).fullShift E x (D E))) := by
  obtain ⟨g,R,h,hw⟩ := a.weight E he hu
  exact a.support.boost h hw he hf

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include a hf hc in
theorem OddWord.interior :
    Nonempty (TimelikeOdd (S.rescale e).interiorCut (X.fields.vacuum : H) j
      (fun E x => (S.rescale e).fullShift E x (D E))) := by
  have h (E : ℝ) : ∃ g, 0 < E → E ≤ 1 → ∃ R,
      X.action.Adapted g E R ∧ X.localWeight e D a.Y g E j := by
    by_cases he : 0 < E ∧ E ≤ 1
    · obtain ⟨g,R,hg⟩ := a.weight E he.1 he.2
      exact ⟨g,fun _ _ => ⟨R,hg⟩⟩
    exact ⟨1,fun h1 h2 => (he ⟨h1,h2⟩).elim⟩
  choose G hG using h
  let T := S.rescale e
  have hv := S.rescale_ground e X.ground
  refine ⟨{
    frame := a.support.interior hc hf
    boost := fun E => (X.action.motion (G E)).W
    cov := ?_
    U := T.isometricMove
    move := ?_
  }⟩
  · intro E he hu
    obtain ⟨_,ha,hw⟩ := hG E he hu
    rw [T.interior_shift_zero hv he.le]
    exact hw.strict ha he
  intro E he _ x
  rw [T.interior_shift_zero hv he.le,T.interior_shift hv he.le]

include a hf hc in
theorem OddWord.family :
    Nonempty (OddShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H) j
      (columnBoxCost C m f) (fun E x => (S.rescale e).fullShift E x (D E))) := by
  rw [show (fun E => S.interiorCut ((e:ℝ)*E)) = (S.rescale e).interiorCut from
    (funext (S.rescale_interior e)).symm]
  exact ⟨{
    regular := fun _ he _ => (S.rescale e).full_regular he.le _
    frame := fun _ he hu => (a.frame hf he hu).some
    interior := (a.interior hf hc).some
  }⟩

#print axioms XuGap.OddWord.frame
#print axioms XuGap.OddWord.interior
#print axioms XuGap.OddWord.family

end XuGap
