import XuGap.ScaledVariation

/-!
# The even estimate for products from their two localized variations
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

variable (u : WeylPair) (hu : spinRay u 0 = 1)

def ContinuumSector.scaled_even (X : ContinuumSector S L ι) (e : GapScale)
    (D : ℝ → H →L[ℂ] H) (hu : spinRay u 0 = 1) {K : ℝ}
    (q : OddShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H) (j+1/2) K
      (fun E x => bandAct (X.scaledQ e u E) false ((S.rescale e).fullShift E x (D E))))
    (b : OddShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H) (j+1/2) K
      (fun E x => bandAct (X.scaledBar e u E) false ((S.rescale e).fullShift E x (D E)))) :
    EvenShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H) j K
      (spinRay u) (fun E x => (S.rescale e).fullShift E x (D E)) where
  regular := fun _ hp _ => (S.rescale e).full_regular hp.le _
  frame E hp hl := {
    Q := X.scaledQ e u E
    bar := X.scaledBar e u E
    P := rayMomentum (S.rescale e) E u
    mixed := X.scaled_mixed e u hp
    boundQ := (X.scaled_bound e u hp hu).1
    boundBar := (X.scaled_bound e u hp hu).2
    deriv := (S.rescale e).polar_derivative u hp _
    innerQ := q.frame E hp hl
    innerBar := b.frame E hp hl
  }
  interior := {
    Q := X.scaledQ e u
    bar := X.scaledBar e u
    L := fun E => rayMomentum (S.rescale e) E u
    mixed := fun _ hp => X.scaled_mixed e u hp
    bound := fun _ hp => X.scaled_bound e u hp hu
    zero := fun _ hp => X.scaled_zero e u hp
    preserve := fun _ hp => X.scaled_inter e u hp
    deriv := fun _ hp _ => (S.rescale e).polar_derivative u hp _
    innerQ := q.interior
    innerBar := b.interior
  }

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hu hc in
theorem ContinuumSector.local_even {n : ℕ} {B : ℝ} {b : ContDiffBump (0:ℝ)}
    (q : OddWord X e (fun E => bandAct (X.scaledQ e u E) false (D E)) (j+1/2) m C f)
    (a : OddWord X e (fun E => bandAct (X.scaledBar e u E) false (D E)) (j+1/2) n B b)
    (hf : 4*1*f.rOut ≤ 1) (hb : 4*1*b.rOut ≤ 1) :
    Nonempty (EvenShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H) j
      (max (columnBoxCost C m f) (columnBoxCost B n b)) (spinRay u)
      (fun E x => (S.rescale e).fullShift E x (D E))) := by
  obtain ⟨hq⟩ := q.family hf hc
  obtain ⟨ha⟩ := a.family hb hc
  refine ⟨X.scaled_even u e D hu ?_ ?_⟩
  · exact (hq.enlarge (le_max_left _ _)).replace fun _ he _ x =>
      ((S.rescale e).full_even he (X.scaled_cut e u he).1
        (fun y => (X.scaled_move e u he y).1) _ x).symm
  exact (ha.enlarge (le_max_right _ _)).replace fun _ he _ x =>
    ((S.rescale e).full_even he (X.scaled_cut e u he).2
      (fun y => (X.scaled_move e u he y).2) _ x).symm

#print axioms XuGap.ContinuumSector.local_even

end XuGap
