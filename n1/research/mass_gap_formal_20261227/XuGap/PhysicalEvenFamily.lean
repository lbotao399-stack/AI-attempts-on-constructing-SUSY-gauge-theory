import XuGap.PolarVariation
import XuGap.PhysicalOddFamily

/-!
# Two inner variations give the even shell estimate on each physical ray
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : WeylPair) (hu : spinRay u 0 = 1) (he : 0 < E)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F) (v : V)

section
variable {A : ℝ → Momentum → H →L[ℂ] H} {K : ℝ}
    (q : OddShellFamily S.interiorCut (X.fields.vacuum : H) (j+1/2) K
      (fun e x => bandAct (X.rayQ u e) false (A e x)))
    (b : OddShellFamily S.interiorCut (X.fields.vacuum : H) (j+1/2) K
      (fun e x => bandAct (X.rayBar u e) false (A e x)))

def ContinuumSector.inner_family (hu : spinRay u 0 = 1)
    (q : OddShellFamily S.interiorCut (X.fields.vacuum : H) (j+1/2) K
      (fun e x => bandAct (X.rayQ u e) false (A e x)))
    (b : OddShellFamily S.interiorCut (X.fields.vacuum : H) (j+1/2) K
      (fun e x => bandAct (X.rayBar u e) false (A e x)))
    (h : ∀ e, 0 < e → e ≤ 1 → RegularBand (A e))
    (d : ∀ e, 0 < e → e ≤ 1 → ∀ x, HasLineDerivAt ℝ (A e)
      (translationAction (rayMomentum S e u) (A e x)) x (spinRay u)) :
    EvenShellFamily S.interiorCut (X.fields.vacuum : H) j K (spinRay u) A where
  regular := h
  frame e hp hl := {
    Q := X.rayQ u e
    bar := X.rayBar u e
    P := rayMomentum S e u
    mixed := X.polar_mixed u hp
    boundQ := (X.polar_cost u hu hp).1
    boundBar := (X.polar_cost u hu hp).2
    deriv := d e hp hl
    innerQ := q.frame e hp hl
    innerBar := b.frame e hp hl
  }
  interior := {
    Q := X.rayQ u
    bar := X.rayBar u
    L := fun e => rayMomentum S e u
    mixed := fun _ hp => X.polar_mixed u hp
    bound := fun _ hp => X.polar_cost u hu hp
    zero := fun _ hp => X.polar_zero u hp
    preserve := fun _ hp => X.polar_inter u hp
    deriv := d
    innerQ := q.interior
    innerBar := b.interior
  }
end

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hu hc in
theorem MultipletLabels.even_family
    (hq : X.OddWeight (a.label true (spinEval u (fun i => F.Q i v))) (j+1/2))
    (hb : X.OddWeight (a.label true (spinEval (conj u) (fun i => F.bar i v))) (j+1/2)) :
    ∃ K, Nonempty (EvenShellFamily S.interiorCut (X.fields.vacuum : H) j K
      (spinRay u) (fun e x => S.fullShift e x (a.part e false v))) := by
  obtain ⟨K,⟨q⟩⟩ := hq.family hc
  obtain ⟨T,⟨b⟩⟩ := hb.family hc
  refine ⟨max K T,⟨ContinuumSector.inner_family u hu ?_ ?_
    (fun _ hp _ => S.full_regular hp.le _) (fun _ hp _ => S.polar_derivative u hp _)⟩⟩
  · exact (q.enlarge (le_max_left _ _)).replace fun _ hp _ x => (a.polar_Q u hp v x).symm
  exact (b.enlarge (le_max_right _ _)).replace fun _ hp _ x => (a.polar_bar u hp v x).symm

#print axioms XuGap.MultipletLabels.even_family

end XuGap
