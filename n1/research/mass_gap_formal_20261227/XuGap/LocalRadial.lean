import XuGap.LocalEndpoint

/-!
# Integrating the physical radial term at its original energy cutoff

Both variations use the same radial word. The endpoint uses only a
unit-band reading. The bounds are applied after the energy integral
has been justified on each finite interval.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}


structure EvenWord (X : ContinuumSector S L ι) (e : GapScale) (u : WeylPair)
    (D : ℝ → H →L[ℂ] H) (m : ℕ) (C : ℝ) (f : ContDiffBump (0:ℝ)) where
  q : OddWord X e (fun E => bandAct (X.scaledQ e u E) false (D E)) (2+1/2) m C f
  bar : OddWord X e (fun E => bandAct (X.scaledBar e u E) false (D E)) (2+1/2) m C f

variable {u : WeylPair} {D : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {χ : CompactTransfer} {R r : ℝ} (hu : spinRay u 0 = 1) (hf : 4*1*f.rOut ≤ 1)
variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hu hf hc in
theorem EvenWord.shell (a : EvenWord X e u D m C f) :
    Nonempty (EvenShellFamily (fun E => S.interiorCut ((e:ℝ)*E)) (X.fields.vacuum : H)
      2 (columnBoxCost C m f) (spinRay u)
      (fun E x => (S.rescale e).fullShift E x (D E))) := by
  simpa only [max_self] using ContinuumSector.local_even u hu hc a.q a.bar hf hf

def radialWord (M : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) (ht : 0 ≤ t) (E : ℝ) :=
  (↑(exp t^(4:ℝ)) : ℂ) • M ((radialScale t ht : ℝ)*E) t

include hu hf hc in
theorem ContinuumSector.radial_pair (p : TransferPatch χ (spinRay u) R)
    (hi : ∀ E, 0 < E → E ≤ 1 → IntervalIntegrable (M E) volume 0 (log E⁻¹))
    (hm : ∀ t, ∀ ht : 0 < t,
      EvenWord X (radialScale t ht.le) u (radialWord M t ht.le) m C f) :
    RadialShell S.interiorCut (X.fields.vacuum : H) r
      (fun E s t => (S.shellMotion X.ground).filterAt χ.test E s (M E t)) := by
  let F := fun t : ℝ => if h : 0 < t then
    (fun E x => (S.rescale (radialScale t h.le)).fullShift E x (radialWord M t h.le E))
    else 0
  apply radial_shell_estimate (F := F) (K := columnBoxCost C m f) p
  · intro t ht
    have h := (hm t ht).shell hu hf hc
    dsimp only [F]
    rw [dif_pos ht,show (fun E => S.interiorCut (E / exp t)) =
      (fun E => S.interiorCut ((radialScale t ht.le : ℝ)*E)) from by
        funext E; rw [radialScale_energy]]
    exact h.some
  · intro E he h1 s _ _
    let T := (S.shellMotion X.ground).filterAt χ.test E s
    exact ⟨T.integrable_comp (hi E he h1).1,T.integrable_comp (hi E he h1).2⟩
  intro E he _ s _ _ t ht
  dsimp only [F]
  rw [dif_pos ht.1]
  exact (S.radial_read X.ground ht.1.le χ.test he s 4 (fun E => M E t)).symm

include hu hf hc in
theorem ContinuumSector.integrated_pair (p : TransferPatch χ (spinRay u) R)
    (hi : ∀ E, 0 < E → E ≤ 1 → IntervalIntegrable (M E) volume 0 (log E⁻¹))
    (hm : ∀ t, ∀ ht : 0 < t,
      EvenWord X (radialScale t ht.le) u (radialWord M t ht.le) m C f) :
    ShellEstimate S.interiorCut (X.fields.vacuum : H) r 3 (1/2)
      (fun E s => (S.shellMotion X.ground).filterAt χ.test E s
        (∫ t in (0:ℝ)..log E⁻¹, M E t)) := by
  apply ((ContinuumSector.radial_pair hu hf hc p hi hm (r := r)).integrate
    (fun _ he => X.interior.contract he)).congr
  intro E he h1 s _ _
  exact ((S.shellMotion X.ground).filterAt χ.test E s).intervalIntegral_comp_comm (hi E he h1)

#print axioms XuGap.EvenWord.shell
#print axioms XuGap.ContinuumSector.radial_pair
#print axioms XuGap.ContinuumSector.integrated_pair

end XuGap
