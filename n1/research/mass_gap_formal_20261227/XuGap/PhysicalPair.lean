import XuGap.PairMeasure

/-!
# The two-site frame in the physical axes and their transpose
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}


structure PairFields (S : JointSpectrum H) (Ω : H) (u : WeylPair)
    (M : ℝ → ℝ → H →L[ℂ] H) (W : ℝ → H →L[ℂ] H) where
  k : ℝ
  l : ℝ
  even : ∀ t, ∀ ht : 0 < t, EvenShellFamily
    (fun E => S.interiorCut ((radialScale t ht.le : ℝ)*E)) Ω 2 k (spinRay u)
    (fun E x => (S.rescale (radialScale t ht.le)).fullShift E x (radialWord M t ht.le E))
  odd : ∀ e : GapScale, OddBoost 1 (3/2) l (fun x => (S.rescale e).fullShift 1 x
    ((↑(exp (log (e:ℝ)⁻¹)^((9:ℝ)/2)) : ℂ) • W e))

variable (b : PairFields S Ω u M W) (ht : ∀ k, J k 0 = k 0) (hv : J v = spinRay u)

omit [CompleteSpace H] in
include ht hv in
theorem PairFields.radial (h : 0 < t) :
    Nonempty (EvenShellFamily (fun e => S.interiorCut (e / exp t)) Ω 2 b.k v
      (S.radialOrbit J M t)) := by
  unfold JointSpectrum.radialOrbit
  simp only [dif_pos h]
  rw [show (fun e => S.interiorCut (e / exp t)) =
    (fun e => S.interiorCut ((radialScale t h.le : ℝ)*e)) from by
      funext e; rw [radialScale_energy]]
  exact ⟨(b.even t h).reframe J ht hv⟩

omit [CompleteSpace H] in
include ht in
theorem PairFields.endpoint (he : 0 < E) (hu : E ≤ 1) :
    Nonempty (OddBoost 1 (3/2) b.l (S.endOrbit J W E)) := by
  unfold JointSpectrum.endOrbit
  simp only [dif_pos (show E ∈ Ioc (0:ℝ) 1 from ⟨he,hu⟩)]
  exact ⟨(b.odd ⟨E,he,hu⟩).reframe J ht⟩

def PairMotion.frame (a : PairMotion O V S u c Q M W) (b : PairFields S Ω u M W)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (ht : ∀ k, J k 0 = k 0) (hv : J v = spinRay u)
    (hq : ∀ E, 0 < E → Commute (S.cut E) (Q E) ∧ ∀ x, Commute (S.move x) (Q E))
    (χ : CompactTransfer) (R : ℝ) :
    ScaledPairFrame O V S.interiorCut Ω R χ v c Q
      (fun E s t => T.filterAt χ.test E s (M E t))
      (fun E s => T.filterAt χ.test E s (W E)) where
  p E := bandTranslate (rayMomentum S E u)
  motion _ he hu s _ _ := a.measured hT hq χ he hu s
  move _ he hu s _ _ := a.measured_M hT hq χ he hu s
  far _ he hu s _ _ := a.measured_W hT hq χ he hu s
  even := S.radialOrbit J M
  odd := S.endOrbit J W
  k := b.k
  l := b.l
  fixed _ h := (b.radial ht hv h).some
  terminal _ he hu := (b.endpoint ht he hu).some
  inside _ he hu s _ _ _ h := a.inside hT hq χ he hu s h
  endpt _ he hu s _ _ := a.terminal hT hq χ he hu s

variable {L ι : Type} [Group L] [TopologicalSpace L] {X : ContinuumSector S L ι}
    {m n : ℕ} {C B : ℝ} {f g : ContDiffBump (0:ℝ)}
variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hc in
theorem ContinuumSector.pair_fields (hu : spinRay u 0 = 1)
    (hf : 4*1*f.rOut ≤ 1) (hg : 4*1*g.rOut ≤ 1)
    (hm : ∀ t, ∀ h : 0 < t, EvenWord X (radialScale t h.le) u (radialWord M t h.le) m C f)
    (hw : ∀ e : GapScale, ∃ (Y : ℕ → H →L[ℂ] H) (w : LiftGrowth (S.cut e) Y n B),
      LocalColumns X w g ∧
        Y 0 = compressed (S.cut e) ((↑(exp (log (e:ℝ)⁻¹)^((9:ℝ)/2)) : ℂ) • W e)) :
    Nonempty (PairFields S (X.fields.vacuum : H) u M W) := by
  refine ⟨⟨columnBoxCost C m f,columnBoxCost B n g,
    fun t h => ((hm t h).shell hu hf hc).some,?_⟩⟩
  intro e
  apply Classical.choice
  obtain ⟨_,_,a,b⟩ := hw e
  exact a.endpoint hg _ b _

#print axioms XuGap.PairFields.radial
#print axioms XuGap.PairFields.endpoint
#print axioms XuGap.ContinuumSector.pair_fields

end XuGap
