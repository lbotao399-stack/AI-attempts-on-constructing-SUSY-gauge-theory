import SelectedSector.Nilpotent
import SelectedSector.SumGraph
import XuGap.ActualSectorsSameRead
import XuGap.ActualJointMeasureCharacters

/-! Strong commutation of closed charges with every bounded joint
Borel multiplier, obtained on the original translation group. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

variable {f : FourMomentum → ℂ} (hf : BoundedSymbol f)

include hf in
theorem CutPreserving.spectral {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A : CoreField S.resolution.smooth}
    (h : CutPreserving r A) (B : ℝ → H →L[ℂ] H)
    (hb : ∀ {e : ℝ} (he : 0 ≤ e) (x : H), B e x = (A.act (r.core he x):H))
    (hc : ∀ {e : ℝ}, 0 ≤ e → ∀ x : Momentum, Commute (B e) (S.move x)) :
    (A.closure S.resolution.dense).Stable (S.read f) (S.read f) := by
  intro x y hxy
  apply (h.maximal _ _).mpr
  intro e he
  have hcomm := actualSectorsReadComm S (B e) (fun p => by
    simpa only [JointSpectrum.move,actualJointMeasure_splitVector] using hc he (jointVector p)) hf
  apply Subtype.ext
  calc
    _ = B e (S.read f x) := (hb he _).symm
    _ = S.read f (B e x) := congrArg (fun J : H →L[ℂ] H => J x) hcomm.eq
    _ = S.read f (S.cut e y) := by rw [hb he, (h.maximal _ _).mp hxy he]; rfl
    _ = S.cut e (S.read f y) := congrArg (fun J : H →L[ℂ] H => J y) (S.cut_comm hf e).eq

include hf in
theorem spectral_charge (u : WeylPair) :
    ((chiral Z u).closure S.resolution.dense).Stable (S.read f) (S.read f) ∧
    ((chiral Z u).reverse.closure S.resolution.dense).Stable (S.read f) (S.read f) ∧
    ((hermitian Z u).closure S.resolution.dense).Stable (S.read f) (S.read f) := by
  have h := (keeps_Q Z u).spectral hf (fun e => Z.spinBandQ e u)
    (fun he x => (Z.spin_on u he x).1) (fun he x => (Z.spin_motion u he x).1)
  have k := (keeps_bar Z u).spectral hf (fun e => Z.spinBandBar e u)
    (fun he x => (Z.spin_on u he x).2) (fun he x => (Z.spin_motion u he x).2)
  refine ⟨h,k,?_⟩
  intro x y hxy
  obtain ⟨p,q,hp,hq,rfl⟩ := (charge_parts Z u _ _).mp hxy
  exact (charge_parts Z u _ _).mpr ⟨_,_,h x p hp,k x q hq,(map_add _ p q).symm⟩

#print axioms XuGap.SelectedSector.CutPreserving.spectral
#print axioms XuGap.SelectedSector.spectral_charge
end XuGap.SelectedSector
