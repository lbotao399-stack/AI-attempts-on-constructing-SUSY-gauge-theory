import RadialFullSymbolMap
import FreeGaussianLabelSection

/-! Entry to the concrete Wick descent proof: for a fixed external leg,
its separated ordinary covariance is an actual linear functional of the
Weyl packet of the variable leg. No PBW basis or inverse covariance. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.RingSplit.FreeModel
namespace LinearJets.RadialGaussian

abbrev LegCoeffs := Factor →₀ ℂ

def packetMap (even : Bool) : LegCoeffs→ₗ[ℂ] Lett :=
  Finsupp.linearCombination ℂ (packet even)

def covRead (even : Bool) (q : Factor) (x : R4) : LegCoeffs→ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun p => if isOdd p = !even then pairKernel p q x else 0)

/-- Analytic relation: exact literal Weyl plane modes and separated
Fourier/Laplace kernel imply this at any x≠0, after compact Euclidean
rotation aligning x with time. No arbitrary linear rank assumption. -/
def CovariancePacketRelation : Prop := ∀ even q x, x≠0 →
  LinearMap.ker (packetMap even) ≤ LinearMap.ker (covRead even q x)

theorem partner_exists (H : CovariancePacketRelation) (even : Bool) (q : Factor) (x : R4) (hx : x≠0) :
    ∃ f : Module.Dual ℂ Lett, ∀ p, f (packet even p) =
      if isOdd p = !even then pairKernel p q x else 0 := by
  let f := packetMap even
  let c := covRead even q x
  let qmap := (LinearMap.ker f).liftQ c (H even q x hx)
  let rmap : LinearMap.range f →ₗ[ℂ] ℂ := qmap.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := rmap.exists_extend
  refine ⟨g,fun p => ?_⟩
  have e : f (Finsupp.single p 1) = packet even p := by
    simp [f,packetMap]
  have t := DFunLike.congr_fun hg (⟨f (Finsupp.single p 1),LinearMap.mem_range_self _ _⟩ : LinearMap.range f)
  change g (f (Finsupp.single p 1)) = rmap _ at t
  rw [←e,t]
  change qmap (f.quotKerEquivRange.symm ⟨f (Finsupp.single p 1),_⟩) = _
  -- quotient-range inverse is the actual quotient class of the source vector
  rw [show f.quotKerEquivRange.symm ⟨f (Finsupp.single p 1),_⟩ = (LinearMap.ker f).mkQ (Finsupp.single p 1) by
    apply f.quotKerEquivRange.injective; simp]
  change c (Finsupp.single p 1)=_
  simp [c,covRead]

/-- Chosen extension of the literal covariance dual; all evaluations on
actual packet letters are fixed by the previous theorem. -/
def partnerDual (H : CovariancePacketRelation) (even : Bool) (q : Factor) (x : R4) (hx : x≠0) : Module.Dual ℂ Lett :=
  Classical.choose (partner_exists H even q x hx)

theorem partnerDual_packet (H : CovariancePacketRelation) (even : Bool) (q : Factor) (x : R4) (hx : x≠0) (p : Factor) :
    partnerDual H even q x hx (packet even p) = if isOdd p = !even then pairKernel p q x else 0 :=
  Classical.choose_spec (partner_exists H even q x hx) p

#print axioms LinearJets.RadialGaussian.partner_exists
#print axioms LinearJets.RadialGaussian.partnerDual_packet
end LinearJets.RadialGaussian
