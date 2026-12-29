import CommonRing.ChiralPoint

/-! Two independent energy windows and a bounded spectral propagation between the actual point fields. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {s : V} (sc : PointScalar F s)
local notation "Ω" => Z.fields.vacuum
local notation "A" => Z.fields.form (C.label false s)

include sc in
theorem chiral_cut {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    {a : FourMomentum → ℂ} (ha : BoundedSymbol a) (hz : a 0 = 1) :
    ⟪(Ω:H),C.full s e (J.read a (C.full s d Ω))⟫_ℂ = (C.mean s)^2 := by
  have hcut (r : ℝ) (hr : 0 ≤ r) : (J.input r).includeBand Ω = Ω :=
    Subtype.ext (J.cut_ground Z.ground hr)
  have hsym (r : ℝ) (hr : 0 ≤ r) : energySymbol r 0 = 1 :=
    if_pos hr
  rw [C.single sc.even e, C.single sc.even d]
  change ⟪(Ω:H),physicalPoint A e 0 (J.read a (physicalPoint A d 0 Ω))⟫_ℂ = _
  rw [physicalPoint_element,hcut e he]
  apply chiral_origin_pair C sc (fun u => (J.input e).includeBand (J.read a u))
    (fun u => (J.input d).includeBand u) ((energySymbol_bounded e).product ha)
    (energySymbol_bounded d) (by rw [hsym e he,hz,one_mul]) (hsym d hd)
  · intro u
    rw [J.mul (energySymbol_bounded e) ha]
    rfl
  · intro u
    rfl
  · intro u
    rw [physicalPoint_element,hcut d hd]

#print axioms XuGap.NativeSchwartz.chiral_cut
end XuGap.NativeSchwartz
