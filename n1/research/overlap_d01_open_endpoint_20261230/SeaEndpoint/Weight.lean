import SeaEndpoint.Packet

/-! Transport factorization for any bounded report invariant under endpoint rotations, with a single unmodified vacuum divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

def Blind (y : Site s.reference.geometry.n) (q : Spectator s) : Prop :=
  ∀ u : SU2, q ∘ shiftPoint (endChange y u) = q

include hs in
theorem raw_fixed (ff : FixedAt y f) (fw : FixedAt y w) {q : Spectator s} (hq : Blind y q)
    (u : SU2) (U : Field s) :
    observed s f (pairedFamily s w) q (gauge (endChange y u) U) =
      observed s f (pairedFamily s w) q U := by
  have e := rotate_observed hs (g:=endChange y u) (f:=f) (v:=f) (w:=w) (u:=w)
    (a:=1) (b:=1) (by simpa using ff u) (by simpa using fw u) q U
  simpa only [hq u,star_one,one_mul] using e

include hs in
theorem endpoint_value (hne : x ≠ y) (hf : Controlled s f A) (hw : Controlled s w B)
    (ff : FixedAt y f) (fw : FixedAt y w) {q : Spectator s}
    (fq : Blind y q) (hq : Measurable q) (bq : boundedOn s C q)
    {φ : SU2 → ℂ} (hφ : Measurable φ) {K : ℝ} (hk : ∀ u, ‖φ u‖ ≤ K) :
    value s f (pairedFamily s w) (fun P => φ (readPath P.1 p) * q P) =
      (∫ u, φ u ∂gaugeHaar) * value s f (pairedFamily s w) q := by
  have e := weighted_haar p hne (observed_integrable hs hf (paired_control hw) hq bq)
    (raw_fixed hs ff fw fq) hφ hk
  rw [value,value,← mul_div_assoc,← e]
  simp only [observed,SeaSpectator.packet,Finset.mul_sum,mul_assoc]

#print axioms XuGap.SeaEndpoint.Blind
#print axioms XuGap.SeaEndpoint.raw_fixed
#print axioms XuGap.SeaEndpoint.endpoint_value

end XuGap.SeaEndpoint
