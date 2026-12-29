import PhysicalSelection.FluxVacuum

/-! Derive the common square on the full ground space at the original
vacuum. The heat and the ground cut in the conclusion are the actual
bounded operators available to the central spectral roster. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3000000
variable {H U W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    (K : OriginalU11RawFlux851 (V := U) J)
    (M : Bool → W → OriginalU06HeatFamily851 J)
    (q : Fin 2 → Module.End ℂ W) (c : ℂ)
    (scale : ∀ p w (z : ℂ) n, (M p (z • w)).matrix (originalWordHeatTime851 n) =
      z • (M p w).matrix (originalWordHeatTime851 n))
    (ward : ∀ i p w, originalU11PointHeatMatrix851 K (M p w) (M (!p) (c • q i w)) p
      (K.q i) (K.bar i))
local notation "D" => J.resolution.smooth
local notation "G" => K.physicalLower J

variable (deriv : ∀ (j : Fin 4) (v : J.resolution.smooth),
      HasDerivAt (fun t : ℝ => J.U (t • coordinateAxis j) v)
        (Complex.I • ((if j = 0 then originalRawP851 J K j else -(originalRawP851 J K j)) v:H)) 0)
    {Ω : H} (ground : J.cut 0 Ω = Ω)
variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ} {field : E →ₗ[ℂ] H} {T : FixedTurns S}
    {Φ : Fin T.n → ℝ → H} (B : RawPair C) (R : SeparatedPrice C Ω field T Φ)

variable {Q : Fin 2 → Module.End ℂ W} (L : ThinAction F Q (originalFZLowerBar851 q c))
local notation "M₀" => M false (L.send F.φ)
variable (unit : ‖Ω‖ = 1)
    (single : ∀ x, ∃ (t : ℝ) (_ : 0 < t) (a : FourMomentum → ℂ),
      BoundedSymbol a ∧ a 0 = 1 ∧ field x =
        J.read a ((M false (L.send (C.inc x))).matrix t Ω))
    (pair : ∀ k, ∀ᶠ s in atTop, ∃ (r t : ℝ) (_ : 0 < r) (_ : 0 < t)
      (a b : FourMomentum → ℂ), BoundedSymbol a ∧ BoundedSymbol b ∧ a 0 = 1 ∧ b 0 = 1 ∧
        Φ k s = J.read b ((M false (L.send F.φ)).matrix r (J.read a ((M false (L.send F.φ)).matrix t Ω))))


include B R scale ward deriv ground unit single pair in
theorem flux_square :
    physicalPoint (originalU06PointForm851 M₀) 0 0
      (physicalPoint (originalU06PointForm851 M₀) 0 0 Ω) = ξ • Ω := by
  refine ground_square (G) (K.physicalGenerators J deriv) ground unit B R _
    (flux_chiral K M q c scale ward L) (fun y => ?_) (fun k => ?_)
  · obtain ⟨t,ht,a,ha,hz,e⟩ := single (S.variation y)
    rw [e]
    exact flux_variation K M q c scale ward deriv ground L C y ht ha hz
  · filter_upwards [pair k] with s h
    obtain ⟨r,t,hr,ht,a,b,ha,hb,ha₀,hb₀,e⟩ := h
    exact ⟨r,t,hr,ht,a,b,ha,hb,ha₀,hb₀,by rw [e,flux_heat _ hr,flux_heat _ ht]⟩

include B R scale ward deriv ground unit single pair in
theorem flux_roster :
    J.cut 0 ((M₀).matrix 1 (J.cut 0 ((M₀).matrix 1 Ω))) = ξ • Ω := by
  rw [flux_heat _ zero_lt_one,heat_corner _ zero_lt_one ((J.cut_band 0).idem _),
    heat_corner _ zero_lt_one ground]
  exact flux_square K M q c scale ward deriv ground B R L unit single pair

#print axioms XuGap.NativeSchwartz.flux_square
#print axioms XuGap.NativeSchwartz.flux_roster
end XuGap.NativeSchwartz
