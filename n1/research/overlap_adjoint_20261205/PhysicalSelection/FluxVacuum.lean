import PhysicalSelection.FluxLower

/-! The odd primary row eliminates the neutral variation between arbitrary
ground vectors. No sectorwise odd Ward law or ground rank is used here. -/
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


include scale ward deriv ground in
omit [FiniteDimensional ℂ E] in
theorem flux_variation (C : CommonRead F S ξ) (y : Y) {t : ℝ} (ht : 0 < t)
    {a : FourMomentum → ℂ} (ha : BoundedSymbol a) (hz : a 0 = 1) :
    J.cut 0 (J.read a ((M false (L.send (C.inc (S.variation y)))).matrix t Ω)) = 0 := by
  rw [ground_outer ha hz,flux_heat _ ht,heat_corner _ ht ground]
  apply ext_inner_left ℂ
  intro u
  let x : D := (J.input 0).includeBand u
  let v : D := (J.input 0).includeBand Ω
  have hx : J.cut 0 x = x := (J.cut_band 0).idem u
  have hv : J.cut 0 v = v := (J.cut_band 0).idem Ω
  have hx' := (ground_kill (G) (K.physicalGenerators J deriv) x hx 1).1
  have hv' := (ground_kill (G) (K.physicalGenerators J deriv) v hv 1).2
  have e := flux_lower K M q c scale ward 1 true (L.send (C.pre y)) x v
  simp only [if_true,hx',hv',map_zero,LinearMap.zero_apply,add_zero] at e
  rw [physicalPoint_element,inner_zero_right,C.image,L.right]
  change originalU06Read851 (M false (L.r • originalFZLowerBar851 q c 1 (L.send (C.pre y)))) 0 x v = 0
  rw [flux_word_scale M scale]
  exact (congrArg (L.r * ·) e.symm).trans (mul_zero _)

#print axioms XuGap.NativeSchwartz.flux_variation
end XuGap.NativeSchwartz
