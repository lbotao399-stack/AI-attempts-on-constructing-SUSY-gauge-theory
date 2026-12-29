import PhysicalSelection.BasisSquare

/-! All observations are made on the same original fields, action and
vacuum. A common dotted label is used on the complex and on the primary
heat rows. Homogeneity of the heat matrices follows from the point labels. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ) (B : RawPair C)
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] (K : OriginalU11RawFlux851 (V := U) J)
    (Z : ContinuumFields J.resolution (Bool × W))
    (M : Bool × W → OriginalU06HeatFamily851 J)
    {Q : Fin 2 → Module.End ℂ W} (q : Fin 2 → Module.End ℂ W) (c : ℂ)
    (T : ThinAction F Q (originalFZLowerBar851 q c))

structure PhysicalPair where
  frame : Z.susy = K.physicalLower J
  ground : J.cut 0 Z.vacuum = Z.vacuum
  deriv : ∀ (j : Fin 4) (v : J.resolution.smooth),
      HasDerivAt (fun t : ℝ => J.U (t • coordinateAxis j) v)
        (Complex.I • ((if j = 0 then originalRawP851 J K j else -(originalRawP851 J K j)) v:H)) 0
  smear : ∀ i f, (Z.smear i f).act = originalU06ActualSmear851 (M i) f
  linear : ∀ p u v, ∃ l : W →ₗ[ℂ] ℂ, ∀ w, (Z.form (p,w)).read 0 u v = l w
  ward : ∀ i p w, originalU11PointHeatMatrix851 K (M (p,w)) (M (!p,c • q i w)) p
    (K.q i) (K.bar i)
  turn : FixedTurns S
  field : E →ₗ[ℂ] H
  Φ : Fin turn.n → ℝ → H
  price : SeparatedPrice C (Z.vacuum:H) field turn Φ
  single : ∀ x, ∃ (t : ℝ) (_ : 0 < t) (a : FourMomentum → ℂ),
    BoundedSymbol a ∧ a 0 = 1 ∧ field x =
      J.read a ((M (false,T.send (C.inc x))).matrix t Z.vacuum)
  pair : ∀ k, ∀ᶠ s in atTop, ∃ (r t : ℝ) (_ : 0 < r) (_ : 0 < t)
      (a b : FourMomentum → ℂ), BoundedSymbol a ∧ BoundedSymbol b ∧ a 0 = 1 ∧ b 0 = 1 ∧
        Φ k s = J.read b ((M (false,T.send F.φ)).matrix r
          (J.read a ((M (false,T.send F.φ)).matrix t Z.vacuum)))

variable {C K Z M q c T} (P : PhysicalPair C K Z M q c T)
local notation "sc" => (false,T.send F.φ)

include P in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.scale (p : Bool) (w : W) (z : ℂ) (t : ℝ) (ht : 0 < t) :
    (M (p,z • w)).matrix t = z • (M (p,w)).matrix t := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  obtain ⟨l,hl⟩ := P.linear p (smoothed J ht u) (smoothed J ht v)
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,flux_heat _ ht,flux_heat _ ht,
    heat_entry,heat_entry]
  change originalU06Read851 _ 0 _ _ = z * originalU06Read851 _ 0 _ _
  rw [originalU06PhysicalPointRead851 Z M P.smear,originalU06PhysicalPointRead851 Z M P.smear,
    hl,hl,map_smul,smul_eq_mul]

include B P in
theorem PhysicalPair.roster :
    J.cut 0 ((M sc).matrix 1 (J.cut 0 ((M sc).matrix 1 Z.vacuum))) = ξ • (Z.vacuum:H) :=
  flux_roster K (fun p w => M (p,w)) q c (fun p w z n => P.scale p w z _ (originalWordHeatTime_pos851 n))
    P.ward P.deriv P.ground B P.price T Z.normalized P.single P.pair

#print axioms XuGap.NativeSchwartz.PhysicalPair
#print axioms XuGap.NativeSchwartz.PhysicalPair.scale
#print axioms XuGap.NativeSchwartz.PhysicalPair.roster
end XuGap.NativeSchwartz
