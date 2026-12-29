import PhysicalSelection.GroundProduct
import PhysicalSelection.SeparatedPrice

/-! The unselected vacuum and its measured positive-time pair. Only the
fixed orientations used for the finite-dimensional rotation test enter. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (G : Superalgebra J.resolution.smooth)
    (gen : ∀ j, IsTranslationGenerator J j (G.P j))
    {Ω : H} (ground : J.cut 0 Ω = Ω) (unit : ‖Ω‖ = 1)
local notation "D" => J.resolution.smooth

omit [CompleteSpace H] in
theorem ground_outer {a : FourMomentum → ℂ} (ha : BoundedSymbol a) (h₀ : a 0 = 1) (v : H) :
    J.cut 0 (J.read a v) = J.cut 0 v := by
  rw [← ContinuousLinearMap.mul_apply,JointSpectrum.cut,← J.mul (energySymbol_bounded 0) ha,
      show (fun p => energySymbol 0 p * a p) = (fun p => a p * energySymbol 0 p) from
        funext fun p => mul_comm _ _,J.mul ha (energySymbol_bounded 0),ContinuousLinearMap.mul_apply]
  change J.read a (J.cut 0 v) = J.cut 0 v
  rw [ground_symbol ((J.cut_band 0).idem v) ha,h₀,one_smul]

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ} {field : E →ₗ[ℂ] H} {T : FixedTurns S}
    {Φ : Fin T.n → ℝ → H} (B : RawPair C) (R : SeparatedPrice C Ω field T Φ)

include B R ground in
omit [CompleteSpace H] in
theorem compressed_pair (v : H)
    (ward : ∀ y, J.cut 0 (field (S.variation y)) = 0)
    (pair : ∀ k, ∀ᶠ t in atTop, J.cut 0 (Φ k t) = v) : v = ξ • Ω := by
  apply ext_inner_left ℂ
  intro u
  have ht := SeparatedPrice.exact B R (J.cut 0 u) ⟪u,v⟫_ℂ (fun y => by
    rw [(J.cut_band _).hermitian,ward,inner_zero_right]) (fun k => by
      filter_upwards [pair k] with t h
      rw [(J.cut_band _).hermitian,h])
  rwa [(J.cut_band _).hermitian,ground,← inner_smul_right] at ht

include B R gen ground unit in
theorem ground_square (M : PointForm J.resolution.pieces)
    (ch : ∀ i (u v : D), M.read 0 (G.Q i u) v = M.read 0 u (G.bar i v))
    (ward : ∀ y, J.cut 0 (field (S.variation y)) = 0)
    (pair : ∀ k, ∀ᶠ s in atTop, ∃ (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
      (a b : FourMomentum → ℂ), BoundedSymbol a ∧ BoundedSymbol b ∧ a 0 = 1 ∧ b 0 = 1 ∧
        Φ k s = J.read b (heatInsert M hr (J.read a (heatInsert M ht Ω)))) :
    physicalPoint M 0 0 (physicalPoint M 0 0 Ω) = ξ • Ω := by
  refine compressed_pair ground B R _ ward (fun k => ?_)
  filter_upwards [pair k] with s hs
  obtain ⟨r,t,hr,ht,a,b,ha,hb,ha₀,hb₀,h⟩ := hs
  rw [h,ground_outer hb hb₀,ground_heat_product G gen ground unit M ch hr ht ha ha₀ ground]

#print axioms XuGap.NativeSchwartz.ground_outer
#print axioms XuGap.NativeSchwartz.compressed_pair
#print axioms XuGap.NativeSchwartz.ground_square
end XuGap.NativeSchwartz
