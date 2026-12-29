import PhysicalSelection.GroundWave
import CommonRing.ChiralSymbol

/-! An identity of mixed spectral measures. Weak charge tests on the
smooth domain suffice for arbitrary incoming and outgoing Hilbert vectors. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (S : Superalgebra J.resolution.smooth)
    (gen : ∀ j, IsTranslationGenerator J j (S.P j))
variable (x y : H)
    (left : ∀ i (w : J.resolution.smooth), ⟪x,(S.bar i w:H)⟫_ℂ = 0)
    (right : ∀ i (w : J.resolution.smooth), ⟪(S.Q i w:H),y⟫_ℂ = 0)

include gen left right in
theorem ground_wave_weak (p : FourMomentum) :
    ⟪x,J.U p y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let r := (gen 0).cutoff
  have h (n : ℕ) : ⟪J.cut n x,J.U p (J.cut n y)⟫_ℂ = ⟪J.cut n x,J.cut n y⟫_ℂ := by
    let a := r.core (Nat.cast_nonneg n) x
    let b := r.core (Nat.cast_nonneg n) y
    refine ground_wave S gen a b ?_ ?_ p
    · intro i
      apply Subtype.ext
      apply J.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
      intro w
      change ⟪w,S.Q i a⟫_ℂ = 0
      rw [← S.adj_bar,← inner_conj_symm]
      change conj ⟪J.cut n x,(S.bar i w:H)⟫_ℂ = 0
      rw [(J.cut_band _).hermitian,actualPresectorBar_cut J S r i (Nat.cast_nonneg n),left,map_zero]
    · intro i
      apply Subtype.ext
      apply J.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
      intro w
      change ⟪w,S.bar i b⟫_ℂ = 0
      rw [← S.adj]
      change ⟪(S.Q i w:H),J.cut n y⟫_ℂ = 0
      rw [← (J.cut_band _).hermitian,actualPresectorQ_cut J S r i (Nat.cast_nonneg n),right]
  have hx := J.cut_tendsto x
  have hy := J.cut_tendsto y
  exact tendsto_nhds_unique_of_eventuallyEq
    (hx.inner (𝕜 := ℂ) (((J.U p).continuous.tendsto y).comp hy))
    (hx.inner (𝕜 := ℂ) hy) (Eventually.of_forall h)

omit [CompleteSpace H] in
theorem ground_symbol {Ω : H} (ground : J.cut 0 Ω = Ω)
    {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
    J.read a Ω = a 0 • Ω := by
  have h : J.read a * J.cut 0 = a 0 • J.cut 0 := by
    unfold JointSpectrum.cut
    rw [← J.mul ha (energySymbol_bounded _),← J.scale _ (energySymbol_bounded _)]
    apply J.congr (ha.product (energySymbol_bounded _)) (BoundedSymbol.scale _ (energySymbol_bounded _))
    intro p hp
    by_cases e : p.1 ≤ 0
    · have hz : p = 0 := Prod.ext (by change p.1 = 0; linarith [norm_nonneg p.2])
        (norm_eq_zero.mp (le_antisymm (hp.trans e) (norm_nonneg _)))
      rw [hz]
    · simp [energySymbol,e]
  have eq := DFunLike.congr_fun h Ω
  simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,ground] using eq

include gen left right in
theorem ground_read {Ω : H} (ground : J.cut 0 Ω = Ω) (unit : ‖Ω‖ = 1)
    {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
    ⟪x,J.read a y⟫_ℂ = a 0 * ⟪x,J.cut 0 y⟫_ℂ := by
  let z := ⟪x,y⟫_ℂ • Ω
  have hh (p) : ⟪x,J.U p y⟫_ℂ = ⟪Ω,J.U p z⟫_ℂ := by
    rw [ground_wave_weak S gen x y left right]
    simp [z,J.fixed_of_ground ground,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
  rw [actualSectorsSameRead J x y Ω z hh ha,JointSpectrum.cut,
    actualSectorsSameRead J x y Ω z hh (energySymbol_bounded 0)]
  have hz : J.cut 0 z = z := by simp [z,ground]
  rw [ground_symbol hz ha,inner_smul_right]
  change _ = a 0 * ⟪Ω,J.cut 0 z⟫_ℂ
  rw [hz]

#print axioms XuGap.NativeSchwartz.ground_wave_weak
#print axioms XuGap.NativeSchwartz.ground_symbol
#print axioms XuGap.NativeSchwartz.ground_read
end XuGap.NativeSchwartz
