import CommonRing.ChiralSmear
import XuGap.ActualSectorsSameRead
import XuGap.CyclicMultiplier

/-! Insert a bounded Borel function of the four translation generators between the two unbounded smears. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)
local notation "Ω" => Z.fields.vacuum
local notation "D" => J.resolution.smooth

theorem vacuum_symbol {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
    J.read a Ω = a 0 • (Ω:H) := by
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
  have eq := DFunLike.congr_fun h (Ω:H)
  simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,Z.ground] using eq

theorem chiral_symbol (X Y : CoreField (D))
    (left : ∀ i, Z.fields.susy.dotted i false X.act = 0)
    (right : ∀ i, Z.fields.susy.dotted i false Y.act = 0)
    {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
    ⟪(X.back Ω:H),J.read a (Y.act Ω)⟫_ℂ =
      a 0 * (⟪(Ω:H),(X.act Ω:H)⟫_ℂ * ⟪(Ω:H),(Y.act Ω:H)⟫_ℂ) := by
  let z := ⟪(Ω:H),(Y.act Ω:H)⟫_ℂ
  have h (x : FourMomentum) :
      ⟪(X.back Ω:H),J.U x (Y.act Ω)⟫_ℂ = ⟪(X.back Ω:H),J.U x (z • (Ω:H))⟫_ℂ := by
    have hb (i : Fin 2) (w : D) : ⟪(X.back Ω:H),(Z.fields.susy.bar i w:H)⟫_ℂ = 0 := by
      refine (X.reverse.formal Ω (Z.fields.susy.bar i w)).trans ?_
      change ⟪Ω,X.act (Z.fields.susy.bar i w)⟫_ℂ = 0
      rw [← chiral_commute _ _ left,← Z.fields.susy.adj,(Z.vacuum_susy i).1,inner_zero_left]
    have hy (i) : Z.fields.susy.bar i (Y.act Ω) = 0 := by
      rw [chiral_commute _ _ right,(Z.vacuum_susy i).2,map_zero]
    have hh := chiral_translation Z (innerSL ℂ (X.back Ω:H)) hb (Y.act Ω) hy (jointVector x)
    change ⟪(X.back Ω:H),J.U x (Y.act Ω)⟫_ℂ = ⟪(X.back Ω:H),(Y.act Ω:H)⟫_ℂ at hh
    have hX (w : D) : ⟪(X.back Ω:H),(w:H)⟫_ℂ = ⟪(Ω:H),(X.act w:H)⟫_ℂ := X.reverse.formal Ω w
    rw [hh,map_smul,J.fixed_of_ground Z.ground,inner_smul_right,hX,hX,chiral_pair Z X Y left right,mul_comm z]
  rw [actualSectorsSameRead J _ _ _ _ h ha,map_smul,vacuum_symbol Z ha,
    inner_smul_right,inner_smul_right]
  have e : ⟪(X.back Ω:H),(Ω:H)⟫_ℂ = ⟪(Ω:H),(X.act Ω:H)⟫_ℂ := X.reverse.formal Ω Ω
  rw [e]
  unfold z
  ring

#print axioms XuGap.NativeSchwartz.vacuum_symbol
#print axioms XuGap.NativeSchwartz.chiral_symbol
end XuGap.NativeSchwartz
