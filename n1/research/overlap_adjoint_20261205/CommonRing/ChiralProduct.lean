import CommonRing.ChiralTranslation

/-! Factorization on the original smooth core by the closed convex hull of translations. No rate of clustering or energy gap enters. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {H L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group L] [TopologicalSpace L] {S : JointSpectrum H} (Z : ContinuumSector S L ι)

local notation "Ω" => Z.fields.vacuum
local notation "D" => S.resolution.smooth
local notation "P" => Z.fields.susy

theorem vacuum_constant (u v : H)
    (h : ∀ x, ⟪u,S.move x v⟫_ℂ = ⟪u,v⟫_ℂ) :
    ⟪u,v⟫_ℂ = ⟪u,(Ω:H)⟫_ℂ * ⟪(Ω:H),v⟫_ℂ := by
  let w := v - ⟪(Ω:H),v⟫_ℂ • (Ω:H)
  have hw : ⟪(Ω:H),w⟫_ℂ = 0 := by
    simp only [w,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      Z.fields.normalized,one_pow,algebraMap.coe_one,mul_one,sub_self]
  have ha : ∀ x, ⟪u,S.move x w⟫_ℂ = ⟪u,w⟫_ℂ := by
    intro x
    rw [show w = _ from rfl,map_sub,map_smul,Z.move_vac,inner_sub_right,h,inner_sub_right]
  have b : ‖⟪u,w⟫_ℂ‖ ≤ 0 := by
    refine Z.translations.far_constant (w := u) (v := w) hw (fun _ => 0)
      (fun x => Eventually.of_forall (fun _ => ?_))
    change ‖⟪u,S.move (0+x) w⟫_ℂ - ⟪u,w⟫_ℂ‖ ≤ 0
    rw [ha,sub_self,norm_zero]
  have e := norm_le_zero_iff.mp b
  rw [show w = v - _ from rfl,inner_sub_right,inner_smul_right,mul_comm,sub_eq_zero] at e
  exact e

theorem chiral_product (X : CoreField (D)) (v : D)
    (left : ∀ i, (P).dotted i false X.act = 0)
    (right : ∀ i, (P).bar i v = 0) :
    ⟪(Ω:H),(X.act v:H)⟫_ℂ = ⟪(Ω:H),(X.act Ω:H)⟫_ℂ * ⟪(Ω:H),(v:H)⟫_ℂ := by
  let u : H := X.back Ω
  have h (w : D) : ⟪u,(w:H)⟫_ℂ = ⟪(Ω:H),(X.act w:H)⟫_ℂ := X.reverse.formal Ω w
  have hx (i : Fin 2) (w : D) : ⟪u,((P).bar i w:H)⟫_ℂ = 0 := by
    rw [h,← chiral_commute P X.act left]
    change ⟪Ω,(P).bar i (X.act w)⟫_ℂ = 0
    rw [← (P).adj,(Z.vacuum_susy i).1,inner_zero_left]
  rw [← h,← h]
  exact vacuum_constant Z u v (chiral_translation Z (innerSL ℂ u) hx v right)

theorem chiral_pair (X Y : CoreField (D))
    (left : ∀ i, (P).dotted i false X.act = 0) (right : ∀ i, (P).dotted i false Y.act = 0) :
    ⟪(Ω:H),(X.act (Y.act Ω):H)⟫_ℂ =
      ⟪(Ω:H),(X.act Ω:H)⟫_ℂ * ⟪(Ω:H),(Y.act Ω:H)⟫_ℂ := by
  apply chiral_product Z X (Y.act Ω) left
  intro i
  rw [chiral_commute P Y.act right,(Z.vacuum_susy i).2,map_zero]

#print axioms XuGap.NativeSchwartz.vacuum_constant
#print axioms XuGap.NativeSchwartz.chiral_product
#print axioms XuGap.NativeSchwartz.chiral_pair
end XuGap.NativeSchwartz
