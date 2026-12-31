import ChargeLimit.BlockProduct
import ChargeLimit.AggregateEnergy

/-! The full scalar field laws, including the Schwartz topology and the
specified Majorana adjoint matrix, descend to each projected block. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical GNS GNS.Realization

def Antisymmetric (T : QuantumTheory) : Prop :=
  ∀ ρ σ α f u, T.field (.strength ρ σ α) f u = -T.field (.strength σ ρ α) f u

namespace Frame
variable {T : QuantumTheory} {W : SectorBase T} [FiniteDimensional ℂ (Fixed W)]
    (F : Frame W) (i : Size W)

theorem fields (hs : Antisymmetric T) : FieldNumbers (F.number i) where
  unit := by
    change ⟪F.L i T.vacuum,F.L i T.vacuum⟫_ℂ = _
    rw [F.L_vacuum,inner_self_eq_norm_sq_to_K]
    change (‖F.e i‖:ℂ)^2 = 1
    rw [F.e.orthonormal.norm_eq_one,Complex.ofReal_one,one_pow]
  positive := positive_of_basis (fun w => F.L i (vec (kinBase W) w)) _
    (fun u v => (F.entry_eq i u v).symm)
  linear l z f g u v := by
    simp only [F.entry_eq,vec,product,Module.End.mul_apply,W.linear,Submodule.coe_add,
      Submodule.coe_smul,map_add,map_smul,inner_add_right,inner_smul_right]
  tempered l u v := by
    simp only [F.entry_eq]
    exact continuous_const.inner ((F.L i).continuous.comp (continuous_slot W [] v l))
  local_ l r f g h u v := by
    simp only [F.entry_eq,vec,product,Module.End.mul_apply,W.local_ l r f g h,
      Submodule.coe_smul,map_smul,inner_smul_right]
  antisymmetric ρ σ α f u v := by
    rw [F.entry_eq,F.entry_eq]
    change ⟪_,F.L i (T.field _ f (vec (kinBase W) v))⟫_ℂ = _
    rw [hs ρ σ α f,Submodule.coe_neg,map_neg,inner_neg_right]
    rfl

theorem gram_eq (u v : Formal) :
    gram (entry (F.number i)) u v =
      ⟪F.L i (evaluation (kinBase W) u),F.L i (evaluation (kinBase W) v)⟫_ℂ := by
  rw [← pairing_of_basis (fun w => F.L i (vec (kinBase W) w)) _
    (fun a b => (F.entry_eq i a b).symm)]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]

lemma L_commute (a : X) (S : Spin) (x : T.H) :
    F.L i (T.poincare a S x) = T.poincare a S (F.L i x) := by
  rw [L,smul_apply,smul_apply,F.commute,map_smul]

theorem symmetric_state : GNS.Invariant (entry (F.number i)) := by
  intro a S u v
  rw [F.gram_eq,← motion_ket,← motion_ket,Realization.move,Realization.move,F.L_commute,F.L_commute,
    LinearIsometryEquiv.inner_map_map,evaluation_ket,evaluation_ket,F.entry_eq]

theorem energy (ha : Antisymmetric T) (hs : SpectrumCondition T) :
    EnergyNumbers (entry (F.number i)) := by
  apply (energy_iff_table (F.fields i ha) (F.symmetric_state i)).mpr
  intro f hf w _
  have ht := quadrature_tend W f (ket w)
  have hz : (translations W).smear f (evaluation (kinBase W) (ket w)) = 0 := hs f hf _
  rw [hz] at ht
  have he := ((F.L i).continuous.tendsto _).comp ht
  rw [map_zero] at he
  have hh := he.norm.pow 2
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  exact hh.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [square,F.gram_eq]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm)

end Frame
end ChargeLimit.Vacua
