import ChargeLimit.FrameCovariance
import ChargeLimit.Realization

/-! Moving any word past a reducing projection, in matrix elements.
Only the estimates of the original aggregate theory are used for
the extension from compact to Schwartz words. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua.Frame
open Physical GNS
variable {T : QuantumTheory} {W : SectorBase T} [FiniteDimensional ℂ (Fixed W)]
    (F : Frame W) (i : Size W)

lemma compact_product {w : Word} (hw : CompactWord w) (v : T.domain) :
    ⟪F.Q i (vec (kinBase W) w),(v:T.H)⟫_ℂ =
    ⟪F.Q i T.vacuum,(reverseProduct T w v:T.H)⟫_ℂ := by
  have ha := (local_product T hw).1
  rw [vec,F.apply_vacuum _ ha,F.vacuum,inner_smul_left,inner_smul_left,
    image W ha (product_adj (kinBase W) w)]

lemma block_product (w : Word) (v : T.domain) :
    ⟪F.Q i (vec (kinBase W) w),(v:T.H)⟫_ℂ =
    ⟪F.Q i T.vacuum,(reverseProduct T w v:T.H)⟫_ℂ := by
  have ht : Tendsto (fun n => (reverseProduct T (truncate n w) v:T.H)) atTop
      (𝓝 (reverseProduct T w v:T.H)) := by
    have he := (word_acts (kinBase W) (graphEnergy (kinBase W) W.tempered) w).2.on_const v
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (he.norm.vanish fun _ => norm_nonneg _)
  refine tendsto_nhds_unique
    (((((F.Q i).continuous.tendsto _).comp (vec_cuts W w)).inner (𝕜:=ℂ)
      (tendsto_const_nhds (x:=(v:T.H)))).congr' ?_)
    ((tendsto_const_nhds (x:=F.Q i T.vacuum)).inner (𝕜:=ℂ) ht)
  exact Eventually.of_forall fun n => F.compact_product i (truncated_compact n w) v

lemma block_field (l : Paper.Field) (f : Test) (u v : Word) :
    ⟪F.Q i (vec (kinBase W) ((l,f)::u)),(vec (kinBase W) v:T.H)⟫_ℂ =
      ∑ j, conjugation l j *
        ⟪F.Q i (vec (kinBase W) u),(vec (kinBase W) ((j,mirror f)::v):T.H)⟫_ℂ := by
  rw [F.block_product,reverseProduct,Module.End.mul_apply,← F.block_product]
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul,
    inner_sum,inner_smul_right]
  rfl

def L (i : Size W) : T.H →L[ℂ] T.H := (F.c i)⁻¹ • F.Q i

theorem L_vacuum : F.L i T.vacuum = (F.e i:T.H) := by
  rw [L,smul_apply,F.vacuum,inv_smul_smul₀ (F.nonzero i)]

theorem weighted_inner (u v : T.H) :
    (F.weight i:ℂ) * ⟪F.L i u,F.L i v⟫_ℂ = ⟪F.Q i u,v⟫_ℂ := by
  rw [L,smul_apply,smul_apply,inner_smul_left,
    inner_smul_right,← F.self,F.idempotent]
  rw [weight,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_inv₀]
  field_simp [F.nonzero i]

def number (i : Size W) (w : Word) : ℂ :=
  ⟪F.L i T.vacuum,F.L i (vec (kinBase W) w)⟫_ℂ

theorem entry_eq (u v : Word) :
    entry (F.number i) u v = ⟪F.L i (vec (kinBase W) u),F.L i (vec (kinBase W) v)⟫_ℂ := by
  induction u generalizing v with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    apply mul_left_cancel₀ (show (F.weight i:ℂ) ≠ 0 by exact_mod_cast (F.pos i).ne')
    rw [entry,F.weighted_inner,F.block_field,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ih,mul_left_comm,F.weighted_inner]

end ChargeLimit.Vacua.Frame
