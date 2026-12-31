import ChargeLimit.FormalMatrix
import ChargeLimit.CovariantFamily

/-! Each character gives scalar field moments. The operator
relations are tested on the original domain before applying the
character. In particular no domain is evaluated at a character. -/
noncomputable section
open Paper Filter WeakDual
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W) (φ : F.Point)

lemma entry_ext (u : Word) {a b : Formal} (he : polynomial T a = polynomial T b) :
    readSum (F.value φ) (GNS.back u a) = readSum (F.value φ) (GNS.back u b) := by
  rw [← F.package_read,← F.package_read]
  apply congrArg
  apply Subtype.ext
  rw [package_val,package_val]
  apply ContinuousLinearMap.ext
  intro x
  rw [symbol_apply,symbol_apply,F.relation (show polynomial T (GNS.back u a) =
    polynomial T (GNS.back u b) by rw [polynomial_back,polynomial_back,he])]

lemma separate_value : Separate (F.value φ) := by
  intro a b l
  have hc : Continuous fun f => F.joint.element (a ++ (l,f)::b) :=
    (F.continuous_matrix a b l).subtype_mk (fun _ => F.joint.op_mem _)
  exact φ.val.continuous.comp hc

lemma unit : F.value φ [] = 1 := by
  have he : F.joint.element [] = 1 := Subtype.ext F.matrix_empty
  rw [value,he,map_one]

theorem fields (ha : Antisymmetric T) : FieldNumbers (F.value φ) where
  unit := F.unit φ
  positive := F.positive φ
  linear l z f g u v := by
    have he : polynomial T (ket ((l,z • f+g)::v)) =
        polynomial T (z • ket ((l,f)::v) + ket ((l,g)::v)) := by
      apply LinearMap.ext
      intro p
      simp only [map_add,map_smul,polynomial_ket,product,Module.End.mul_apply,
        LinearMap.add_apply,LinearMap.smul_apply,W.linear]
    simpa only [map_add,map_smul,back_entry,smul_eq_mul] using F.entry_ext φ u he
  tempered l u v := (F.separate_value φ).right u [] v l
  local_ l r f g h u v := by
    classical
    let z := if l.fermionic ∧ r.fermionic then (-1:ℂ) else 1
    have he : polynomial T (ket ((l,f)::(r,g)::v)) =
        polynomial T (z • ket ((r,g)::(l,f)::v)) := by
      apply LinearMap.ext
      intro p
      simp only [map_smul,polynomial_ket,product,Module.End.mul_apply,
        LinearMap.smul_apply,W.local_ l r f g h]
      rfl
    simpa only [map_smul,back_entry,smul_eq_mul] using F.entry_ext φ u he
  antisymmetric ρ σ α f u v := by
    have he : polynomial T (ket ((.strength ρ σ α,f)::v)) =
        polynomial T (-ket ((.strength σ ρ α,f)::v)) := by
      apply LinearMap.ext
      intro p
      simp only [map_neg,polynomial_ket,product,Module.End.mul_apply,LinearMap.neg_apply]
      exact ha ρ σ α f _
    simpa only [map_neg,back_entry] using F.entry_ext φ u he

theorem invariant_value (hs : Scalars W) : Invariant (entry (F.value φ)) := by
  intro a A u v
  rw [← gram_ket (entry (F.value φ)) u v,← gramWord_read,← gramWord_read,
    ← package_read,← package_read]
  apply congrArg
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [package_inner,package_inner,gramWord_read,gramWord_read,gram_ket]
  exact F.invariant hs x y a A u v

end ChargeLimit.Vacua.Family
