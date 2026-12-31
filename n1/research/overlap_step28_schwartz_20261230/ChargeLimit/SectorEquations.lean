import ChargeLimit.CharacterFields

/-! Simultaneous transfer of all exact polynomial field identities.
Only the aggregate domain is used to establish an identity. The
sector domain in this statement is the algebraic word domain. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T R : QuantumTheory} {W : SectorBase T}

def attach (w : Word) : End :=
  Finsupp.linearCombination ℂ (fun u => ket (u ++ w))

@[simp] lemma attach_ket (w v : Word) : attach w (ket v) = ket (v ++ w) := by
  simp [attach,ket]

theorem polynomial_attach (R : QuantumTheory) (w : Word) (a : Formal) :
    polynomial R (attach w a) = polynomial R a * product R w := by
  induction a using atom_induction with
  | hz => simp
  | ha _ _ ih ik => rw [map_add,map_add,map_add,ih,ik,add_mul]
  | hs z v => rw [map_smul,map_smul,map_smul,attach_ket,polynomial_ket,polynomial_ket,
      product_append,smul_mul_assoc]

lemma polynomial_pair (V : Kinematics R) (u w : Word) (a : Formal) :
    ⟪(vec V u:R.H),(polynomial R a (vec V w):R.H)⟫_ℂ =
      readSum (vacuumNumber V) (back u (attach w a)) := by
  induction a using atom_induction with
  | hz => simp
  | ha _ _ ih ik => simp only [map_add,LinearMap.add_apply,Submodule.coe_add,
      inner_add_right,ih,ik]
  | hs z v =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,
      polynomial_ket,attach_ket,back_entry,smul_eq_mul]
    rw [← inner_eq]
    simp only [vec,product_append,Module.End.mul_apply]

def Preserves (T R : QuantumTheory) : Prop :=
  ∀ a b : Formal, polynomial T a = polynomial T b → polynomial R a = polynomial R b

theorem Family.preserves (F : Family W) (φ : F.Point) (U : SectorBase R)
    (hd : WordCore U) (he : vacuumNumber (kinBase U) = F.value φ) : Preserves T R := by
  intro a b hab
  let V := kinBase U
  have hw (w : Word) : polynomial R a (vec V w) = polynomial R b (vec V w) := by
    apply Subtype.ext
    apply (total U).eq_of_inner_right ℂ
    intro v
    induction v using atom_induction with
    | hz => simp
    | ha _ _ ih ik => rw [map_add,inner_add_left,inner_add_left,ih,ik]
    | hs z u =>
      rw [map_smul,inner_smul_left,inner_smul_left,evaluation_ket,
        polynomial_pair,polynomial_pair,he]
      exact congrArg _ (F.entry_ext φ u (show polynomial T (attach w a) =
        polynomial T (attach w b) by rw [polynomial_attach,polynomial_attach,hab]))
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := domain_onto U hd x
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
  | hs z w => rw [map_smul,map_smul,map_smul,domainEval_ket,hw]

end ChargeLimit.Vacua
