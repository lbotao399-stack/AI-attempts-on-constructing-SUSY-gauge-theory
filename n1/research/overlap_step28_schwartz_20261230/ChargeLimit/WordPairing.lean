import ChargeLimit.GNS

/-! Numerical adjoint recursion for the given Majorana convention.
The pairing of two words is determined by the one-row vacuum data. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical

def entry (m : Word → ℂ) : MatrixEntry
  | [],v => m v
  | (l,f)::u,v => ∑ j, conjugation l j * entry m u ((j,mirror f)::v)

def prepend (l : Paper.Field) (f : Test) : End :=
  Finsupp.linearCombination ℂ (fun w => ket ((l,f)::w))

@[simp] lemma prepend_ket (l : Paper.Field) (f : Test) (w : Word) :
    prepend l f (ket w) = ket ((l,f)::w) := by
  unfold prepend ket
  rw [Finsupp.linearCombination_single,one_smul]

def reverseField (l : Paper.Field) (f : Test) : End :=
  ∑ j, conjugation l j • prepend j (mirror f)

lemma single_eq (w : Word) (z : ℂ) : Finsupp.single w z = z • ket w := by
  simp [ket]

theorem atom_induction {p : Formal → Prop} (hz : p 0) (ha : ∀ u v, p u → p v → p (u+v))
    (hs : ∀ (z : ℂ) w, p (z • ket w)) (u : Formal) : p u := by
  refine Finsupp.induction_linear (motive:=p) u hz ha ?_
  intro w z
  rw [single_eq]
  exact hs z w

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma extends_pair {A B C D : Formal →ₗ[ℂ] H}
    (h : ∀ u v, ⟪A (ket u),B (ket v)⟫_ℂ = ⟪C (ket u),D (ket v)⟫_ℂ) (u v : Formal) :
    ⟪A u,B v⟫_ℂ = ⟪C u,D v⟫_ℂ := by
  induction u using atom_induction with
  | hz => simp
  | ha a b h₁ h₂ => rw [map_add,map_add,inner_add_left,inner_add_left,h₁,h₂]
  | hs z w =>
    rw [map_smul,map_smul,inner_smul_left,inner_smul_left]
    apply congrArg
    induction v using atom_induction with
    | hz => simp
    | ha a b h₁ h₂ => rw [map_add,map_add,inner_add_right,inner_add_right,h₁,h₂]
    | hs t y => rw [map_smul,map_smul,inner_smul_right,inner_smul_right,h]

lemma pairing_of_basis (v : Word → H) (K : MatrixEntry)
    (h : ∀ u w, ⟪v u,v w⟫_ℂ = K u w) (a b : Formal) :
    ⟪Finsupp.linearCombination ℂ v a,Finsupp.linearCombination ℂ v b⟫_ℂ = gram K a b := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,gram]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,
    inner_smul_right,h,starRingEnd_apply,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem positive_of_basis (v : Word → H) (K : MatrixEntry)
    (h : ∀ u w, ⟪v u,v w⟫_ℂ = K u w) : Positive K := by
  constructor
  · intro u w
    rw [← h,← h,← starRingEnd_apply,inner_conj_symm]
  · intro a
    rw [← pairing_of_basis v K h a a]
    exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

end ChargeLimit.GNS
