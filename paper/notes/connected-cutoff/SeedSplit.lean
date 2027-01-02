import YM.CF.Fock.Reap
import YM.CF.Reflect.Cone

/-! # The fixed skew pairing across the reflection plane

The two cuts have different roles. The set s specifies the occupied
reference and S is the positive half-lattice. A pairing that preserves
the halves gives an even seed on S and its reflected copy. The elementary
cut calculations follow the generic part of YM.CF.Reflect.Initial.
-/
namespace Paper.Reflection
open YM.CF YM.CF.Fock YM.CF.Reflect Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BoundedContinuousFunction
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

private theorem seed_add (s : Finset n) (A B : Op n) :
    seedR s (A+B) = seedR s A + seedR s B := by
  unfold seedR
  rw [star_add]
  simp only [mul_add,add_mul,dyad_plus,smul_add]
  abel

private theorem seed_crop (A : Op n) (s S : Finset n) :
    cutM s * (cutM S * A * cutM S) * cutM s =
      cutM (s ∩ S) * A * cutM (s ∩ S) := by
  ext i j
  unfold cutM
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,mem_inter]
  by_cases h : i ∈ s <;> by_cases g : i ∈ S <;>
    by_cases k : j ∈ s <;> by_cases u : j ∈ S <;> simp [h,g,k,u]

theorem seed_sector (s S : Finset n) (J : Op n) :
    Sector S false (seedR s (cutM S * J * cutM S)) := by
  unfold seedR
  apply Sector.scale
  apply Sector.add
  · rw [star_mul,star_mul,(cutM_idp S).isSelfAdjoint,← mul_assoc (cutM S),seed_crop]
    unfold dyad
    apply Sector.sumS
    intro i _
    apply Sector.sumS
    intro j _
    by_cases h : i ∈ S ∧ j ∈ S
    · exact ((Sector.down _ h.1).mul (Sector.down _ h.2)).scale _
    unfold cutM
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [mem_inter]
    split_ifs <;> first | tauto | (simp; apply Sector.zero)
  · rw [seed_crop]
    unfold dyad
    apply Sector.sumS
    intro i _
    apply Sector.sumS
    intro j _
    by_cases h : i ∈ S ∧ j ∈ S
    · exact ((Sector.up _ h.1).mul (Sector.up _ h.2)).scale _
    unfold cutM
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [mem_inter]
    split_ifs <;> first | tauto | (simp; apply Sector.zero)

variable {s S : Finset n} {U : UNI n} {J : Op n}

private theorem seed_blocks (hc : Commute (cutM S) J) :
    cutM Sᶜ * J * cutM Sᶜ + cutM S * J * cutM S = J := by
  have ht : cutM Sᶜ * J = J * cutM Sᶜ := by
    rw [dim_cut,sub_mul,mul_sub,one_mul,mul_one,hc.eq]
  rw [ht,hc.eq,mul_assoc J (cutM Sᶜ),mul_assoc J (cutM S),
    (cutM_idp Sᶜ).isIdempotentElem.eq,(cutM_idp S).isIdempotentElem.eq,
    ← mul_add,dim_cut,sub_add_cancel,mul_one]

theorem seed_split (hS : twist U (cutM S) = cutM Sᶜ)
    (hs : twist U (cutM sᶜ) = cutM s) (hJ : congrC U J = J)
    (hc : Commute (cutM S) J) (hj : Jᵀ = -J) :
    seedR s J = theta U (seedR s (cutM S * J * cutM S)) +
      seedR s (cutM S * J * cutM S) := by
  have he : (cutM S * J * cutM S)ᵀ = -(cutM S * J * cutM S) := by
    simpa only [self_t] using skew_form (A := cutM S) hj
  have ht : congrC U (cutM S * J * cutM S) = cutM Sᶜ * J * cutM Sᶜ := by
    have e := board_twist U (cutM S) J
    rw [hS,hJ] at e
    simpa only [YM.CF.Fock.body,cut_real] using e.symm
  rw [theta_seed s U _ hs he,ht,← seed_add,seed_blocks hc]

/-- Constant initial operator on any space of half configurations. -/
theorem seed_cloud (D : Type*) [TopologicalSpace D] [Nonempty D]
    (hS : twist U (cutM S) = cutM Sᶜ)
    (hs : twist U (cutM sᶜ) = cutM s) (hJ : congrC U J = J)
    (hc : Commute (cutM S) J) (hj : Jᵀ = -J) :
    BoundedContinuousFunction.const (D × D) (exp (seedR s J)) ∈ Cloud U S D := by
  let F : CBox D n := BoundedContinuousFunction.const D (seedR s (cutM S * J * cutM S))
  have hf : Hut S false F := fun _ => seed_sector s S J
  have e : BoundedContinuousFunction.const (D × D) (exp (seedR s J)) =
      exp (opposite U F + direct F + 0) := by
    ext x : 1
    rw [add_zero,eval_exp]
    exact congrArg exp (seed_split hS hs hJ hc hj)
  rw [e]
  exact attendsCone F 0 hf Faced.zero hS

/-- The actual pair wave is obtained from the occupied reference,
including its Pfaffian phase, by a member of the reflection cone. -/
theorem seed_pair_cloud (D : Type*) [TopologicalSpace D] [Nonempty D]
    (hS : twist U (cutM S) = cutM Sᶜ)
    (hs : twist U (cutM sᶜ) = cutM s) (hJ : congrC U J = J)
    (hc : Commute (cutM S) J) (hj : Jᵀ = -J)
    (hu : J ∈ unitary (Op n)) (hr : Commute (cutM s) J) :
    ∃ A : CSeat D n, A ∈ Cloud U S D ∧
      ∀ x : D × D, acts (A x) (filled (cutM s) J) = pairWave J := by
  refine ⟨_,seed_cloud D hS hs hJ hc hj,?_⟩
  intro x
  rw [filled,cutLine,cut_oneAct]
  exact (ripe s ⟨J,hu⟩ hj hr).symm

end
end Paper.Reflection
