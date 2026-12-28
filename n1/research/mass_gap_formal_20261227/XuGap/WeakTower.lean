import XuGap.WeakVariation

/-!
# Lifting weak commutators to the rapid energy domain

All repeated time commutators are tested only against smooth
vectors. Insert a finite energy projection on the left, iterate,
then pass simultaneously to the limit in all coordinates of the
closed energy tower. No domain invariance of the original
bounded operator is presumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

def TimeChain (B : ℕ → H →L[ℂ] H) : Prop :=
  ∀ k (u v : S.resolution.smooth),
    ⟪(X.fields.susy.P 0 u:H), B k v⟫_ℂ =
    ⟪(u:H),B k (X.fields.susy.P 0 v) + B (k+1) v⟫_ℂ

variable {X} {B : ℕ → H →L[ℂ] H} (h : TimeChain X B)

include h in
theorem TimeChain.project (k n : ℕ) (v : S.resolution.smooth) :
    X.fields.susy.shiftEnergy (X.energy.core (Nat.cast_nonneg n) (B k v)) =
      X.energy.core (Nat.cast_nonneg n) (B k (X.fields.susy.shiftEnergy v) + B (k+1) v) := by
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro u
  let p := X.energy.core (Nat.cast_nonneg n)
  let w := p (B k v)
  have hf : S.cut n (X.fields.susy.P 0 w) = (X.fields.susy.P 0 w : H) := by
    rw [X.energy.reduce _ (Nat.cast_nonneg n)]
    exact congrArg (fun z => (X.fields.susy.P 0 z : H))
      (Subtype.ext (X.energy.core_fixed (Nat.cast_nonneg n) (B k v)))
  have ht : ⟪u,(X.fields.susy.P 0 w : H)⟫_ℂ =
      ⟪u,S.cut n (B k (X.fields.susy.P 0 v) + B (k+1) v)⟫_ℂ := by
    rw [← hf, ← X.energy.hermitian _ (Nat.cast_nonneg n),
      ← X.energy.hermitian _ (Nat.cast_nonneg n)]
    change ⟪p u,X.fields.susy.P 0 w⟫_ℂ = ⟪(p u:H),_⟫_ℂ
    rw [← X.symmetric 0]
    change ⟪(X.fields.susy.P 0 (p u):H),S.cut n (B k v)⟫_ℂ = _
    rw [← X.energy.hermitian _ (Nat.cast_nonneg n),X.energy.reduce _ (Nat.cast_nonneg n)]
    have he : (⟨S.cut n (p u),X.energy.domain _ (Nat.cast_nonneg n) _⟩ :
        S.resolution.smooth) = p u := Subtype.ext (X.energy.core_fixed (Nat.cast_nonneg n) u)
    rw [he]
    exact h k _ _
  change ⟪u,(w:H) + (X.fields.susy.P 0 w : H)⟫_ℂ =
    ⟪u,S.cut n (B k ((v:H) + (X.fields.susy.P 0 v : H)) + B (k+1) v)⟫_ℂ
  rw [map_add (B k),add_assoc,map_add (S.cut _),inner_add_right,ht,inner_add_right]
  rfl

def energyColumn (X : ContinuumSector S L ι) (B : ℕ → H →L[ℂ] H) :
    ℕ → ℕ → S.resolution.smooth → H
  | 0, k, v => B k v
  | m+1, k, v => energyColumn X B m k (X.fields.susy.shiftEnergy v) +
      energyColumn X B m (k+1) v

include h in
theorem TimeChain.powers (n m k : ℕ) (v : S.resolution.smooth) :
    (X.fields.susy.shiftEnergy ^ m) (X.energy.core (Nat.cast_nonneg n) (B k v)) =
      X.energy.core (Nat.cast_nonneg n) (energyColumn X B m k v) := by
  induction m generalizing k v with
  | zero => rw [pow_zero,Module.End.one_apply,energyColumn]
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply,h.project,energyColumn,map_add,map_add,
      map_add,ih,ih]

include h in
theorem TimeChain.preserves (k : ℕ) (v : S.resolution.smooth) :
    B k v ∈ S.resolution.smooth := by
  have ht : Tendsto (fun n : ℕ => powerColumn X.fields.susy.shiftEnergy
      (X.energy.core (Nat.cast_nonneg n) (B k v))) atTop
      (𝓝 (fun m => energyColumn X B m k v)) := by
    rw [tendsto_pi_nhds]
    intro m
    refine (S.cut_tendsto (energyColumn X B m k v)).congr' (Eventually.of_forall fun n => ?_)
    exact congrArg Subtype.val (h.powers n m k v).symm
  have hh : (fun m => energyColumn X B m k v) ∈ towerSpace X.fields.susy.shiftEnergy :=
    mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨_,rfl⟩)
  exact X.wardCore.domain ⟨_,hh⟩

def TimeChain.act (h : TimeChain X B) (k : ℕ) : Module.End ℂ S.resolution.smooth :=
  ((B k).toLinearMap.domRestrict S.resolution.smooth).codRestrict _ (h.preserves k)

theorem TimeChain.diff (h : TimeChain X B) (k : ℕ) (v : S.resolution.smooth) :
    X.fields.susy.P 0 (h.act k v) = h.act k (X.fields.susy.P 0 v) + h.act (k+1) v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro u
  rw [inner_sub_right,sub_eq_zero]
  change ⟪u,X.fields.susy.P 0 (h.act k v)⟫_ℂ = _
  rw [← X.symmetric 0]
  exact h k u v

def TimeChain.bounded (h : TimeChain X B) : BoundedTime X.fields.susy.shiftEnergy (h.act 0) where
  tower := h.act
  base := rfl
  next k v := by
    simp only [Superalgebra.shiftEnergy, LinearMap.add_apply,Module.End.one_apply,
      map_add, h.diff, add_assoc]
  estimate k := ⟨‖B k‖,norm_nonneg _,fun v => (B k).le_opNorm v⟩

#print axioms XuGap.TimeChain.project
#print axioms XuGap.TimeChain.powers
#print axioms XuGap.TimeChain.preserves
#print axioms XuGap.TimeChain.diff

end XuGap
