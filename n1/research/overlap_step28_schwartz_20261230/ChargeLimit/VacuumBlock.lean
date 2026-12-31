import ChargeLimit.VacuumFrame

/-! The reducing subspaces constructed from the joint eigendirections.
The projections onto them are bounded on the full Hilbert space. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Vacua.Frame
open Physical
variable {T : QuantumTheory} {W : SectorBase T} [FiniteDimensional ℂ (Fixed W)]
  (F : Frame W) {A : Op T}

def generators (i : Size W) : Set T.H := {x | ∃ A, LocalPoly A ∧ x = action W A (F.e i)}

def block (i : Size W) : Submodule ℂ T.H := (Submodule.span ℂ (F.generators i)).topologicalClosure

instance blockComplete (i : Size W) : CompleteSpace (F.block i) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def Q (i : Size W) : T.H →L[ℂ] T.H := (F.block i).starProjection

theorem self (i : Size W) (x y : T.H) :
    ⟪F.Q i x,y⟫_ℂ = ⟪x,F.Q i y⟫_ℂ :=
  (F.block i).inner_starProjection_left_eq_right x y

theorem idempotent (i : Size W) (x : T.H) : F.Q i (F.Q i x) = F.Q i x :=
  Submodule.starProjection_eq_self_iff.mpr ((F.block i).starProjection_apply_mem _)

lemma projection (i : Size W) (ha : LocalPoly A) :
    F.Q i (action W A (F.e i)) = action W A (F.e i) :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨A,ha,rfl⟩))

lemma annihilate {i j : Size W} (h : i ≠ j) (ha : LocalPoly A) :
    F.Q i (action W A (F.e j)) = 0 := by
  apply ((F.block i).starProjection_apply_eq_zero_iff).mpr
  rw [Submodule.mem_orthogonal]
  intro x hx
  refine closure_minimal (s:=(Submodule.span ℂ (F.generators i) : Set T.H)) ?_
    (isClosed_eq (continuous_id.inner (𝕜:=ℂ) (continuous_const (y:=action W A (F.e j))))
      (continuous_const (y:=0))) hx
  intro y hy
  change ⟪y,action W A (F.e j)⟫_ℂ = 0
  induction hy using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨B,hb,rfl⟩ := hu
    exact F.orthogonal h hb ha
  | zero => exact inner_zero_left _
  | add _ _ _ _ ih ik => rw [inner_add_left,ih,ik,add_zero]
  | smul z _ _ ih => rw [inner_smul_left,ih,mul_zero]

lemma apply_vacuum (i : Size W) (ha : LocalPoly A) :
    F.Q i (A (vacuum (kinBase W))) = F.c i • action W A (F.e i) := by
  rw [← action_omega W ha,← F.expand,map_sum,map_sum,Finset.sum_eq_single i,map_smul,
    map_smul,F.projection _ ha]
  · intro j _ h
    rw [map_smul,map_smul,F.annihilate h.symm ha,smul_zero]
  simp

lemma action_one (x : Fixed W) : action W (1 : Op T) x = (x:T.H) :=
  (image W ⟨false,0,.one⟩ (Adj.one _) _).unique W (fun _ => rfl)

lemma vacuum (i : Size W) : F.Q i T.vacuum = F.c i • (F.e i:T.H) := by
  simpa only [Module.End.one_apply,Physical.vacuum,action_one] using
    F.apply_vacuum i (A:=1) ⟨false,0,.one⟩

lemma on_fixed (i : Size W) (x : Fixed W) : F.Q i x = ⟪F.e i,x⟫_ℂ • (F.e i:T.H) := by
  have hi (j : Size W) : F.Q i (F.e j) = if i = j then (F.e i:T.H) else 0 := by
    split
    · subst j
      simpa only [action_one] using F.projection i (A:=1) ⟨false,0,.one⟩
    next h => simpa only [action_one] using F.annihilate h (A:=1) ⟨false,0,.one⟩
  conv_lhs => rw [← F.e.sum_repr x]
  simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,hi,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,OrthonormalBasis.repr_apply_apply]

end ChargeLimit.Vacua.Frame
