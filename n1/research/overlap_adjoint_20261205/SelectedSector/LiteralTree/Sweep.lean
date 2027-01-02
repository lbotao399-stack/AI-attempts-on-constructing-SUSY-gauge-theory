import RegionalLaw.Joint

/-! For a fixed order the four charged lines have distinct directions. Each positive lifted key occurs at most once. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualNativeLocalGapRow851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute)
open AxialSupply (Box room up site lift)
open AxialCopies (distance relative left_iso right_iso)
open PatchPaths (edge links edge_nonneg)
open scoped Classical
variable {p : ℕ} {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
    (g : Box p → SU2) (σ : FrameOrder)

theorem single (x : Box p) (i : Fin 4) :
    edge R b U g x i ≤ links R b U g :=
  le_trans (Finset.single_le_sum (f:=edge R b U g x)
    (fun j _ => edge_nonneg R b U g x j) (Finset.mem_univ i))
    (Finset.single_le_sum (f:=fun y => ∑ j, edge R b U g y j)
      (fun y _ => Finset.sum_nonneg fun j _ => edge_nonneg R b U g y j)
      (Finset.mem_univ x))

theorem sweep (a x : Box p) :
    PatchPaths.excess R b U g σ a x ≤ links R b U g := by
  refine (PatchPaths.sweep R b U g σ a x).trans ?_
  rw [links,Finset.sum_comm (f:=fun y i => edge R b U g y i),
    ← Equiv.sum_comp σ (fun i => ∑ y, edge R b U g y i)]
  refine Finset.sum_le_sum fun j _ => JointBox.inject
    (Function.update (PatchPaths.mixed σ j.val a x) (σ j)) ?_
    (fun y => edge R b U g y (σ j)) (fun y => edge_nonneg _ _ _ _ _ _)
  intro r s h
  simpa using congrFun h (σ j)

theorem transport (x : Site n) (w : List Step) :
    signedTransport U x w = TreeSlice.travel U x w := by
  induction w generalizing x with
  | nil => exact (TreeSlice.empty U x).symm
  | cons i w ih =>
    rw [TreeSlice.cons,signedTransport,ih]
    cases i <;> rfl

theorem order (v : ActualNativeFaceSelectorBall851.Index) :
    actualOrderedLiftRoute σ v = TreePaths.traverse (List.ofFn σ) v := by
  simp [actualOrderedLiftRoute,TreePaths.traverse,List.ofFn_succ,List.append_assoc]

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.single
#print axioms XuGap.LiteralTree.sweep
#print axioms XuGap.LiteralTree.transport
#print axioms XuGap.LiteralTree.order
