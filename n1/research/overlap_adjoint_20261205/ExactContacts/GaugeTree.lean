import ExactContacts.ForestLaw
import HaarVolume

/-!
# A spanning tree with exactly one free edge for each non-root site
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def topCorner (n : ℕ) [NeZero n] : Site n :=
  let k : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
  (k,k,k,k)

def treeVertices (n : ℕ) [NeZero n] := Finset.univ.erase (topCorner n)

def branchAxis (x : Site n) : Fin 4 :=
  if x.1.val+1 < n then 0 else if x.2.1.val+1 < n then 1 else
    if x.2.2.1.val+1 < n then 2 else 3

def levelOf (x : Site n) : ℕ :=
  x.1.val + x.2.1.val + x.2.2.1.val + x.2.2.2.val

theorem tree_count : (treeVertices n).card = n^4-1 := by
  rw [treeVertices,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have e : Fintype.card (Site n) = n^4 := by simp [Site]; ring
  rw [e]

theorem tree_step (x : Site n) (a : x ∈ treeVertices n) :
    levelOf x < levelOf (advance x (branchAxis x)) := by
  have e (i : Fin n) (h : i.val+1 < n) : (i+1).val = i.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt h]
  have t := (Finset.mem_erase.mp a).1
  unfold branchAxis
  split
  next h => simp [levelOf,advance,e _ h]
  split
  next h => simp [levelOf,advance,e _ h,Nat.add_assoc]
  split
  next h => simp [levelOf,advance,e _ h,Nat.add_assoc]
  have h : x.2.2.2.val + 1 < n := by
    by_contra k
    apply t
    simp only [topCorner,Prod.ext_iff,Fin.ext_iff]
    omega
  simp [levelOf,advance,e _ h]

def treePatch (U : Config n) (r : ℝ) :=
  forestSet branchAxis (fun x => linkBall (U (x,branchAxis x)) r) (treeVertices n)

variable (U : Config n) (r : ℝ)

theorem patch_tree : patch U r ⊆ treePatch U r :=
  fun A h x _ => (patch_mem A U r).mp h (x,branchAxis x)

theorem tree_measurable : MeasurableSet (treePatch U r) :=
  forest_measurable _ _ _ (fun _ => (linkBall_open _ _).measurableSet)

theorem tree_integral (f : Config n → ℝ) (a : Integrable f (linkMeasure n))
    (e : ∀ g A, f (gaugeMove g A) = f A) :
    ∫ A in treePatch U r, f A ∂linkMeasure n =
      gaugeHaar.real (linkBall 1 r)^(n^4-1) * ∫ A, f A ∂linkMeasure n := by
  rw [treePatch,invariant_forest _ _ _ _ a e (fun _ => (linkBall_open _ _).measurableSet)
    levelOf tree_step,← tree_count,← Finset.prod_const]
  exact congrArg (· * ∫ A, f A ∂linkMeasure n)
    (Finset.prod_congr rfl fun _ _ => linkBall_equal _ 1 r)

end ExactContacts.Marked
