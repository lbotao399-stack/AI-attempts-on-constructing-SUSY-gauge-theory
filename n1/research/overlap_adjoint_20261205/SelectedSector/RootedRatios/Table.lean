import RootedRatios.Split

/-! The array vanishes off the image of the canonical decomposition. Every restriction uses the original complete supports. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open RatioGas (attached)
open IndependentRatios (Separated)
open scoped Classical
variable {I X : Type} [DecidableEq X] (A : I → Finset X) (S : Finset X)
    {u v : Finset I} {i j : I}

variable (D : Finset X) (f b : Finset I → ℂ)

def free (v : Finset I) := if Disjoint D (v.biUnion A) then f v else 0

def total := ∑' v, free A D f v

def array (x : Finset I × Finset I) :=
  if attached A S x.1 ∧ Disjoint D (x.1.biUnion A) then
    f x.1 * free A (D ∪ (x.1.biUnion A ∪ S)) b x.2 else 0

theorem reconstruct (read : ∀ i, (A i).Nonempty) (a : attached A S u)
    (d : Disjoint (u.biUnion A ∪ S) (v.biUnion A)) :
    split A S (u ∪ v) = (u,v) := by
  have e : Disjoint u v := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x,hx⟩ := read i
    exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mp d).1
      (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩) (Finset.mem_biUnion.mpr ⟨i,hj,hx⟩)
  rw [split,first A S a d]
  congr 1
  ext i
  rw [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,fun p => Finset.disjoint_left.mp e p h⟩⟩

theorem outside (read : ∀ i, (A i).Nonempty) (x : Finset I × Finset I)
    (h : x ∉ Set.range (split A S)) : array A S D f b x = 0 := by
  rcases x with ⟨u,v⟩
  unfold array
  split
  next a =>
    rw [free,if_neg, mul_zero]
    intro p
    exact h ⟨_,reconstruct A S read a.1 (Finset.disjoint_union_left.mp p).2⟩
  exact rfl

theorem on_image (e : Separated A S f b) :
    (array A S D f b) ∘ split A S = free A D f := by
  funext v
  let u := part A S v
  let t := v \ u
  have a : u ∪ t = v := join A S v
  have d : Disjoint (u.biUnion A ∪ S) (t.biUnion A) := separated A S v
  have eq : f v = f u * b t := a ▸ e u t Finset.disjoint_sdiff d
  have j : v.biUnion A = u.biUnion A ∪ t.biUnion A :=
    (congrArg (fun z => Finset.biUnion z A) a.symm).trans Finset.union_biUnion
  change (if attached A S u ∧ Disjoint D (u.biUnion A) then
    f u * free A (D ∪ (u.biUnion A ∪ S)) b t else 0) = _
  simp only [show attached A S u from anchored A S v,true_and,free,j,eq,
    Finset.disjoint_union_left,Finset.disjoint_union_right,d,and_true]
  split_ifs <;> simp_all

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.free
#print axioms XuGap.RootedRatios.total
#print axioms XuGap.RootedRatios.array
#print axioms XuGap.RootedRatios.reconstruct
#print axioms XuGap.RootedRatios.outside
#print axioms XuGap.RootedRatios.on_image
