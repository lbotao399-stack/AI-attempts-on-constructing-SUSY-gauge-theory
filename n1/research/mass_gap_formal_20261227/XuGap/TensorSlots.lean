import XuGap.WilsonTable

/-!
# A bilinear coefficient table is determined on a finite list of input pairs
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}

abbrev SlotSpace (m : ℕ) := Fin m → ℂ

def slotUnit (i : Fin m) : SlotSpace m := Pi.single i 1

theorem slotSum (x : SlotSpace m) : (∑ i, x i • slotUnit i) = x := by
  ext j
  simp [slotUnit,Pi.single_apply,Finset.sum_apply]

def slotPairs (x y : SlotSpace m) (f : Fin m → Fin m → V) :=
  ∑ i, ∑ j, x i • y j • f i j

theorem slotPairs_map (A : Module.End ℂ V) (x y : SlotSpace m) (f : Fin m → Fin m → V) :
    A (slotPairs x y f) = slotPairs x y (fun i j => A (f i j)) := by
  simp only [slotPairs,map_sum,map_smul]

theorem slotPairs_add (x y : SlotSpace m) (f g : Fin m → Fin m → V) :
    slotPairs x y (fun i j => f i j + g i j) = slotPairs x y f + slotPairs x y g := by
  simp only [slotPairs,smul_add,Finset.sum_add_distrib]

abbrev SlotPairing (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  SlotSpace m →ₗ[ℂ] SlotSpace m →ₗ[ℂ] V

theorem slotPairs_read (O : SlotPairing m V) (a b : Module.End ℂ (SlotSpace m))
    (x y : SlotSpace m) :
    O (a x) (b y) = slotPairs x y (fun i j => O (a (slotUnit i)) (b (slotUnit j))) := by
  conv_lhs =>
    rw [← slotSum x,← slotSum y]
  simp only [slotPairs,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [smul_comm (y _) (x _)]

theorem slotPairs_self (O : SlotPairing m V) (x y : SlotSpace m) :
    O x y = slotPairs x y (fun i j => O (slotUnit i) (slotUnit j)) :=
  slotPairs_read O 1 1 x y

#print axioms XuGap.slotSum
#print axioms XuGap.slotPairs_map
#print axioms XuGap.slotPairs_add
#print axioms XuGap.slotPairs_read
#print axioms XuGap.slotPairs_self

end XuGap
