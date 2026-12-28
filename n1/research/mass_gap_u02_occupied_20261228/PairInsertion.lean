import XuGap.CoordinateLine

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Recovering a fresh raw pair from the centered sum
-/

variable {I : Type} [Fintype I] {k : ℕ}

theorem remove_disjoint (z : Test I) (f : Fin k → Test I)
    (h : ∀ j, z ⬝ᵥ f j = 0) : remove z (blade f) = 0 := by
  induction k with
  | zero => rw [blade_nil,remove_empty]
  | succ k ih =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    have t : z ⬝ᵥ v = 0 := by simpa only [Fin.snoc_last] using h (Fin.last k)
    have u : remove z (blade g) = 0 :=
      ih g fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc
    rw [blade_snoc,← raw_apply,remove_raw,t,zero_smul,u,map_zero,sub_self]

variable {n : ℕ}

theorem fresh_pair (i j : Slot n) (h : unitRow i ᵥ* charge = unitRow j)
    (a : Bra (Slot n)) (hi : remove (unitRow i) a = 0) (hj : remove (unitRow j) a = 0) :
    a + (coordinate i).put a = raw (unitRow j) (raw (unitRow i) a) := by
  have t : unitRow j ᵥ* charge = -unitRow i := by
    rw [← h,Matrix.vecMul_vecMul,charge_square,Matrix.vecMul_neg,Matrix.vecMul_one]
  have u : unitRow i ⬝ᵥ unitRow i = 1 := by
    simp [unitRow,Pi.single_apply]
  rw [coordinate_put,h,centered_apply charge (unitRow i),h,hj,add_zero,
    centered_apply,t,map_neg,LinearMap.neg_apply,remove_raw,hi,map_zero,sub_zero,u,one_smul]
  abel

def fill : List (Line n) → Bra (Slot n)
  | [] => 1
  | x::l => fill l + x.put (fill l)

theorem fill_step (x : Line n) (l : List (Line n)) :
    fill (x::l) = fill l + x.put (fill l) := rfl

#print axioms XuGap.OriginalMeasure.Occupied.remove_disjoint
#print axioms XuGap.OriginalMeasure.Occupied.fresh_pair
#print axioms XuGap.OriginalMeasure.Occupied.fill_step

end XuGap.OriginalMeasure.Occupied
