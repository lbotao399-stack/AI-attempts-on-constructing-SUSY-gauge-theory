import ChargeLimit.ForceTiles

/-! The coarse squares, each with its four fine faces, embed into the
actual active set. Unused positive action may be discarded. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Haar (Square)
variable {s : Square N} {V : GaugeField N} {U : GaugeField (N*2)}

def tile (u : Square N × Corner) : Face N :=
  (foot u.1.1 u.1.2.val.1 u.1.2.val.2 u.2,u.1.2.val)

theorem tile_injective (N : ℕ+) : Function.Injective (tile (N:=N)) := by
  rintro ⟨⟨x,⟨⟨i,j⟩,h⟩⟩,t⟩ ⟨⟨y,⟨⟨k,l⟩,_⟩⟩,u⟩ he
  change (foot x i j t,i,j) = (foot y k l u,k,l) at he
  obtain ⟨hh,z⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  obtain ⟨rfl,rfl⟩ := separate_foot (show i < j from h).ne hh
  rfl

lemma tile_mem (s : Square N) (t : Corner) : tile (s,t) ∈ faces N :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.2.property⟩

lemma energy_nonneg (g : SU2) : 0 ≤ energy g := by nlinarith [energy_eq g,sq_nonneg (chord g)]

def subaction (U : GaugeField (N*2)) (s : Square N) :=
  ∑ t : Corner, energy (loop (tile (s,t)) U)

theorem packing (U : GaugeField (N*2)) (B : Finset (Square N)) :
    ∑ s ∈ B, subaction U s ≤ action U := by
  let T := B ×ˢ (Finset.univ : Finset Corner)
  have sub : T.image tile ⊆ faces N := by
    intro p h
    obtain ⟨⟨s,t⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact tile_mem s t
  have k := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => energy (loop p U))
    sub (fun _ _ _ => energy_nonneg _)
  rw [Finset.sum_image (tile_injective N).injOn,Finset.sum_product] at k
  exact k

end ChargeLimit.Force
