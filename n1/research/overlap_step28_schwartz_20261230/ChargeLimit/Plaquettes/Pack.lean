import ChargeLimit.Plaquettes.Orbit

/-! Fine and doubled squares. One parity class of fine base points suffices, and the doubled squares use their original four plaquettes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}

def small (y : Paper.Lattice (N*2)) (i j : Fin 4) (U : GaugeField (N*2)) :=
  chord (plaquette U y i j) ^ 2

def large (x : Paper.Lattice N) (i j : Fin 4) (U : GaugeField (N*2)) :=
  chord (plaquette (fermionLinks U) x i j) ^ 2

lemma pack_small (h : i < j) (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    ∑ x, small y i j (move x U) ≤ 2 * action U := by
  let e : Paper.Lattice N → Force.Face N := fun x => (y + fineDisplacement x,i,j)
  have hi : Function.Injective e :=
    fun _ _ hh => inj N (add_left_cancel (Prod.mk.inj hh).1)
  have hs : Finset.univ.image e ⊆ faces N := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => energy (loop p U)) hs
    (fun _ _ _ => Force.energy_nonneg _)
  rw [Finset.sum_image hi.injOn] at ht
  simp only [small,move,plaquette_translate,← Force.energy_eq,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

lemma pack_large (h : i < j) (x : Paper.Lattice N) (U : GaugeField (N*2)) :
    ∑ z, large x i j (move z U) ≤ 8 * action U := by
  let e : Paper.Lattice N → Haar.Square N := fun z => (x+z,⟨(i,j),h⟩)
  have hi : Function.Injective e :=
    fun _ _ hh => add_left_cancel (Prod.mk.inj hh).1
  have he := Force.action_lower U (Finset.univ.image e)
  rw [Finset.sum_image hi.injOn] at he
  simp only [large,move,fermionLinks_translate,plaquette_translate]
  exact he

end ChargeLimit.Plaquettes
