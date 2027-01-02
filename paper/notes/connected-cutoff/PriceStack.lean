import PriceScalar
import YM.CF.Prism.Pecu

/-! # Combining all the entries with one anchor and support -/
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock
open scoped Matrix.Norms.L2Operator Classical
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {a : RG.BudgetPoint} {X : Scree.Hub n} {h : ℝ}

theorem priceStack {ι : Type} (s : Finset ι) (F : ι → InkD n) (v : ι → ℝ)
    (hb : ∀ i ∈ s, PressB a X (F i) h (v i)) :
    PressB a X (∑ i ∈ s, F i) h (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Vale.rinse ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have p := hb i (Finset.mem_insert_self ..)
    have q := ih fun j hj => hb j (Finset.mem_insert_of_mem hj)
    obtain ⟨A,hA,dA,wA⟩ := p.worth
    obtain ⟨B,hB,dB,wB⟩ := q.worth
    refine ⟨fun U V e => congrArg₂ (· + ·) (p.term U V e) (q.term U V e),
      fun U => (p.fitted U).add (q.fitted U), p.measureV.add q.measureV,
      fun U g => (congrArg₂ (· + ·) (p.gaugeV U g) (q.gaugeV U g)).trans (map_add ..).symm,
      fun U => (p.numberV U).add (q.numberV U),A+B,fun j => add_nonneg (hA j) (hB j),
      fun U e j => Prism.tack (dA U e j) (dB U e j),?_⟩
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact add_le_add wA wB

theorem priceBundle {ι : Type} [Fintype ι] (Y : ι → Scree.Hub n)
    (F : ι → InkD n) (v : ι → ℝ) {δ : ℝ}
    (hb : ∀ i, PressB a (Y i) (F i) h (v i))
    (he : ∀ x : Seat n, (∑ i : ι, if x = (Y i).val.1 then a.mass (Y i).val.2 (v i) else 0) ≤ δ) :
    ∃ u : Scree.Hub n → ℝ, (∀ X, PressB a X
      (fun V => ∑ i : ι, if Y i = X then F i V else 0) h (u X)) ∧
      ∀ x : Seat n, (∑ X : Scree.Hub n, if x = X.val.1 then a.mass X.val.2 (u X) else 0) ≤ δ := by
  refine ⟨fun X => ∑ i : ι with Y i = X, v i,fun X => ?_,fun x => ?_⟩
  · have hh := priceStack (a:=a) (X:=X) (h:=h) (Finset.univ.filter fun i => Y i = X)
      F v (fun i hi => (Finset.mem_filter.mp hi).2 ▸ hb i)
    convert hh using 1
    funext V
    rw [Finset.sum_apply,Finset.sum_filter]
  have ht := he x
  rw [← Finset.sum_fiberwise_of_maps_to (g:=Y) (s:=Finset.univ) (t:=Finset.univ)
    (fun i _ => Finset.mem_univ _)] at ht
  refine le_trans (le_of_eq ?_) ht
  refine Finset.sum_congr rfl fun X _ => ?_
  split
  · next hX =>
      rw [RG.BudgetPoint.mass,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2,if_pos hX]
      rfl
  next hX =>
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2,if_neg hX]

end
end Paper.Occupied
