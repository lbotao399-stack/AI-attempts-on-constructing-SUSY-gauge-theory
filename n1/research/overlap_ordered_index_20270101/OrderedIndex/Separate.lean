import OrderedIndex.Before

/-! A single positive separation suffices. No limiting marker, gauge field or mass is changed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open PairedWords
open LatticeDag.Split
namespace OrderedIndex

variable {tr : Trajectory} (R : Renormalization tr) {i N d : ℕ} {δ : ℝ} {w : Word}

theorem separated (hd : 0 < δ) (hw : Inside tr i δ w) (hp : w.Pairwise (Sep δ))
    (hs : Small tr N d δ) :
    w.Pairwise (fun p q => Disjoint (stencil tr i N p.2 d) (stencil tr i N q.2 d)) := by
  refine hp.imp_of_mem fun {p q} a b e => ?_
  have h := stencil_disjoint hd hw a b e hs (v := 0) (by rw [norm_zero]; positivity)
  rwa [shiftT_zero, shiftT_zero] at h

theorem order_product_eq (hd : 0 < δ) (hw : Inside tr i δ w) (hp : w.Pairwise (Sep δ))
    (hs : Small tr N d δ) (hc : ∀ p ∈ w, p.1 ∈ Label.dim d)
    (U : Config (tr.size i N)) :
    order (product (regulator tr i N) (smearList R i N w) U) =
      (w.map fun p => fieldAO (atZero R) i N p.1 p.2 U).prod := by
  rw [eval_product]
  refine (split_order (fun j hj => source_local R i N (hc j hj) U)
    (separated hd hw hp hs)).trans ?_
  simp only [order_source]

theorem original_means (hd : 0 < δ) (hw : Inside tr i δ w) (hp : w.Pairwise (Sep δ))
    (hs : Small tr N d δ) (hc : ∀ p ∈ w, p.1 ∈ Label.dim d) :
    corrAO (atZero R) i N w =
      average (regulator tr i N) (product (regulator tr i N) (smearList R i N w)) := by
  unfold average
  simp only [order_product_eq R hd hw hp hs hc]
  rfl

end OrderedIndex

#print axioms OrderedIndex.separated
#print axioms OrderedIndex.order_product_eq
#print axioms OrderedIndex.original_means
