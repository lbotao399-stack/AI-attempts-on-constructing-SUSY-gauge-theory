import OrderedIndex.Array
import PairedWords.Unordered
import PairedWords.Separate
import LatticeDag.Split.Fields.Translate
import LatticeDag.Ordered.Large

/-! Use the true mean with the unshifted zero-mass fields. Ordering leaves a scalar subtraction unchanged. -/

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

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

/-- The centered input on the original stencil, at zero mass. -/
def source (p : Mark) : Insertion (tr.size i N) :=
  center (regulator tr i N) (R.smear i N p.1 p.2)

theorem source_apply (p : Mark) (U : Config (tr.size i N)) :
    source R i N p U = R.smear i N p.1 p.2 U -
      algebraMap ℂ _ (meanO (atZero R) i N p.1 p.2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

theorem order_source (p : Mark) (U : Config (tr.size i N)) :
    order (source R i N p U) = fieldAO (atZero R) i N p.1 p.2 U := by
  rw [source_apply, map_sub, order_constant]
  rfl

theorem source_local {d : ℕ} {p : Mark} (hp : p.1 ∈ Label.dim d) (U : Config (tr.size i N)) :
    source R i N p U ∈ localized (stencil tr i N p.2 d) := by
  rw [source_apply]
  exact Submodule.sub_mem _ (smeared_slots R i N hp p.2 U) (local_scalar _ _)

theorem eval_product (w : Word) (U : Config (tr.size i N)) :
    product (regulator tr i N) (smearList R i N w) U =
      (w.map fun p => source R i N p U).prod := by
  let ev := Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U
  rw [product, smearList, List.map_map]
  change ev ((w.map (source R i N)).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

end OrderedIndex

#print axioms OrderedIndex.source_apply
#print axioms OrderedIndex.order_source
#print axioms OrderedIndex.source_local
#print axioms OrderedIndex.eval_product
