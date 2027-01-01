import OrderedIndex.Rejected
import OrderedIndex.Band

/-! One undivided, signed integrand. Both terms have the same original vacuum. All bounds are pointwise on the original configurations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (w : Word)

def joint : Config (tr.size i N) → ℂ :=
  density (regulator tr i N) (rejected R i N w) +
    exceptional (regulator tr i N) (observed (projectMap R) i N w)

theorem joint_integrable :
    Integrable (joint R i N w) (linkMeasure (tr.size i N)) :=
  (density_integrable _ (rejected_good R i N w)).add
    (observed_integrable (projectMap R) i N w)

theorem combine_terms (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}
    (a : A ∈ Good r.geometry.n) (b : B ∈ Good r.geometry.n) :
    average r A + bad r B =
      (∫ U, density r A U + exceptional r B U ∂linkMeasure r.geometry.n) /
        denominator (n := r.geometry.n) r.beta 0 := by
  rw [integral_add (density_integrable r a) (exceptional_integrable r b),add_div]
  rfl

theorem combine :
    residual R i N w = (∫ U, joint R i N w U ∂linkMeasure (tr.size i N)) /
      denominator (n := tr.size i N) (tr.β i N) 0 :=
  combine_terms (regulator tr i N) (rejected_good R i N w) (observed_good (projectMap R) i N w)

variable (d : Mark → ℕ) (h : ∀ p ∈ w, p.1 ∈ Label.dim (d p))
    (U : Config (tr.size i N))
include h

theorem rejected_cost : rejected R i N w U ∈ room (tr.size i N) (w.map d).sum := by
  have cost (S : Renormalization tr) :
      product (regulator tr i N) (w.map (slot S i N)) U ∈ room (tr.size i N) (w.map d).sum :=
    product_cost (regulator tr i N) (w := w) (d := d) (F := slot S i N) U (fun p hp => smear_cost S i N (h p hp) p.2 U)
  rw [rejected, splice_eq _ (fun p _ => good_smear R i N p.1 p.2)
    (fun p _ => good_smear (projectMap R) i N p.1 p.2), Pi.sub_apply]
  exact Submodule.sub_mem _ (cost R) (cost (projectMap R))

theorem joint_cut :
    joint R i N w U = density (regulator tr i N) (rejected R i N w) U +
      restricted (projectMap R) i N d w U := by
  rw [joint,restriction _ i N d w h]
  rfl

theorem joint_zero (hi : (w.map d).sum < 3 * modeCount (regulator tr i N) U) :
    joint R i N w U = 0 := by
  by_cases ha : gaugeDensity (tr.β i N) U = 0
  · simp [joint, exceptional, density, regulator, ha]
  have a := above_ceiling (regulator tr i N) U ha (rejected_cost R i N w d h U) hi
  have b := above_ceiling (regulator tr i N) U ha (observed_cost (projectMap R) i N d w h U) hi
  simp [joint, exceptional, density, a, b]

end OrderedIndex

#print axioms OrderedIndex.joint_integrable
#print axioms OrderedIndex.combine_terms
#print axioms OrderedIndex.combine
#print axioms OrderedIndex.rejected_cost
#print axioms OrderedIndex.joint_cut
#print axioms OrderedIndex.joint_zero
