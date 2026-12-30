import MassLift.Front
import LatticeDag.PeriodicAlgebra

/-! The same polynomial represents the magnetic insertion with the mean from A. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {P : Programme} {X : Auxiliary P}

theorem replace_cover {n : ℕ} [NeZero n] (a : ℝ) (U : Config n) (y : Site (2 * n))
    {p q : Raw} (hp : p ∈ polyDim 6) (hq : q ∈ polyDim 6)
    (e : frozen.value p = frozen.value q) :
    Magnetic.polyAt a U y p - Magnetic.polyAt a U y q ∈ Exchange.null n :=
  replace_at (Magnetic.polyAt a U y)
    (fun α b => Periodic.polyAt_par (odd_letter α b) a U y) hp hq e

def covered (X : Auxiliary P) (N : ℕ) (Q : Raw) (f : Test) (U : Config (X.size N)) :
    Obs (X.size N) :=
  ∑ y, (P.tr.a N ^ 4 : ℂ) • f (X.pos N y) • Magnetic.polyAt (P.tr.a N) U y Q

theorem cover_target (X : Auxiliary P) (i N : ℕ) (f : Test) (U : Config (X.size N)) :
    X.plus i N f U = covered X N (targetRaw X i N) f U -
      algebraMap ℂ _ (expect (P.tr.β i N) 0 (plusSmear X i N f)) := by
  simp only [Auxiliary.plus, covered, targetRaw, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_smul, smul_comm (X.Z i N : ℂ), smul_comm (X.Z i N : ℂ)]

theorem cover_field (X : Auxiliary P) (i N : ℕ) (V : Third) (f : Test)
    (U : Config (X.size N)) :
    X.field i N V.val f U = covered X N (X.R0.ren i N V.val []) f U -
      algebraMap ℂ _ (expect (P.tr.β i N) 0 (X.R0.smear i N V.val f)) := by
  unfold Auxiliary.field covered
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_lhs => rw [one_term X.R0 V.property]
  rw [Finsupp.sum_single_index (by simp)]
  rfl

theorem smear_null (X : Auxiliary P) (i N : ℕ) (V : Third)
    (hv : leading (atZero X) i N V = goal X i N) (f : Test)
    (U : Config (P.tr.size i N)) :
    X.R0.smear i N V.val f U - plusSmear X i N f U ∈ Exchange.null _ := by
  rw [smear_single, ← smear_target]
  unfold smearAt
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro y _
  rw [← smul_sub, ← smul_sub]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (replacement _ U y (weight X.R0 i N V) (target_mem X i N)
      ((label_eq (weight X.R0 i N V) (target_mem X i N)).1 hv)))

/-- Matching on A before centering is important. The expectation of
the constant in P plays no role. -/
theorem cover_null (X : Auxiliary P) (i N : ℕ) (V : Third)
    (hv : leading (atZero X) i N V = goal X i N) (f : Test) (U : Config (X.size N)) :
    X.field i N V.val f U - X.plus i N f U ∈ Exchange.null _ := by
  have ee := expect_eq (β := P.tr.β i N) (m := 0) (smear_null X i N V hv f)
  rw [cover_field, cover_target, ee, sub_sub_sub_cancel_right]
  unfold covered
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro y _
  rw [← smul_sub, ← smul_sub]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (replace_cover _ U y (weight X.R0 i N V) (target_mem X i N)
      ((label_eq (weight X.R0 i N V) (target_mem X i N)).1 hv)))

theorem cover_pair (X : Auxiliary P) (i N : ℕ) (V : Third)
    (hv : leading (atZero X) i N V = goal X i N) (f g : Test) :
    X.corr i N [(V.val, f), (V.val, g)] = X.pair i N f g := by
  have he : X.corr i N [(V.val, f), (V.val, g)] = (1 : ℂ) * X.pair i N f g := by
    refine Periodic.expect_of_null (n := X.size N) (β := P.tr.β i N) (m := 0)
      (s := 1) (A := fun U => (List.map (fun p : Mark => X.field i N p.1 p.2 U)
        [(V.val, f), (V.val, g)]).prod)
      (B := fun U => X.plus i N f U * X.plus i N g U) ?_
    intro U
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul]
    have h := add_mem
      (Exchange.null_mul_right (cover_null X i N V hv f U) (X.field i N V.val g U))
      (Exchange.null_mul_left (cover_null X i N V hv g U) (X.plus i N f U))
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h
  rw [one_mul] at he
  exact he

#print axioms MassLift.replace_cover
#print axioms MassLift.covered
#print axioms MassLift.cover_target
#print axioms MassLift.cover_field
#print axioms MassLift.smear_null
#print axioms MassLift.cover_null
#print axioms MassLift.cover_pair

end MassLift
end
