import TargetForceContacts.Skew

/-! Two signed cross contractions give the full derivative row, without a factor of two. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
local notation "C₀" => onSpin (N := N) chargeConj
variable (L : FieldOp N)

def foldPair (Y : Component N → Component N → Grassmann N) : Grassmann N :=
  (1/2 : ℂ) • ∑ j, ∑ k, (C₀ * L) j k • Y j k

theorem fold_add (X Y : Component N → Component N → Grassmann N) :
    foldPair L (fun j k => X j k + Y j k) = foldPair L X + foldPair L Y := by
  simp only [foldPair, smul_add, Finset.sum_add_distrib]

theorem fold_sub (X Y : Component N → Component N → Grassmann N) :
    foldPair L (fun j k => X j k - Y j k) = foldPair L X - foldPair L Y := by
  simp only [foldPair, smul_sub, Finset.sum_sub_distrib]

theorem fold_mul (X : Component N → Component N → Grassmann N) (b : Grassmann N) :
    foldPair L (fun j k => X j k * b) = foldPair L X * b := by
  simp only [foldPair, smul_mul_assoc, Finset.sum_mul]

def cross (i : Component N) (Y : Component N → Grassmann N) (j k : Component N) :
    Grassmann N := C₀ i k • Y j - C₀ i j • Y k

theorem fold_cross (h : (L * C₀)ᵀ = -(L * C₀)) (i : Component N)
    (Y : Component N → Grassmann N) :
    foldPair L (cross i Y) = ∑ k, L i k • Y k := by
  have p : (∑ j, ∑ k, (C₀ * L) j k • C₀ i j • Y k) = -(∑ k, L i k • Y k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have a : (∑ j, C₀ i j * (C₀ * L) j k) = -L i k :=
      congrFun (congrFun (left_cancel L) i) k
    rw [← neg_smul, ← a, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, smul_smul]
  have q : (∑ j, ∑ k, (C₀ * L) j k • C₀ i k • Y j) =
      - (∑ j, ∑ k, (C₀ * L) j k • C₀ i j • Y k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have a : (C₀ * L) k j = -(C₀ * L) j k := congrFun (congrFun (left_skew L h) j) k
    rw [a,neg_smul]
  simp only [foldPair, cross, smul_sub, Finset.sum_sub_distrib, q, p, neg_neg, sub_neg_eq_add]
  module

end
end TargetForceContacts

#print axioms TargetForceContacts.foldPair
#print axioms TargetForceContacts.fold_add
#print axioms TargetForceContacts.fold_sub
#print axioms TargetForceContacts.fold_mul
#print axioms TargetForceContacts.cross
#print axioms TargetForceContacts.fold_cross
