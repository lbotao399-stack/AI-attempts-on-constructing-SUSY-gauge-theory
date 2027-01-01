import SectorGap.ZeroLattice

/-!
# Family costs in terms of the count and relative magnetic readings

Both comparisons are equivalent to the original disk hypotheses for
the constructed scalar. The count charge is proportional to physical
volume, even as the cutoff changes at fixed period.
-/

noncomputable section
open Metric LatticeGap LatticeDag.Energy
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid.Listing
open FromMoments
variable {fam : CouplingFamily} {d : Drive fam} (L : Listing d)

def product (i N : ℕ) (z : ℂ) := value (L.a i N) (coord d.R z)

def Count : Prop :=
  ∃ K : ℝ, ∀ i N, (L.n i N:ℝ) ≤ K * vol fam i

def Relative : Prop :=
  ∃ M : ℝ, ∀ i N, ∀ z ∈ ball (0:ℂ) d.R,
    ‖L.product i N z‖ * ‖L.product i N (conj z)‖ * ‖d.P i N z‖^2 ≤
      ‖d.A i N z‖^2 * Real.exp (M * vol fam i)^2

theorem count_iff : L.Count ↔ OnePoint L.scalar.disk := by
  constructor
  · rintro ⟨K,c⟩
    exact ⟨loss * K,fun i N =>
      (L.assemble i N).of_count d.pos (K := K) (V := vol fam i) (c i N)⟩
  · rintro ⟨D,w⟩
    exact ⟨D/gain,fun i N =>
      (L.assemble i N).count d.pos (K := D) (V := vol fam i) (w i N)⟩

theorem per_box (i N : ℕ) (M : ℝ) :
    (∀ z ∈ ball (0:ℂ) d.R, ‖L.product i N z‖ * ‖L.product i N (conj z)‖ * ‖d.P i N z‖^2 ≤
      ‖d.A i N z‖^2 * Real.exp (M * vol fam i)^2) ↔
    ∀ z ∈ ball (0:ℂ) d.R, ‖L.scalar.disk.FP i N z‖ ≤ Real.exp (M * vol fam i) :=
  (L.assemble i N).relative_iff d.pos ((d.ordinary i N).mono d.sub) (d.center i N)
    (d.reflect i N) ((d.magnetic i N).mono d.sub).continuousOn (Real.exp_pos _).le

theorem relative_iff : L.Relative ↔ PartitionBound L.scalar.disk := by
  constructor
  · rintro ⟨M,b⟩
    refine ⟨max M 0,fun i N z hz => ⟨?_,?_⟩⟩
    · exact (L.ordinary_bound i N z hz).trans (Real.one_le_exp
        (mul_nonneg (le_max_right _ _) (vol_pos fam i).le))
    · exact ((L.per_box i N M).mp (b i N) z hz).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (vol_pos fam i).le))
  · rintro ⟨M,b⟩
    exact ⟨M,fun i N => (L.per_box i N M).mpr fun z hz => (b i N z hz).2⟩

end SectorGap.ZeroGrid.Listing

#print axioms SectorGap.ZeroGrid.Listing.count_iff
#print axioms SectorGap.ZeroGrid.Listing.per_box
#print axioms SectorGap.ZeroGrid.Listing.relative_iff
