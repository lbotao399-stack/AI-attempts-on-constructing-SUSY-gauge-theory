import VfsLoss

/-!
# The finite basis form is precisely the sum of smooth Schwinger diagonals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open SectorMoments (labels form Counts Width)
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

open Recon PointProfiles

theorem form_eq (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (P : Fin m → Probe w) (X Y : Label.dim n) :
    SectorMoments.form (SectorMoments.labels n) (referenceForm R J P) X Y =
      twoTest R.S R.o P 1 (J X) (J Y) := by
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors R.M.T
    (PointProfiles.core R.built.fields R.built.relativity.spectrum) κ hk.1
  choose g h using fun i => lifts hk (P i)
  let L := R.M.read.comp J
  let e := SectorMoments.labels n
  let D := whole R.M.T
  let f := lifted g 1
  have q (U V) : twoTest R.S R.o P 1 (J U) (J V) = SectorMoments.gram D f (L U) (L V) :=
    (two_reading R.points zero_lt_one P _ _).trans
      (gram_exact R.built hk.1 a h zero_lt_one _ _).symm
  rw [q,SectorMoments.left_sum D f L e X Y]
  unfold SectorMoments.form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SectorMoments.right_sum D f L e (e i) Y,Finset.mul_sum]
  simp only [referenceForm,q,e]

theorem zeros_of_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin m → H) (z : ∑ j, ⟪u j,u j⟫_ℂ = 0) (i : Fin m) : ⟪u i,u i⟫_ℂ = 0 := by
  have b := congrArg Complex.re z
  simp only [Complex.re_sum,inner_self_eq_norm_sq_to_K,Complex.coe_algebraMap,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.zero_re] at b
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (j : Fin m) _ => sq_nonneg ‖u j‖)).mp b i (Finset.mem_univ _)
  simp only [inner_self_eq_norm_sq_to_K,Complex.coe_algebraMap,← Complex.ofReal_pow,e,Complex.ofReal_zero]

theorem all_zero (R : Reference) (P : Fin m → Probe w) (V : Label)
    (z : twoTest R.S R.o P 1 V V = 0) (i : Fin m) :
    R.S 2 (pairLabels R.o V V) (twice 1 (P i)) = 0 := by
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors R.M.T
    (PointProfiles.core R.built.fields R.built.relativity.spectrum) κ hk.1
  choose g h using fun j => lifts hk (P j)
  let u := fun j => (R.M.T.field (R.M.read V) (PointProfiles.dilate 1 (g j)) R.M.T.Ω : R.M.T.H)
  rw [diagonal R.points R.built hk.1 a (h i)]
  refine zeros_of_sum u ?_ i
  exact (Finset.sum_congr rfl (fun j _ =>
    (diagonal R.points R.built hk.1 a (h j) V V).symm)).trans z

#print axioms VacuumTestsFree.form_eq
#print axioms VacuumTestsFree.zeros_of_sum
#print axioms VacuumTestsFree.all_zero
end VacuumTestsFree
