import XuGap.Sprint09Orbit
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Multiset.Sort

/-!
The link law, overlap, spin seams and collar are the pinned U01 definitions.
Read every fourth entry of the *sorted full multiset* of eigenvalues of D†D.
The upstream spectral factorization identifies these as the quartet energies
on the regular support. No Haar statement assumes invariance of the density.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset MeasureTheory ActualFiniteSU2OverlapU01
open scoped ENNReal Classical ComplexOrder Matrix

variable {n : ℕ} [NeZero n]

abbrev Quartet (n : ℕ) := Fin (3*n^4)

def fineList (U : Config n) : List ℝ :=
  Multiset.sort (· ≤ ·) ((univ : Finset (Slot n)).val.map
    (Matrix.posSemidef_conjTranspose_mul_self (overlap U)).1.eigenvalues)

theorem fine_length (U : Config n) : (fineList U).length = 4 * (3*n^4) := by
  simp only [fineList, Multiset.length_sort, Multiset.card_map, card_val, card_univ,
    Slot, Site, Fintype.card_prod, Fintype.card_fin]
  ring

def fineEnergy (U : Config n) (j : Quartet n) : ℝ :=
  (fineList U).get ⟨4*j.val, by
    rw [fine_length]
    exact Nat.mul_lt_mul_of_pos_left j.isLt (by decide)⟩

theorem fine_eigen (U : Config n) (j : Quartet n) :
    ∃ i : Slot n, (Matrix.posSemidef_conjTranspose_mul_self (overlap U)).1.eigenvalues i =
      fineEnergy U j := by
  have hm : fineEnergy U j ∈ fineList U := List.get_mem _ _
  unfold fineList at hm
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hm)
  exact ⟨i, hi⟩

theorem fine_nonneg (U : Config n) (j : Quartet n) : 0 ≤ fineEnergy U j := by
  obtain ⟨i, hi⟩ := fine_eigen U j
  rw [← hi]
  exact (Matrix.posSemidef_conjTranspose_mul_self (overlap U)).eigenvalues_nonneg i

theorem fine_positive (U : Config n) (hu : IsUnit (overlap U)) (j : Quartet n) :
    0 < fineEnergy U j := by
  refine lt_of_le_of_ne (fine_nonneg U j) ?_
  intro h
  obtain ⟨i, hi⟩ := fine_eigen U j
  have hm := (Matrix.posSemidef_conjTranspose_mul_self (overlap U)).1.eigenvalues_mem_spectrum_real i
  rw [hi, ← h] at hm
  exact (spectrum.zero_not_mem ℝ (hu.star.mul hu)) hm

/-- Totalization off the admitted set. The supplied circle law ensures the
minimum is inactive on the original gauge support. -/
def fineSpectrum (U : Config n) : Spectrum (Quartet n) where
  c j := Real.sqrt (min (fineEnergy U j) 1)
  s j := Real.sqrt (1 - min (fineEnergy U j) 1)
  hc _ := Real.sqrt_nonneg _
  hs _ := Real.sqrt_nonneg _
  circle j := by
    rw [Real.sq_sqrt (le_min (fine_nonneg U j) zero_le_one),
      Real.sq_sqrt (sub_nonneg.mpr (min_le_right _ _))]
    ring

theorem fine_height (U : Config n) (j : Quartet n) (h : fineEnergy U j ≤ 1) :
    (fineSpectrum U).c j ^ 2 = fineEnergy U j := by
  change Real.sqrt (min (fineEnergy U j) 1) ^ 2 = _
  rw [min_eq_left h, Real.sq_sqrt (fine_nonneg U j)]

theorem fine_height_positive (U : Config n) (hu : IsUnit (overlap U)) (j : Quartet n) :
    0 < (fineSpectrum U).c j := Real.sqrt_pos.mpr (lt_min (fine_positive U hu j) zero_lt_one)

theorem original_density_nonneg (β : ℝ) (U : Config n) : 0 ≤ gaugeDensity β U := by
  unfold gaugeDensity
  refine prod_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => ?_
  split
  · unfold plaquetteWeight
    apply mul_nonneg (Real.exp_pos _).le
    unfold collar
    apply integral_nonneg
    intro v
    dsimp only [Pi.zero_apply]
    unfold cutoffBump
    split <;> split <;> positivity
  · exact zero_le_one

/-- Regular part only. Singular saturated coefficients remain separate. -/
def rootDensity (β : ℝ) (U : Config n) : ℝ :=
  if IsUnit (overlap U) then Real.sqrt (gaugeDensity β U) else 0

theorem root_nonneg (β : ℝ) (U : Config n) : 0 ≤ rootDensity β U := by
  unfold rootDensity
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem original_mark (β q : ℝ) (U : Config n) (hu : IsUnit (overlap U))
    (h : ∀ j, fineEnergy U j ≤ 1) (j : Quartet n) :
    (q * rootDensity β U * mark (fineSpectrum U) j)^2 =
      q^2 * gaugeDensity β U * ((1 - fineEnergy U j) *
        ∏ i ∈ univ.erase j, fineEnergy U i) := by
  rw [mul_pow, mul_pow, rootDensity, if_pos hu, Real.sq_sqrt (original_density_nonneg β U),
    mass_pair]
  simp_rw [fun k => fine_height U k (h k)]

def originalStrip (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n) : ℝ :=
  selected (boundary (fineSpectrum U) a δ κ G) (q * rootDensity β U) (fineSpectrum U)

def originalVisits (m : ℕ) (p : ℕ → Config n) (a δ κ β q : ℝ) (G : Finset ℝ)
    (U : Config n) : ℝ :=
  orbitBound m (fun k => fineSpectrum (p k * U)) (fun k => q * rootDensity β (p k * U))
    (fun k => boundary (fineSpectrum (p k * U)) a δ κ G)

theorem original_occupancy (m : ℕ) (p : ℕ → Config n) (a δ κ β q : ℝ)
    (G : Finset ℝ) :
    ((m+1 : ℕ) : ℝ≥0∞) *
      (∫⁻ U, ENNReal.ofReal (originalStrip a δ κ β q G U) ∂linkMeasure n) ≤
    ∫⁻ U, ENNReal.ofReal (originalVisits m p a δ κ β q G U) ∂linkMeasure n := by
  unfold linkMeasure
  exact haar_occupancy _ m p fineSpectrum (fun U => q * rootDensity β U) a δ κ G

/-- This hypothesis is the exact conclusion of
XuGap.ActualU2GWAlgebra.actual_overlap_circle on the admitted support. -/
theorem fine_energy_bound (U : Config n)
    (hc : star (overlap U) * overlap U = (1/2:ℂ) • (overlap U + star (overlap U)))
    (j : Quartet n) : fineEnergy U j ≤ 1 := by
  let D := overlap U
  have hs : D + star D = star D * D + star D * D := by
    change star D * D = (1/2:ℂ) • (D + star D) at hc
    rw [hc, ← add_smul]
    norm_num
  have he : star (1-D) * (1-D) = 1 - star D * D := by
    rw [star_sub, star_one, sub_mul, one_mul, mul_sub, mul_one]
    calc
      _ = 1 - (D + star D) + star D * D := by abel
      _ = _ := by rw [hs]; abel
  have hpos : (1 - star D * D).PosSemidef := by
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨i, hi⟩ := fine_eigen U j
  let H := (Matrix.posSemidef_conjTranspose_mul_self D).1
  rw [← hi]
  change H.eigenvalues i ≤ 1
  let V := H.eigenvectorUnitary
  have ht : (star V.val * (1 - star D * D) * V.val).PosSemidef :=
    hpos.conjTranspose_mul_mul_same _
  rw [mul_sub, mul_one, sub_mul, V.property.1, Matrix.star_eq_conjTranspose D,
    H.star_mul_self_mul_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub] at ht
  have hv := (Complex.nonneg_iff.mp (Matrix.posSemidef_diagonal_iff.mp ht i)).1
  change 0 ≤ ((1:ℂ) - (H.eigenvalues i:ℂ)).re at hv
  simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_nonneg] using hv

/-- The original denominator uses the same unreweighted link law and no
pointwise division. This formula is restricted to the regular one-mark read. -/
theorem original_regular_strip (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n)
    (hu : IsUnit (overlap U))
    (hc : star (overlap U) * overlap U = (1/2:ℂ) • (overlap U + star (overlap U))) :
    originalStrip a δ κ β q G U =
      q^2 * gaugeDensity β U *
      ∑ j ∈ boundary (fineSpectrum U) a δ κ G, (1 - fineEnergy U j) *
        ∏ i ∈ univ.erase j, fineEnergy U i := by
  unfold originalStrip selected
  rw [mul_sum]
  exact sum_congr rfl fun j _ => original_mark β q U hu (fine_energy_bound U hc) j

theorem original_singular_strip (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n)
    (hu : ¬IsUnit (overlap U)) :
    originalStrip a δ κ β q G U = 0 := by
  simp [originalStrip, selected, rootDensity, hu]

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.fine_length
#print axioms XuGap.Sprint09.fine_eigen
#print axioms XuGap.Sprint09.fine_nonneg
#print axioms XuGap.Sprint09.fine_positive
#print axioms XuGap.Sprint09.fine_height
#print axioms XuGap.Sprint09.fine_height_positive
#print axioms XuGap.Sprint09.original_density_nonneg
#print axioms XuGap.Sprint09.root_nonneg
#print axioms XuGap.Sprint09.original_mark
#print axioms XuGap.Sprint09.original_occupancy
#print axioms XuGap.Sprint09.fine_energy_bound
#print axioms XuGap.Sprint09.original_regular_strip
#print axioms XuGap.Sprint09.original_singular_strip
