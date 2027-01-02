import ExactContacts.StripCount

/-!
# Separating the retained plaquettes from the common exponential
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}

open LinkVolume (faces)

def keep (A : Config n) (R : ℝ) (x : Site n) (i j : Fin 4) :=
  if i = 0 ∧ x.1.val+1 < n then gaussian R (plaq A x 0 j) else 1

omit [NeZero n] in
theorem faces_mul (f g : Site n → Fin 4 → Fin 4 → ℝ) :
    faces (fun x i j => f x i j * g x i j) = faces f * faces g := by
  have h (i j : Fin 4) (a b : ℝ) :
      (if i < j then a*b else 1) =
        (if i < j then a else 1)*(if i < j then b else 1) := by
    split <;> simp
  simp only [faces,h,Finset.prod_mul_distrib]

theorem kept_faces (A : Config n) (R : ℝ) :
    faces (keep A R) = timeProduct (strips n) R A := by
  rw [strip_split]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_eq_single 0 _ (by simp)]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases a : 0 < j <;> simp [keep,a]
  intro i _ e
  simp [keep,e]

theorem strip_majorant (A : Config n) (R : ℝ) (w : Site n → Fin 4 → Fin 4 → ℝ)
    (a : ∀ x i j, 0 ≤ w x i j) (b : ∀ x i j, w x i j ≤ Real.exp β * Real.exp 2)
    (y : ∀ x : Site n, x.1.val+1 < n → ∀ j,
      w x 0 j ≤ Real.exp β * Real.exp 2 * gaussian R (plaq A x 0 j)) :
    faces w ≤ (Real.exp β * Real.exp 2)^(6*n^4) * timeProduct (strips n) R A := by
  rw [←kept_faces,←LinkVolume.faces_const,←faces_mul]
  apply LinkVolume.faces_mono a
  intro x i j
  unfold keep
  split
  · rename_i r
    rw [r.1]
    exact y x r.2 j
  rw [mul_one]
  exact b x i j

theorem ap_majorant (d : 0 ≤ β) (e : R^2 = β+1) (A : Config n) :
    gaugeDensity β A ≤
      (Real.exp β * Real.exp 2)^(6*n^4) * timeProduct (strips n) R A := by
  apply strip_majorant A R (fun x i j => plaquetteWeight β (plaquette A x i j))
  · exact fun _ _ _ => mul_nonneg (Real.exp_pos _).le (collar_nonnegative _)
  · intro x i j
    rw [LatticeMove.plaquette_eq]
    exact face_plain d _
  intro x _ j
  rw [LatticeMove.plaquette_eq]
  exact face_envelope e _

end ExactContacts.Radial
