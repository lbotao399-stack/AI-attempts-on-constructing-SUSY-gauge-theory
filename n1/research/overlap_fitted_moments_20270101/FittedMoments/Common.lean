import FittedMoments.Ceiling
import FittedMoments.Finite

/-! One polynomial exponent works for all periods. Each period can have its own starting cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {tr : Trajectory} {f g : ℕ → ℕ → ℝ} {d : ℕ}

def Common (tr : Trajectory) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ b : ℕ, ∀ i, ∀ᶠ N in atTop, |f i N| ≤ scale tr N ^ b

theorem common_const (tr : Trajectory) (c : ℕ → ℝ) : Common tr (fun i _ => c i) :=
  ⟨1,fun i => by simpa only [pow_one] using scale_ge tr |c i|⟩

theorem Common.mul (p : Common tr f) (q : Common tr g) :
    Common tr (fun i N => f i N * g i N) := by
  obtain ⟨b,h⟩ := p
  obtain ⟨c,a⟩ := q
  refine ⟨b+c, fun i => ?_⟩
  filter_upwards [h i,a i] with N u v
  rw [abs_mul,pow_add]
  exact mul_le_mul u v (abs_nonneg _) (pow_nonneg (scale_pos _ _).le _)

theorem common_field (R : Renormalization tr) (x : Mark) (e : x.1 ∈ Label.dim d) :
    Common tr (fun i N => fieldCap R i x.1 d (fun _ => 1) N) := by
  obtain ⟨g,⟨b,t⟩,q⟩ := field_ceiling R e
  refine ⟨b,fun i => ?_⟩
  filter_upwards [t] with N a
  rw [abs_of_nonneg (fieldCap_pos _ _ _ _ _ _)]
  exact ((q i N).trans (le_abs_self _)).trans a

theorem common_list (R : Renormalization tr) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim d) :
    Common tr (fun i N => (w.map (amount R i N d)).prod) := by
  induction w with
  | nil => exact common_const tr (fun _ => 1)
  | cons x w ih =>
    rw [List.forall_mem_cons] at h
    have a := (common_const tr (fun i => tr.side i ^ 4)).mul
      ((common_const tr (fun _ => height d x.2)).mul (common_field R x h.1))
    exact a.mul (ih h.2)

theorem common_bill (R : Renormalization tr) (j : ℕ) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim d) :
    Common tr (fun i => bill R i d w j) :=
  (common_const tr (fun _ => cost j * ((w.length:ℝ)+1))).mul (common_list R w h)

end FittedMoments

#print axioms FittedMoments.common_const
#print axioms FittedMoments.Common.mul
#print axioms FittedMoments.common_field
#print axioms FittedMoments.common_list
#print axioms FittedMoments.common_bill
