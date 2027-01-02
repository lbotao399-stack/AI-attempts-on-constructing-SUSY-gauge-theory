import ExactContacts.EntrySamples

/-!
# Simultaneous exact physical readout on the separated complex domain
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied LatticeGap LatticeGap.Xi XuGap.MagneticGrid
open XuGap.MagneticFock947 ExactContacts.Marked
variable {n m : ℕ} [NeZero n] {β : ℝ} {D : Op n}
open MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N : ℕ} {f g : GoT.Test}

theorem integrate_readout (X : Xi.Auxiliary P) (N : ℕ) (f g : GoT.Test) (β : ℝ) :
    (∫ U, readout X N f g (fun p q => linkEntry β p q U) ∂linkMeasure (X.size N)) =
      readout X N f g (fun p q => ∫ U, linkEntry β p q U ∂linkMeasure (X.size N)) := by
  letI : IsProbabilityMeasure (linkMeasure (X.size N)) := by unfold linkMeasure; infer_instance
  have a (p q : Point (X.size N)) :
      Integrable (fun U => (linkEntry β p q U : ℂ)) (linkMeasure (X.size N)) :=
    ((entry_continuous (X.lattice N) β p q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).ofReal
  unfold readout
  rw [integral_finset_sum _ (fun _ _ => integrable_finset_sum _ fun _ _ =>
    integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ => (a _ _).const_mul _)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finset_sum _ (fun _ _ => integrable_finset_sum _ fun _ _ =>
    integrable_finset_sum _ fun _ _ => (a _ _).const_mul _)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finset_sum _ (fun _ _ => integrable_finset_sum _ fun _ _ => (a _ _).const_mul _)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finset_sum _ (fun _ _ => (a _ _).const_mul _)]
  simp only [integral_const_mul,integral_complex_ofReal]

theorem sample_numerator (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i)
    (h : slotCount (X.size N) < m) :
    numerator X i N (f,g) = (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) *
      readout X N f g (entryTable m (P.tr.β i N)) := by
  rw [numerator_aligned N (aligned_pair X b) s,Magnetic.integral]
  simp only [density_eq,density_table s,integral_const_mul,integrate_readout,
    funext (fun p => funext (entry_table (X.lattice N) h (P.tr.β i N) p))]

theorem exact_pair (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i)
    (h : slotCount (X.size N) < m) :
    0 < sample m 0 (emptyIntegral (X.size N) (P.tr.β i N)) ∧
    X.pair i N f g = (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) *
      readout X N f g (entryTable m (P.tr.β i N)) /
        (sample m 0 (emptyIntegral (X.size N) (P.tr.β i N)) : ℂ) := by
  rw [sample_vacuum (X.lattice N) h,←sample_numerator s b h,←divisor]
  exact ⟨original_pos X i N,rfl⟩

end ExactContacts.Sampling
