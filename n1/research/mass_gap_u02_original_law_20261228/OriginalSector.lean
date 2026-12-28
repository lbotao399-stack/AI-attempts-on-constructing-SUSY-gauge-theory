import XuGap.OriginalDegree

/-!
# Measurability of the exact zero-mode sectors

On the original nonzero gauge weight, low-nullity sets are open.
A nonzero weighted coordinate insertion gives the neighborhood, without
a measurable choice of basis or of a family of eigenvectors.
-/

noncomputable section
open Matrix MeasureTheory Set
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

def activeBelow (k : ℕ) : Set r.gaugeConfig :=
  {U | originalActive r U ∧ actualU1Nullity r U ≤ k}

def originalSector (k : ℕ) : Set r.gaugeConfig :=
  {U | originalActive r U ∧ actualU1Nullity r U = k}

theorem originalProduct_continuous (B : Matrix (Fin k) r.slots ℂ) :
    Continuous (fun U => originalProduct r U B) :=
  ActualU1SourceWellDefinedU01.actual_weighted_word_continuous r.beta masslessTuning k
    (fun _ => B) continuous_const
    (fun U h => ActualU1AdmittedPolarityU01.actual_slack_admitted r.beta U h)

theorem originalProduct_support (B : Matrix (Fin k) r.slots ℂ) :
    Function.support (fun U => originalProduct r U B) ⊆ activeBelow r k := by
  intro U h
  exact ⟨((originalProduct_nonzero_iff r U B).mp h).1,
    le_of_not_gt (fun hk => h (originalProduct_below r U B hk))⟩

theorem activeBelow_open (k : ℕ) : IsOpen (activeBelow r k) := by
  rw [isOpen_iff_forall_mem_open]
  intro U h
  obtain ⟨s,_,hs⟩ := originalProduct_detects r U h.1 rfl
  let B := Matrix.of fun j => r.physicalFieldRow (Pi.single (s j) 1)
  refine ⟨Function.support (fun V => originalProduct r V B),?_,?_,hs⟩
  · intro V hv
    have ht := originalProduct_support r B hv
    exact ⟨ht.1,ht.2.trans h.2⟩
  exact isOpen_ne_fun (originalProduct_continuous r B) continuous_const

theorem originalSector_measurable (k : ℕ) : MeasurableSet (originalSector r k) := by
  cases k with
  | zero =>
    have he : originalSector r 0 = activeBelow r 0 := by
      ext U
      simp [originalSector,activeBelow]
    rw [he]
    exact (activeBelow_open r _).measurableSet
  | succ k =>
    have he : originalSector r (k+1) = activeBelow r (k+1) \ activeBelow r k := by
      ext U
      simp only [originalSector,activeBelow,mem_setOf_eq,mem_diff]
      by_cases h : originalActive r U <;> simp [h]
      omega
    rw [he]
    exact (activeBelow_open r _).measurableSet.diff (activeBelow_open r _).measurableSet

theorem originalSector_odd (hk : Odd k) : originalSector r k = ∅ := by
  apply Set.eq_empty_of_forall_not_mem
  intro U h
  have he := actualU1Nullity_even r U h.1
  rw [show actualU1Nullity r U = k from h.2] at he
  exact (Nat.not_even_iff_odd.mpr hk) he

theorem originalSector_disjoint (j k : ℕ) (h : j ≠ k) :
    Disjoint (originalSector r j) (originalSector r k) :=
  Set.disjoint_left.mpr fun _ hj hk => h (hj.2.symm.trans hk.2)

end XuGap

#print axioms XuGap.originalProduct_continuous
#print axioms XuGap.originalProduct_support
#print axioms XuGap.activeBelow_open
#print axioms XuGap.originalSector_measurable
#print axioms XuGap.originalSector_odd
#print axioms XuGap.originalSector_disjoint
