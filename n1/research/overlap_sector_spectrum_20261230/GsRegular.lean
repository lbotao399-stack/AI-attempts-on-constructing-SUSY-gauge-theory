import GsRMK

/-!
# Regular Borel probabilities are determined by continuous matrix entries
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

variable {μ ν : Measure X}

theorem open_le [μ.Regular] [IsFiniteMeasure μ]
    (eq : ∀ f : C(X,ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (U : Set X) (o : IsOpen U) : μ U ≤ ν U := by
  rw [o.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun s => iSup_le fun k => ?_
  obtain ⟨f,h,r,c,v⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl
    (Set.disjoint_left.mpr fun _ hK hc => hc (s hK))
  have a : Integrable f μ := f.continuous.integrable_of_hasCompactSupport c
  have e : μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
    a.measure_le_integral (Eventually.of_forall fun x => (v x).1)
      (fun x hx => (h hx).ge)
  rw [eq] at e
  exact e.trans (integral_le_measure (fun x _ => (v x).2) (fun x hx => (r hx).le))

theorem regular_ext [μ.Regular] [ν.Regular] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eq : ∀ f : C(X,ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  ext A _
  have e (U : Set X) (o : IsOpen U) : μ U = ν U :=
    le_antisymm (open_le eq U o) (open_le (fun f => (eq f).symm) U o)
  rw [A.measure_eq_iInf_isOpen μ,A.measure_eq_iInf_isOpen ν]
  exact iInf_congr fun U => iInf_congr fun _ => iInf_congr fun o => e U o

theorem unique (r : Readout T g μ) (t : Readout T g ν) : μ = ν := by
  haveI := r.1
  haveI := r.2.1
  haveI := t.1
  haveI := t.2.1
  apply regular_ext
  intro f
  have h := (r.2.2 (g.symm (embedReal f))).trans (t.2.2 _).symm
  rw [g.apply_symm_apply] at h
  change (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν at h
  rwa [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at h

#print axioms SectorSpectrum.open_le
#print axioms SectorSpectrum.regular_ext
#print axioms SectorSpectrum.unique
end SectorSpectrum
