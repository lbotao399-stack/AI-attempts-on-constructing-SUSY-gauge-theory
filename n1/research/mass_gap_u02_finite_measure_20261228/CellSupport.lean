import XuGap.ArbitraryEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Literal local spin factors and spatial contact support
-/

open XuGap.ActualMicroscopicRowsU01
variable (r : XuGap.ActualU1FiniteRegulator)

theorem cell_contact (i j : r.slots) :
    XuGap.actualU1SourceFunctional r (insertEquation r (emptyRequest r)
      (fun _ => r.physicalFieldRow (Pi.single j 1)) (fun _ => Pi.single i 1)) =
      (r.spacing:ℂ)^4 *
        (if i.1 = j.1 ∧ i.2.2 = j.2.2 then -chargeSpin i.2.1 j.2.1 else 0) := by
  rw [normalized_pair,Matrix.single_one_vecMul,dotProduct_single_one]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2 <;> simp [charge,liftSpin,h]

def OnSites (s : Set (Site r.geometry.n)) (f : SourceRow r) :=
  ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, i.1 ∉ s → f U i = 0

theorem current_sites (x : Site r.geometry.n) (μ α : Fin 4) :
    OnSites r {x} (fun U => supercurrentRow U x μ α) :=
  fun U _ i h => supercurrent_offsite U x μ α i h

theorem curvature_sites (x : Site r.geometry.n) (α : Fin 4) :
    OnSites r {x} (fun U => curvatureTraceRow U x α) :=
  fun U _ i h => trace_offsite U x α i h

theorem gluino_sites (s : Set (Site r.geometry.n)) (f : r.slots → ℂ)
    (h : ∀ i, i.1 ∉ s → f i = 0) :
    OnSites r s (fun _ => r.physicalFieldRow f) := by
  intro U _ i hi
  simp [smeared_vector,h i hi]

theorem disjoint_sites {s t : Set (Site r.geometry.n)} {g u : SourceRow r}
    (d : Disjoint s t) (hg : OnSites r s g) (hu : OnSites r t u)
    (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) : Apart r (g U) (u U) := by
  intro i j e _
  by_cases h : i.1 ∈ s
  · right
    exact hu U ha j (fun b => Set.disjoint_left.mp d h (e.symm ▸ b))
  · exact Or.inl (hg U ha i h)

theorem physical_locality (q : XuGap.ActualU1FiniteSourceRequest r) (i : Fin q.degree)
    (g : SourceRow r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)
    (s : Set (Site r.geometry.n)) (t : Fin q.degree → Set (Site r.geometry.n))
    (he : ∀ U, q.rows U i = r.physicalEquationRow U (g U))
    (hg : OnSites r s g)
    (hf : ∀ j, j ≠ i → OnSites r (t j) (fun U => q.rows U j))
    (hd : ∀ j, j ≠ i → Disjoint s (t j)) :
    tested r q c S = 0 :=
  isolated_all_degrees r g c S i he (fun U ha j h =>
    disjoint_sites r (hd j h) hg (hf j h) U ha)

#print axioms XuGap.OriginalMeasure.cell_contact
#print axioms XuGap.OriginalMeasure.current_sites
#print axioms XuGap.OriginalMeasure.curvature_sites
#print axioms XuGap.OriginalMeasure.gluino_sites
#print axioms XuGap.OriginalMeasure.disjoint_sites
#print axioms XuGap.OriginalMeasure.physical_locality

end XuGap.OriginalMeasure
