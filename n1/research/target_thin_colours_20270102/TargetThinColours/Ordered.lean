import TargetThinColours.Evaluation

/-! Arbitrary coincidence patterns are evaluated on a single physical gauge configuration in any given order of roots. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem grouped (l q : List (Root N)) (hn : q.Nodup) (h : ∀ x ∈ l, x ∈ q) :
    packed l = (q.map (fun x => normal (field x) (l.count x))).prod := by
  induction q generalizing l with
  | nil =>
    cases l with
    | nil => exact packed_nil N
    | cons x l => exact (List.not_mem_nil (h x List.mem_cons_self)).elim
  | cons x q ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have tail : ∀ z ∈ l.filter (fun y => !(y == x)), z ∈ q := by
      intro z hz
      obtain ⟨hz,he⟩ := List.mem_filter.mp hz
      exact (List.mem_cons.mp (h z hz)).resolve_left (by simpa using he)
    rw [peel x,ih _ hn tail,List.map_cons,List.prod_cons]
    congr 2
    refine List.map_congr_left ?_
    intro y hy
    rw [root_count (show y ≠ x by rintro rfl; contradiction)]

def curve (N : ℕ+) (U : GaugeField (N*2)) (x : Root N) : Grassmann N :=
  (2 : ℂ)⁻¹ • latticeField x.1 U (.bilinear x.2)

theorem curve_eq (U : GaugeField (N*2)) (x : Root N) :
    curve N U x = field x := by
  rw [curve,physical_field,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem physical_word (r : Fin j → Root N) (q : List (Root N)) (hn : q.Nodup)
    (h : ∀ i, r i ∈ q) (U : GaugeField (N*2)) :
    singlet r = (q.map (fun x => normal (curve N U x)
       (Fintype.card (Row r x)))).prod := by
  rw [← packed_ofFn,grouped _ q hn (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i)]
  simp only [count_row,curve_eq]

end
end TargetThinColours

#print axioms TargetThinColours.grouped
#print axioms TargetThinColours.curve
#print axioms TargetThinColours.curve_eq
#print axioms TargetThinColours.physical_word
