import Su2Spatial.LimitSeries

/-! Gauge-dependent rows use actual bounded Borel coefficients. This strengthens the spatial support calculation of Su2Thermal.Bridge to simultaneous control in all directions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def cellCoefficient (b : ℕ) (c : BoxScalar) := cellCylinder b c ∧ boundedBorel c

theorem cellCoefficient.mono (h : cellCoefficient d c) (hd : d ≤ b) : cellCoefficient b c :=
  ⟨h.1.mono hd,h.2⟩

theorem cellCoefficient.constant (z : ℂ) : cellCoefficient b (fun _ _ => z) :=
  ⟨cellCylinder.constant z,boundedBorel.const z⟩

theorem inCell.neg {x : CoverSite} (h : inCell b x) : inCell b (-x) := by
  intro i
  simpa only [Pi.neg_apply,abs_neg] using h i

theorem cellCoefficient.color {x : CoverSite} (hx : inCell d x) (j : Fin 4) (p q : Fin 3) :
    cellCoefficient d (fun r U => (adjColor (U (projectSite r.geometry.n x,j)) p q : ℂ)) := by
  refine ⟨⟨cylinder.color hx.cube j p q,?_⟩,?_⟩
  · intro r s _ _ U V h
    simp only [h x hx j]
  intro s
  have h : Continuous (fun U : s.gaugeConfig => (adjColor (U (projectSite s.geometry.n x,j)) p q : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((ActualU1SourceWellDefinedU01.adjColor_continuous p q).comp (continuous_apply _))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,M,fun U => hM U (Set.mem_univ _)⟩

inductive cellVector (d : ℕ) : BoxVector → Prop where
  | basis (i : CoverSlot) (hi : inCell d i.1) :
    cellVector d (fun r _ => boxRow r.geometry.n i)
  | zero : cellVector d 0
  | add {v w} : cellVector d v → cellVector d w → cellVector d (v+w)
  | smul {c : BoxScalar} {v} : cellCoefficient d c → cellVector d v →
    cellVector d (fun r U => c r U • v r U)

def cellRange (b : ℕ) (A : BoxMatrix) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃u : BoxVector⦄, cellVector d u →
    cellVector (d+b) (fun r U => u r U ᵥ* A r U)


variable {u v : BoxVector}
theorem cellVector.mono (h : cellVector d u) (hd : d ≤ b) : cellVector b u := by
  induction h with
  | basis i hi => exact .basis i (hi.mono hd)
  | zero => exact .zero
  | add _ _ hf hg => exact hf.add hg
  | smul hc _ hv => exact cellVector.smul (hc.mono hd) hv

theorem cellVector.const_smul (h : cellVector d u) (z : ℂ) : cellVector d (z • u) :=
  cellVector.smul (cellCoefficient.constant z) h

theorem cellVector.neg (h : cellVector d u) : cellVector d (-u) := by
  simpa using h.const_smul (-1)

theorem cellVector.sub (h : cellVector d u) (g : cellVector d v) : cellVector d (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem cellVector.sum {I : Type} (S : Finset I) (f : I → BoxVector)
    (h : ∀ i ∈ S, cellVector d (f i)) : cellVector d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Thermal.Su2Construction
end
