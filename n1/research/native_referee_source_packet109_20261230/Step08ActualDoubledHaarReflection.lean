import Step08ActualDoubledReflection
import Step08NormalizedHaarInversion
namespace Paper
open MeasureTheory
noncomputable section
variable {N : ℕ+}

theorem doubledReflectSite_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectSite cut μ) := by
  intro y
  funext j
  by_cases h : j=μ
  · subst j
    simp only [doubledReflectSite,if_true]
    ring
  · simp [doubledReflectSite,h]

/-- Positive stored fine links are permuted; reversing normal orientation is
encoded by using the reflected head as the new base. -/
def doubledReflectStoredLink (cut : Lattice N) (μ : Fin 4) :
    Lattice (N*2) × Fin 4 → Lattice (N*2) × Fin 4 :=
  fun e => (if e.2=μ then doubledReflectSite cut μ (e.1+unitStep e.2)
    else doubledReflectSite cut μ e.1,e.2)

theorem doubledReflectStoredLink_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectStoredLink cut μ) := by
  rintro ⟨x,i⟩
  by_cases h : i=μ
  · subst i
    have hz := doubledReflectSite_step cut μ μ x
    rw [if_pos rfl] at hz
    have hh : doubledReflectSite cut μ (doubledReflectSite cut μ (x+unitStep μ)+unitStep μ)=x := by
      rw [hz,sub_add_cancel,doubledReflectSite_involutive cut μ x]
    simp [doubledReflectStoredLink,hh]
  · simp [doubledReflectStoredLink,h,doubledReflectSite_involutive cut μ x]

theorem doubledReflectGauge_stored_apply (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField (N*2)) (e : Lattice (N*2)×Fin 4) :
    doubledReflectGauge cut μ U e=
        if e.2=μ then (U (doubledReflectStoredLink cut μ e))⁻¹
        else U (doubledReflectStoredLink cut μ e) := by
  by_cases h : e.2=μ <;> simp [doubledReflectGauge,doubledReflectStoredLink,h]

theorem doubledReflectGauge_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectGauge cut μ) := by
  intro U
  funext e
  have he : (doubledReflectStoredLink cut μ e).2=e.2 := rfl
  simp only [doubledReflectGauge_stored_apply,he]
  by_cases h : e.2=μ <;> simp [h,doubledReflectStoredLink_involutive cut μ e]

/-- Exact author's normalized product Haar on the actual doubled ZMod links,
with this arbitrary AP-cut-aligned mirror.  No inversion premise is assumed
because actual normalized SU2 Haar inversion was proved separately. -/
theorem actual_doubled_reflect_Haar (cut : Lattice N) (μ : Fin 4) :
    MeasurePreserving (doubledReflectGauge cut μ) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) := by
  classical
  letI := actual_haar_invInvariant
  let L := Lattice (N*2)×Fin 4
  let E : L ≃ L := ⟨doubledReflectStoredLink cut μ,doubledReflectStoredLink cut μ,
    doubledReflectStoredLink_involutive cut μ,doubledReflectStoredLink_involutive cut μ⟩
  let m := gaugeMeasure (N*2)
  have hp : MeasurePreserving (fun (u : GaugeField (N*2)) e => u (doubledReflectStoredLink cut μ e)) m m := by
    have hfun : (fun (u : GaugeField (N*2)) e => u (doubledReflectStoredLink cut μ e)) =
        (MeasurableEquiv.piCongrLeft (fun _ : L => SU2) E : (L→SU2)→(L→SU2)) := by
      funext u e
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : L => SU2) E u (E e)
      have he : E (E e)=e := doubledReflectStoredLink_involutive cut μ e
      rw [he] at h
      exact h.symm
    rw [hfun]
    exact measurePreserving_piCongrLeft (α:=fun _ : L=>SU2) (fun _ => haar) E
  have hi : MeasurePreserving
      (fun (u : GaugeField (N*2)) e => if e.2=μ then (u e)⁻¹ else u e) m m := by
    change MeasurePreserving (fun (u : L→SU2) e => if e.2=μ then (u e)⁻¹ else u e)
      (Measure.pi fun _ : L=>haar) (Measure.pi fun _ : L=>haar)
    exact measurePreserving_pi (fun _ : L => haar) (fun _ : L => haar)
      (f:=fun e (g : SU2) => if e.2=μ then g⁻¹ else g) (by
        intro e
        by_cases h : e.2=μ
        · simpa [h] using Measure.measurePreserving_inv haar
        · simp only [h,if_false]
          exact MeasurePreserving.id haar)
  have hcomp := hi.comp hp
  have hf : doubledReflectGauge cut μ =
      (fun (u : GaugeField (N*2)) e => if e.2=μ then (u e)⁻¹ else u e) ∘
        (fun (u : GaugeField (N*2)) e => u (doubledReflectStoredLink cut μ e)) := by
    funext u e
    exact doubledReflectGauge_stored_apply cut μ u e
  rw [hf]
  exact hcomp

#print axioms doubledReflectSite_involutive
#print axioms doubledReflectStoredLink_involutive
#print axioms doubledReflectGauge_involutive
#print axioms actual_doubled_reflect_Haar
end
end Paper
