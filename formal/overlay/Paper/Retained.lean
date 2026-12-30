import Paper.Identities
import Paper.Variation

/-! # Conditioning the doubled Haar law on the gluino transports

All first links start at odd sites. All second links start outside
that set. For any prescribed retained field, overwrite just the first
links, keeping the second links and every unused edge. The first links
of the auxiliary integration then have total mass one. -/

namespace Paper.Retained
open MeasureTheory
noncomputable section
variable {N : ℕ+}

/-- Prescribe the two-link products V, retaining the other variables of U. -/
def insert (V : GaugeField N) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => Function.extend fineSite
    (fun x => V (x,e.2) * (U (fineSite x + unitStep e.2,e.2))⁻¹)
    (fun y => U (y,e.2)) e.1

lemma first (V : GaugeField N) (U : GaugeField (N*2)) (x : Lattice N) (i) :
    insert V U (fineSite x,i) = V (x,i) * (U (fineSite x + unitStep i,i))⁻¹ :=
  site_injective.extend_apply _ _ x

lemma remaining (V : GaugeField N) (U : GaugeField (N*2)) (y : Lattice (N*2)) (i)
    (hy : ¬∃ x : Lattice N, fineSite x = y) :
    insert V U (y,i) = U (y,i) :=
  Function.extend_apply' _ _ y hy

theorem section_links (V : GaugeField N) (U : GaugeField (N*2)) :
    fermionLinks (insert V U) = V := by
  funext ⟨x,i⟩
  change insert V U (fineSite x,i) * insert V U (fineSite x + unitStep i,i) = V (x,i)
  rw [first,remaining _ _ _ _ (by rintro ⟨y,h⟩; exact site_odd y x i h.symm)]
  group

lemma insert_continuous : Continuous (Function.uncurry (insert (N:=N))) := by
  refine continuous_pi fun ⟨y,i⟩ => ?_
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [Function.uncurry,first]
    fun_prop
  simp only [Function.uncurry,remaining _ _ _ _ h]
  fun_prop

lemma translated (V : GaugeField N) :
    MeasurePreserving (fun U => insert (V * fermionLinks U) U)
      (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) := by
  let A : GaugeField (N*2) := fun e =>
    Function.extend fineSite (fun x => V (x,e.2)) (fun _ => 1) e.1
  have eq : (fun U => insert (V * fermionLinks U) U) = fun U => A * U := by
    funext U ⟨y,i⟩
    by_cases h : ∃ x : Lattice N, fineSite x = y
    · obtain ⟨x,rfl⟩ := h
      simp only [first,Pi.mul_apply,fermionLinks,A,site_injective.extend_apply]
      group
    rw [remaining _ _ _ _ h,Pi.mul_apply]
    simp only [A,Function.extend_apply' _ _ _ h,one_mul]
  rw [eq]
  exact measurePreserving_pi (fun _ => haar) (fun _ => haar)
    (f:=fun e u => A e * u) fun e => measurePreserving_mul_left haar (A e)

/-- Sampling V and U independently and overwriting the first edges
gives exactly the original fine product probability. -/
theorem law : MeasurePreserving (Function.uncurry (insert (N:=N)))
    ((gaugeMeasure N).prod (gaugeMeasure (N*2))) (gaugeMeasure (N*2)) := by
  have m := (insert_continuous (N:=N)).measurable
  refine ⟨m,?_⟩
  ext s hs
  let S := Function.uncurry (insert (N:=N)) ⁻¹' s
  let T := {a : GaugeField N × GaugeField (N*2) | insert (a.1 * fermionLinks a.2) a.2 ∈ s}
  have hT : MeasurableSet T := by
    have t : Continuous (fun a : GaugeField N × GaugeField (N*2) => (a.1 * fermionLinks a.2,a.2)) :=
      (continuous_fst.mul (links_continuous.comp continuous_snd)).prodMk continuous_snd
    exact (m.comp t.measurable) hs
  rw [Measure.map_apply m hs,Measure.prod_apply_symm (m hs)]
  calc
    _ = ((gaugeMeasure N).prod (gaugeMeasure (N*2))) T := by
      rw [Measure.prod_apply_symm hT]
      apply lintegral_congr
      intro U
      have t : MeasurePreserving (fun V => V * fermionLinks U) (gaugeMeasure N) (gaugeMeasure N) :=
        measurePreserving_pi (fun _ => haar) (fun _ => haar)
          (f:=fun e v => v * fermionLinks U e) fun e => haar_right _
      exact (t.measure_preimage (s:= (fun x => (x,U)) ⁻¹' S)
        (((measurable_id.prodMk measurable_const) (m hs)).nullMeasurableSet)).symm
    _ = _ := by
      rw [Measure.prod_apply hT]
      have e (V : GaugeField N) :
          gaugeMeasure (N*2) (Prod.mk V ⁻¹' T) = gaugeMeasure (N*2) s :=
        (translated V).measure_preimage hs.nullMeasurableSet
      simp only [e,lintegral_const,measure_univ,mul_one]

theorem projection : MeasurePreserving (fermionLinks (N:=N))
    (gaugeMeasure (N*2)) (gaugeMeasure N) := by
  refine ⟨links_continuous.measurable,?_⟩
  have h := law (N:=N)
  rw [← h.map_eq,Measure.map_map links_continuous.measurable h.measurable]
  have e : fermionLinks ∘ Function.uncurry (insert (N:=N)) = Prod.fst := by
    funext ⟨V,U⟩
    exact section_links V U
  rw [e]
  exact measurePreserving_fst.map_eq

/-- Full disintegration, with no division by a fixed-background integral. -/
theorem disintegrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : GaugeField (N*2) → E} (h : Integrable F (gaugeMeasure (N*2))) :
    (∫ U, F U ∂gaugeMeasure (N*2)) =
    ∫ V, ∫ U, F (insert V U) ∂gaugeMeasure (N*2) ∂gaugeMeasure N := by
  have m := law (N:=N)
  have i := (m.integrable_comp h.aestronglyMeasurable).mpr h
  refine Eq.trans ?_ (integral_prod _ i)
  have hm := h.aestronglyMeasurable
  rw [← m.map_eq] at hm
  have e := integral_map m.measurable.aemeasurable hm
  rw [m.map_eq] at e
  exact e

end
end Paper.Retained
