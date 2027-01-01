import ActualHardTwoGeometry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact Haar change of variables on the physical fine-link space.
This is the altered hard-two conditional law before Wilson weighting,
not a Gaussian approximation or an assumption of independent
interacting fine marker expectations. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
open Classical

variable (N : ℕ+)

def rMeasure : Measure (RField N) := Measure.pi fun _ => Paper.haar

def secondRangeMeasure : Measure (SecondRange N → Paper.SU2) := Measure.pi fun _=>Paper.haar

instance : IsProbabilityMeasure (rMeasure N) := by unfold rMeasure; infer_instance
instance : IsProbabilityMeasure (secondRangeMeasure N) := by unfold secondRangeMeasure; infer_instance

/-- The purely coordinate split, reindexing precisely the second links
by the coarse link roster. The remaining links include every first link. -/
def secondReindex : (SecondRange N→Paper.SU2) ≃ᵐ Paper.GaugeField N :=
  (MeasurableEquiv.piCongrLeft (fun _ : SecondRange N => Paper.SU2) (secondEquiv N)).symm

def splitCoordinates : Paper.GaugeField (N*2) ≃ᵐ RField N × Paper.GaugeField N :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineLink N=>Paper.SU2)
    (fun e=>e∈SecondRange N)).trans MeasurableEquiv.prodComm).trans
      ((MeasurableEquiv.refl (RField N)).prodCongr (secondReindex N))

@[simp] theorem split_first (U : Paper.GaugeField (N*2)) (e : RIndex N) :
    (splitCoordinates N U).1 e = U e.val := rfl

@[simp] theorem split_second (U : Paper.GaugeField (N*2)) (e : CoarseLink N) :
    (splitCoordinates N U).2 e = U (secondLink N e) := rfl

theorem secondReindex_preserving :
    MeasurePreserving (secondReindex N) (secondRangeMeasure N) (Paper.gaugeMeasure N) := by
  unfold secondReindex
  exact (measurePreserving_piCongrLeft (fun _ : SecondRange N=>Paper.haar) (secondEquiv N)).symm
    (MeasurableEquiv.piCongrLeft (fun _ : SecondRange N=>Paper.SU2) (secondEquiv N))

theorem splitCoordinates_preserving :
    MeasurePreserving (splitCoordinates N) (Paper.gaugeMeasure (N*2))
      ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineLink N=>Paper.SU2)
    (fun e=>e∈SecondRange N)) (Paper.gaugeMeasure (N*2))
      ((secondRangeMeasure N).prod (rMeasure N)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _=>Paper.haar) (fun e=>e∈SecondRange N)
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm (α:=SecondRange N→Paper.SU2) (β:=RField N))
      ((secondRangeMeasure N).prod (rMeasure N)) ((rMeasure N).prod (secondRangeMeasure N)) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (fun p : RField N×(SecondRange N→Paper.SU2) =>
        (p.1,secondReindex N p.2)) ((rMeasure N).prod (secondRangeMeasure N))
          ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
    apply (MeasurePreserving.id (rMeasure N)).skew_product (g:=fun _=>secondReindex N)
    · exact (secondReindex N).measurable.comp measurable_snd
    · exact Filter.Eventually.of_forall (fun _=>(secondReindex_preserving N).map_eq)
  exact h3.comp (h2.comp h1)

/-- The held R changes only the second link of each coarse link by
left multiplication with the actual first link. The inverse uses the
true noncommutative inverse in SU(2). -/
def hardTwoShear : (RField N×Paper.GaugeField N) ≃ᵐ (RField N×Paper.GaugeField N) where
  toEquiv := {
    toFun := fun p => (p.1,fun e=>p.1 (heldFirst N e)*p.2 e)
    invFun := fun p => (p.1,fun e=>(p.1 (heldFirst N e))⁻¹*p.2 e)
    left_inv := by
      intro p
      ext e
      · rfl
      · simp
    right_inv := by
      intro p
      ext e
      · rfl
      · simp }
  measurable_toFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun e=>
    ((measurable_pi_apply (heldFirst N e)).comp measurable_fst).mul
      ((measurable_pi_apply e).comp measurable_snd))
  measurable_invFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun e=>
    (((measurable_pi_apply (heldFirst N e)).comp measurable_fst).inv).mul
      ((measurable_pi_apply e).comp measurable_snd))

theorem hardTwoShear_preserving :
    MeasurePreserving (hardTwoShear N) ((rMeasure N).prod (Paper.gaugeMeasure N))
      ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
  change MeasurePreserving (fun p : RField N×Paper.GaugeField N=>
    (p.1,fun e=>p.1 (heldFirst N e)*p.2 e)) _ _
  apply (MeasurePreserving.id (rMeasure N)).skew_product
    (μc:=Paper.gaugeMeasure N) (μd:=Paper.gaugeMeasure N)
    (g:=fun (R:RField N) (V:Paper.GaugeField N) e=>R (heldFirst N e)*V e)
  · exact measurable_pi_iff.mpr fun e =>
      ((measurable_pi_apply (heldFirst N e)).comp measurable_fst).mul
        ((measurable_pi_apply e).comp measurable_snd)
  · apply Filter.Eventually.of_forall
    intro R
    exact (measurePreserving_pi (fun _ : CoarseLink N=>Paper.haar) (fun _=>Paper.haar)
      (f:=fun e u=>R (heldFirst N e)*u) (fun e=>measurePreserving_mul_left Paper.haar _)).map_eq

/-- Exact Haar disintegration of the author's actual fine field. Its
second output is the literal fermionLinks, not a new coarse link
definition. Independence refers to the bare product Haar law only. -/
def hardTwoEquiv : Paper.GaugeField (N*2) ≃ᵐ RField N×Paper.GaugeField N :=
  (splitCoordinates N).trans (hardTwoShear N)

theorem hardTwo_preserving :
    MeasurePreserving (hardTwoEquiv N) (Paper.gaugeMeasure (N*2))
      ((rMeasure N).prod (Paper.gaugeMeasure N)) :=
  (hardTwoShear_preserving N).comp (splitCoordinates_preserving N)

@[simp] theorem hardTwo_held (U : Paper.GaugeField (N*2)) (e : RIndex N) :
    (hardTwoEquiv N U).1 e=U e.val := rfl

@[simp] theorem hardTwo_coarse (U : Paper.GaugeField (N*2)) :
    (hardTwoEquiv N U).2 = Paper.fermionLinks U := rfl

theorem hardTwo_inverse_coarse (R : RField N) (V : Paper.GaugeField N) :
    Paper.fermionLinks ((hardTwoEquiv N).symm (R,V))=V := by
  rw [←hardTwo_coarse N,(hardTwoEquiv N).apply_symm_apply]

theorem hardTwo_inverse_held (R : RField N) (V : Paper.GaugeField N) (e : RIndex N) :
    (hardTwoEquiv N).symm (R,V) e.val=R e := by
  have h := hardTwo_held N ((hardTwoEquiv N).symm (R,V)) e
  rw [(hardTwoEquiv N).apply_symm_apply] at h
  exact h.symm

/-- For every actual second link the inverse reconstructs its nonabelian
factor using the true first link, with no numerical model of U|V. -/
theorem hardTwo_inverse_second (R : RField N) (V : Paper.GaugeField N) (e : CoarseLink N) :
    (hardTwoEquiv N).symm (R,V) (secondLink N e)=(R (heldFirst N e))⁻¹*V e := by
  let U := (hardTwoEquiv N).symm (R,V)
  have hc := congrFun (hardTwo_inverse_coarse N R V) e
  change U (firstLink N e)*U (secondLink N e)=V e at hc
  rw [show U (firstLink N e)=R (heldFirst N e) from hardTwo_inverse_held N R V (heldFirst N e)] at hc
  rw [←hc,←mul_assoc,inv_mul_cancel,one_mul]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.split_first
#print axioms Step17Source.Occupied.HardTwo.split_second
#print axioms Step17Source.Occupied.HardTwo.secondReindex_preserving
#print axioms Step17Source.Occupied.HardTwo.splitCoordinates_preserving
#print axioms Step17Source.Occupied.HardTwo.hardTwoShear_preserving
#print axioms Step17Source.Occupied.HardTwo.hardTwo_preserving
#print axioms Step17Source.Occupied.HardTwo.hardTwo_held
#print axioms Step17Source.Occupied.HardTwo.hardTwo_coarse
#print axioms Step17Source.Occupied.HardTwo.hardTwo_inverse_coarse
#print axioms Step17Source.Occupied.HardTwo.hardTwo_inverse_held
#print axioms Step17Source.Occupied.HardTwo.hardTwo_inverse_second
