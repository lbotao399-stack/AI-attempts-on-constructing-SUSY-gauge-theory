import Step05ActualBareMixedStrikeRootedFiniteSequence432

/-! Actual H/D/T two-history factor labels. A second changed factor
has its own weighted row/col difference cap but no new root. The
first distinguished MID strike still uses its own actual anchored
support. Both histories remain literal physical arguments. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def actualBareHistoryFactorDelta432 (F:ActualBareRootFactor432)
    (V W:Paper.GaugeField N):Paper.FieldOp N:=
  actualBareRootFactorMatrix432 F V-actualBareRootFactorMatrix432 F W

def actualBareHistoryFactorDeltaKernel432 (F:ActualBareRootFactor432)
    (V W:Paper.GaugeField N)(stride:ℕ)(a:ℝ):ActualBarePositiveKernel432 N:=
  fun i j=>actualBareHullWeight432 (actualBareRootFactorRad432 F) stride a*
    ‖actualBareEncoderSpinBlock432 (actualBareHistoryFactorDelta432 F V W) i j‖

theorem actualBareHistoryFactorDeltaKernelBound432
    (F:ActualBareRootFactor432)(V W:Paper.GaugeField N)(C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,‖actualBareHistoryFactorDelta432 F V W p q‖≤C)
    (stride:ℕ)(a:ℝ):
    actualBarePositiveKernelBound432
      (actualBareHistoryFactorDeltaKernel432 F V W stride a)
      (actualBareHullWeight432 (actualBareRootFactorRad432 F) stride a*
        (12*((2*actualBareRootFactorRad432 F+1:ℕ):ℝ)^4*C)):=by
  let A:=fun _:Paper.GaugeField N=>actualBareHistoryFactorDelta432 F V W
  let rad:=actualBareRootFactorRad432 F
  have hStrict:YM.CF.Lat.Strict A rad:=by
    constructor
    · intro X p q hsep
      simp [A,actualBareHistoryFactorDelta432,
        (actualBareRootFactorStrict432 F).stops _ _ _ hsep]
    · intro p q X Y hlocal
      rfl
  have hw:0≤actualBareHullWeight432 rad stride a:=by unfold actualBareHullWeight432;positivity
  refine ⟨by positivity,fun i j=>by unfold actualBareHistoryFactorDeltaKernel432;positivity,?_,?_⟩
  · intro i
    unfold actualBareHistoryFactorDeltaKernel432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockRow432 A rad hStrict V C hC hentry i) hw
  · intro j
    unfold actualBareHistoryFactorDeltaKernel432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockCol432 A rad hStrict V C hC hentry j) hw

def actualBareHistoryFactorDeltaList432
    (left right:List ActualBareRootFactor432)(G:ActualBareRootFactor432)
    (V₀ V₁ V₂ V₃:Paper.GaugeField N)(C:ℝ)(stride:ℕ)(a:ℝ):
    List (ActualBarePositiveKernel432 N×ℝ):=
  actualBareRootFactorList432 left V₀ stride a++
    [(actualBareHistoryFactorDeltaKernel432 G V₁ V₂ stride a,
      actualBareHullWeight432 (actualBareRootFactorRad432 G) stride a*
        (12*((2*actualBareRootFactorRad432 G+1:ℕ):ℝ)^4*C))]++
      actualBareRootFactorList432 right V₃ stride a

theorem actualBareHistoryFactorDeltaListBound432
    (left right:List ActualBareRootFactor432)(G:ActualBareRootFactor432)
    (V₀ V₁ V₂ V₃:Paper.GaugeField N)(C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,‖actualBareHistoryFactorDelta432 G V₁ V₂ p q‖≤C)
    (stride:ℕ)(a:ℝ)(ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength):
    ∀p∈actualBareHistoryFactorDeltaList432 left right G V₀ V₁ V₂ V₃ C stride a,
      actualBarePositiveKernelBound432 p.1 p.2:=by
  intro p hp
  simp only [actualBareHistoryFactorDeltaList432,List.mem_append,List.mem_singleton] at hp
  rcases hp with (hp|hp)|hp
  · obtain ⟨F,hF,he⟩:=List.mem_map.mp hp
    rw [←he]
    exact actualBareRootFactorKernelBound432 F V₀ stride a ha
  · rw [hp]
    exact actualBareHistoryFactorDeltaKernelBound432 G V₁ V₂ C hC hentry stride a
  · obtain ⟨F,hF,he⟩:=List.mem_map.mp hp
    rw [←he]
    exact actualBareRootFactorKernelBound432 F V₃ stride a ha

/-- Literal e strike with a second actual history-difference factor
anywhere in its prefix or suffix. Use the actual four physical
arguments for that marked factor; no independent law or root. -/
theorem actualBareTwoStrikeRootBound432
    (F:ActualBareRootFactor432)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,
      ‖actualBareRootFactorMatrix432 F (actualNumericalSingleMIDReplace432 V e g) p q-
        actualBareRootFactorMatrix432 F V p q‖≤C*actualAdjointConductance432 g (V e))
    (stride:ℕ)(a:ℝ)(l r:List (ActualBarePositiveKernel432 N×ℝ))
    (hl:∀p∈l,actualBarePositiveKernelBound432 p.1 p.2)
    (hr:∀p∈r,actualBarePositiveKernelBound432 p.1 p.2):
    let rad:=actualBareRootFactorRad432 F
    let d:=actualBareHullWeight432 rad stride a*
      (12*((2*rad+1:ℕ):ℝ)^4*C*actualAdjointConductance432 g (V e))
    actualBareStruckAllSequencePrice432 (actualBarePositiveRoute432 (l.map Prod.fst))
      (actualBareSingleMIDStruckKernel432 (actualBareRootFactorMatrix432 F) rad V e g stride a)
      (actualBarePositiveRoute432 (r.map Prod.fst))≤
      8*((2*rad+5:ℕ):ℝ)^4*(l.map Prod.snd).prod*d*(r.map Prod.snd).prod:=
  actualBareSingleMIDRootedFiniteSequenceBound432 (actualBareRootFactorMatrix432 F)
    (actualBareRootFactorRad432 F) (actualBareRootFactorStrict432 F) V e g C hC hentry stride a l r hl hr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareHistoryFactorDeltaListBound432
#print axioms Step17Source.Occupied.Marked.actualBareTwoStrikeRootBound432
