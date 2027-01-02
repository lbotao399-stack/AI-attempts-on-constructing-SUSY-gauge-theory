import Paper.Index
import Paper.Target
import Paper.Step24
import YM.CF.Vp929.Retag.NativeSoftFactory

/-! Candidate direct target Wilson collar and Haar transport. Uses the existing physical operator-norm identity Paper.Step24.size_trace.
The marked Fock/Berezin dictionary is separate. -/
noncomputable section
namespace Paper

open Matrix MeasureTheory Filter
open scoped Topology ContDiff Matrix.Norms.L2Operator
open YM YM.CF YM.CF.SU YM.CF.Py.Rate YM.CF.SplitFlag.SoftStart

/-- Physical target cutoff: a fixed smooth function of Re Tr only. -/
def physicalCutoff (r : ℝ) (g : SU2) : ℝ :=
  cutoffPlateau ((2-(trace g.val).re)/r^2)

lemma physicalCutoff_valid {r : ℝ} (hr : 0<r) (hsmall : r≤1/1000) :
    IsCutoff (physicalCutoff r) := by
  refine ⟨⟨fun t=>cutoffPlateau ((2-t)/r^2),
    plateau_smooth.comp (by fun_prop),fun _=>rfl⟩,
    fun g=>(plateau_unit _).1,?_,fun g h=>?_⟩
  · unfold physicalCutoff
    have h1 : cutoffPlateau 0=1 := plateau_one (by norm_num)
    rw [show (2-(trace (1:SU2).val).re)/r^2=0 by simp [Matrix.trace_fin_two],h1]
    norm_num
  · have hU : g.valᴴ*g.val=1 :=
      mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1
    have hdet := (mem_specialUnitaryGroup_iff.mp g.property).2
    have hnorm := su2_trace_opNorm_sq g.val hU hdet
    have hn : ‖g.val-1‖ < r := by
      by_contra! h'
      apply h
      unfold physicalCutoff
      apply plateau_zero
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      rw [←hnorm]
      exact pow_le_pow_left₀ hr.le h' 2
    exact hn.le.trans hsmall

/-- The physical trace cutoff is exactly the same one used in the native
fixed-collar arrays. The equality uses normalized native HS chord squared,
whose value is the same trace expression as the physical SU(2) op norm. -/
lemma physicalCutoff_toE (r : ℝ) (g : SU2) :
    traceCollar cutoffPlateau r (toE g) = physicalCutoff r g := by
  unfold traceCollar physicalCutoff
  rw [SU.group.chord_price]
  congr 1
  change (2*(1-(trace g.val).re/2))/r^2=(2-(trace g.val).re)/r^2
  ring

/-- The existing exact multiplicative identification is a topological
isomorphism, since both types are nested subtypes of the same matrix space. -/
def gaugeEquiv : SU2 ≃* E where
  toFun := toE
  invFun := ofE
  left_inv := of_to
  right_inv := fun _=>rfl
  map_mul' := toE.map_mul

lemma gaugeEquiv_cont : Continuous gaugeEquiv := by
  exact (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma gaugeEquiv_symm_cont : Continuous gaugeEquiv.symm :=
  (SU.fund_cont).subtype_mk _

lemma gaugeEquiv_haar : MeasurePreserving gaugeEquiv haar SU.group.probHaar := by
  haveI : IsHaarMeasure (haar.map gaugeEquiv) :=
    gaugeEquiv.isHaarMeasure_map haar gaugeEquiv_cont gaugeEquiv_symm_cont
  haveI : IsProbabilityMeasure (haar.map gaugeEquiv) :=
    Measure.isProbabilityMeasure_map gaugeEquiv_cont.measurable.aemeasurable
  exact ⟨gaugeEquiv_cont.measurable,
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

lemma gaugeField_toE_haar (N : ℕ+) :
    MeasurePreserving (fun (U : GaugeField N) e=>toE (U e))
      (gaugeMeasure N) (YM.Wilson.prior SU.group N) := by
  have hm : Measurable (fun (U : GaugeField N) e=>toE (U e)) :=
    measurable_pi_lambda _ fun e=>gaugeEquiv_cont.measurable.comp (measurable_pi_apply e)
  refine ⟨hm,?_⟩
  unfold gaugeMeasure YM.Wilson.prior
  haveI (i : Lattice N × Fin 4) : SigmaFinite (haar.map gaugeEquiv) := by
    rw [gaugeEquiv_haar.map_eq]
    infer_instance
  rw [Measure.pi_map_pi (fun i=>gaugeEquiv_cont.measurable.aemeasurable)]
  simp only [gaugeEquiv_haar.map_eq]

/-- The physical plaquette labels are exactly the native unoriented
positively ordered faces, with no multiplicity. -/
def targetFaceEmbedding (N : ℕ+) :
    YM.Lattice.Face (YM.Lattice.Per N) ↪ Lattice N × Fin 4 × Fin 4 where
  toFun p := (p.1,p.2.val.1,p.2.val.2)
  inj' := by
    rintro ⟨x,⟨⟨i,j⟩,h⟩⟩ ⟨x',⟨⟨i',j'⟩,h'⟩⟩ e
    change (x,i,j)=(x',i',j') at e
    simp_all

lemma wilsonWeight_faces (N : ℕ+) (β r : ℝ) (U : GaugeField N) :
    wilsonWeight β (physicalCutoff r) U =
    ∏ p : YM.Lattice.Face (YM.Lattice.Per N),
      Real.exp (β/2*(trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re) *
        physicalCutoff r (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  classical
  unfold wilsonWeight
  rw [←Finset.prod_filter]
  have he : (Finset.univ.map (targetFaceEmbedding N)) =
    Finset.univ.filter (fun p : Lattice N × Fin 4 × Fin 4 => p.2.1<p.2.2) := by
    ext p
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨q,rfl⟩
      exact q.2.property
    · intro h
      exact ⟨⟨p.1,⟨(p.2.1,p.2.2),h⟩⟩,rfl⟩
  rw [←he,Finset.prod_map]
  rfl

/-- The source normalization factor is exactly exp(-β times face count),
not one. It cancels only in an actual normalized ratio. -/
lemma native_wilson_factor (N : ℕ+) (β r : ℝ) (U : GaugeField N) :
    YM.Wilson.bare β (fun e=>toE (U e)) *
      (∏ p : YM.Lattice.Face (YM.Lattice.Per N),traceCollar cutoffPlateau r
        (YM.Lattice.faceValue (fun e=>toE (U e)) p)) =
      Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per N)):ℝ)) *
        wilsonWeight β (physicalCutoff r) U := by
  classical
  rw [wilsonWeight_faces]
  unfold YM.Wilson.bare YM.Wilson.energy
  rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
  have hface (p : YM.Lattice.Face (YM.Lattice.Per N)) :
      YM.Lattice.faceValue (fun e=>toE (U e)) p =
        toE (plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold YM.Lattice.faceValue
    exact around_to U p.1 p.2.val.1 p.2.val.2
  have he : ∀ p : YM.Lattice.Face (YM.Lattice.Per N),
    Real.exp (-β*SU.group.price (YM.Lattice.faceValue (fun e=>toE (U e)) p)) *
      traceCollar cutoffPlateau r (YM.Lattice.faceValue (fun e=>toE (U e)) p) =
    Real.exp (-β) * (Real.exp (β/2*(trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re) *
      physicalCutoff r (plaquette U p.1 p.2.val.1 p.2.val.2)) := by
    intro p
    rw [hface,physicalCutoff_toE,←mul_assoc,←Real.exp_add]
    congr 1
    change _ = -β + β/2*(trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re
    unfold YM.Gauge.price
    change -β*(1-(trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re/2)=_
    ring
  simp_rw [he,Finset.prod_mul_distrib]
  rw [Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul]
  congr 2
  ring

end Paper
