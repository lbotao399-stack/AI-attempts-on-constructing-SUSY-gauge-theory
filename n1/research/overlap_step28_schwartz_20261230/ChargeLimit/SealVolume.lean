import ChargeLimit.SealPack

/-! Repacking into link triples is exactly Lebesgue measure preserving, including normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

theorem volume_pack (N : ℕ+) : MeasurePreserving (arrange N) volume volume := by
  let μ := Measure.map (arrange N) volume
  let ν := (volume : Measure (FreeHessian.U N))
  haveI : μ.IsAddHaarMeasure := (arrange N).isAddHaarMeasure_map volume
  haveI : ν.IsAddHaarMeasure := by
    haveI : Measure.IsAddHaarMeasure (volume : Measure Tree.Vec) :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
    exact Measure.pi.isAddHaarMeasure (fun _ : Free N => (volume : Measure Tree.Vec))
  have hm := (arrange N).continuous.measurable
  have ha : μ (closedBall 0 (1/2)) = 1 := by
    unfold μ
    rw [Measure.map_apply hm measurableSet_closedBall,pack_back]
    exact unit_box real_box
  have hb : ν (closedBall 0 (1/2)) = 1 :=
    unit_box (J:=Free N) (unit_box (J:=Fin 3) real_box)
  have he := Measure.isAddLeftInvariant_eq_smul μ ν
  have hh := congrArg (fun m : Measure (FreeHessian.U N) => m (closedBall 0 (1/2))) he
  change μ (closedBall 0 (1/2)) = (μ.addHaarScalarFactor ν • ν) (closedBall 0 (1/2)) at hh
  rw [ha,Measure.smul_apply,hb] at hh
  have ht : μ.addHaarScalarFactor ν = 1 := by
    simpa using hh.symm
  exact ⟨hm,he.trans (by rw [ht,one_smul])⟩

lemma pack_integral (r : ℝ) (g : FreeHessian.U N → ℝ) :
    (∫ u in closedBall (0:Flat N) r, g (pack N u)) = ∫ u in closedBall 0 r, g u := by
  have he := (volume_pack N).setIntegral_preimage_emb
    (arrange N).toHomeomorph.measurableEmbedding g (closedBall 0 r)
  rw [pack_back] at he
  exact he

end ChargeLimit.BoxLaw
