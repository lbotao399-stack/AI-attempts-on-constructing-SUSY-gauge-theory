import PlaneTransfer

/-! # Even half evolutions and weighted insertions for the physical integral -/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (u : ℝ)

private theorem continuous_dg {n : Type*} [LinearOrder n] [Fintype n] :
    Continuous (dg (n:=n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).smul continuous_const

def halfLayer : CBox (GaugeField (N*2)) (Component N) :=
  let P := cutM (timeSide N)
  BoundedContinuousFunction.mkOfCompact ⟨fun X =>
    (u/2) • dg (P * hermitianWilson cut (fermionLinks X) * P),
    (continuous_const (y:=u/2)).smul (continuous_dg.comp (((continuous_const (y:=P)).mul
      ((hermitian_continuous cut).comp links_continuous)).mul (continuous_const (y:=P))))⟩

theorem halfLayer_sector : Hut (timeSide N) false (halfLayer cut u) := by
  intro X
  let P := cutM (timeSide N)
  have he : P*P=P := (cutM_idp _).1
  change Sector _ false ((u/2) • dg (P * hermitianWilson cut (fermionLinks X) * P))
  rw [← Complex.coe_smul]
  apply Sector.scale
  apply pair_charge
  change P * (P * _ * P) * P = _
  rw [← mul_assoc P _ P,← mul_assoc P P,he,mul_assoc,he]

def seedLayer (N : ℕ+) : CBox (GaugeField (N*2)) (Component N) :=
  let P := cutM (timeSide N)
  BoundedContinuousFunction.const _ (seedR (referenceSet N) (P * physicalJ N * P))

theorem seedLayer_sector : Hut (timeSide N) false (seedLayer N) :=
  fun _ => seed_sector _ _ _

theorem sideWeight_continuous (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (G : GaugeField (N*2)) : Continuous (sideWeight β c G) := by
  apply continuous_finsetProd
  intro p _
  unfold faceWeight
  split_ifs
  · have q := (plaquette_continuous (M:=N*2) p.1 p.2.1 p.2.2).comp
      ((splice_continuous G).comp (continuous_id.prodMk continuous_id))
    refine (Real.continuous_exp.comp (continuous_const.mul ?_)).mul (hc.continuous.comp q)
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp q))
  · exact continuous_const

theorem thermal_seat_continuous (O : GaugeField (N*2) → Grassmann N)
    (hO : Continuous (fun U => rawSource (physicalJ N) (physicalJ_skew N) (O U))) :
    Continuous fun U => thermalReading cut U u (O U) := by
  simp_rw [thermal_seat]
  refine Continuous.matrix_elem (Continuous.mul (hO.mul ?_) continuous_const) _ _
  letI : NormedAlgebra ℚ (FC (Component N)) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp ((continuous_const (y:=u/2)).smul
    (continuous_dg.comp ((hermitian_continuous cut).comp links_continuous)))

theorem cloud_seat (hN : Even N.val) (G X Y : GaugeField (N*2))
    {b : Bool} (F : CBox (GaugeField (N*2)) (Component N)) (x : Grassmann N)
    (hF : rawSource (physicalJ N) (physicalJ_skew N) x =
      chord b • (theta (reflectionUnit cut) (F Y) * F X))
    (C : CSeat (GaugeField (N*2)) (Component N))
    (hC : let P := cutM (timeSide N)
          let Q := cutM (timeSide N)ᶜ
          let H := hermitianWilson cut (fermionLinks (splice G X Y))
          C (X,Y) = dg (Q*H*P) + dg (star (Q*H*P))) :
    thermalReading cut (splice G X Y) u x =
      ((tile (reflectionUnit cut) b F *
        exp (YM.CF.Reflect.opposite (reflectionUnit cut) (halfLayer cut u) + direct (halfLayer cut u) +
          (u/2) • C) *
        exp (YM.CF.Reflect.opposite (reflectionUnit cut) (seedLayer N) + direct (seedLayer N)))
        (X,Y)) (referenceSet N) (referenceSet N) := by
  rw [thermal_seat,cloud_transfer_apply,hF,physical_generator cut hN G X Y,
      physical_seed_split cut hN,smul_add,smul_add]
  dsimp only at hC
  rw [BoundedContinuousFunction.smul_apply,hC]
  simp only [halfLayer, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    theta_rsmul]
  rfl

end
end Paper.Reflection
