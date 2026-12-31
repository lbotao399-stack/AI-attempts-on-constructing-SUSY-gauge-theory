import ThtDense
import HspShift
import AmProject

/-!
# Strong convergence to the invariant projection, including mixtures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : PoincareRep H} {κ : ℝ → Test}

theorem heat : HeatClaim := by
  intro H n i c U κ sp hk v w p
  have h := (closure_zero sp hk (residual p)).add (tendsto_const_nhds (x := w))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : Band.smear U (κ t) w = w := by
    rw [Band.smear_apply]
    simp only [p.1,integral_smul_const]
    have a := SectorMoments.heat_mass hk ht
    unfold SectorMoments.UnitMass at a
    rw [a,one_smul]
  rw [map_sub,e,sub_add_cancel]

theorem mixed {T : Theory} (sp : T.U.SpectrumIn forwardCone) (hk : Recon.IsHeat κ)
    (v : T.H) : Tendsto (fun t => Band.smear T.U (κ t) v) atTop (𝓝 (proj T v : T.H)) :=
  heat sp hk ⟨fixed_proj v,fun _ h => test_proj h v⟩

theorem line : LineClaim := by
  intro H n i c U κ Ω sp hk no fix unique v
  apply heat sp hk
  constructor
  · intro x; rw [map_smul,fix]
  intro u hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (unique u hu)
  have e : ⟪Ω,Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,no]; simp
  rw [inner_smul_left,inner_smul_left,inner_smul_right,e,mul_one]

theorem single {T : Theory} (b : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (unique : VacuumUnique T) (hk : Recon.IsHeat κ) (v : T.H) :
    Tendsto (fun t => Band.smear T.U (κ t) v) atTop
      (𝓝 (⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H))) :=
  line sp hk b.vacuum_norm b.vacuum_trans unique v

#print axioms HeatLimit.heat
#print axioms HeatLimit.mixed
#print axioms HeatLimit.line
#print axioms HeatLimit.single
end HeatLimit
