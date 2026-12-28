import TubeIntertwining

/-! # Lorentz covariance of the norm limit without differentiating spectral projections -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable {g : G} {v w v' w' : V} {z z' : Tube}

omit [CompleteSpace H] in
theorem tube_extend (J : JointSpectrum H) {f h : H → ℂ} (hf : Continuous f)
    (hh : Continuous h) (eq : ∀ a x, J.cut a x = x → f x = h x) (x : H) : f x = h x := by
  exact tendsto_nhds_unique (((hf.tendsto _).comp (J.cut_tendsto x)).congr'
    (Eventually.of_forall fun n : ℕ => eq n _ ((J.cut_band n).idem x)))
    ((hh.tendsto _).comp (J.cut_tendsto x))

theorem tube_left_covariance (hv : C.contravariant g v v')
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hx : J.cut d x = x) (hx' : J.cut e ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (y : H) :
    ⟪x,tubeLeft C v d z y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,tubeLeft C v' e z' ((Z₀.action.motion g).W y)⟫_ℂ :=
  tube_extend J (f := fun y => ⟪x,tubeLeft C v d z y⟫_ℂ)
    (h := fun y => ⟪(Z₀.action.motion g).W x,
      tubeLeft C v' e z' ((Z₀.action.motion g).W y)⟫_ℂ)
    (by fun_prop) (by fun_prop) (fun _ _ hy => tube_left_test hv hz hz' h hx hx' hy) y

theorem tube_right_covariance (hv : C.contravariant g v v')
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hy : J.cut d y = y) (hy' : J.cut e ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y) :
    (Z₀.action.motion g).W (tubeRight C v d z y) =
      tubeRight C v' e z' ((Z₀.action.motion g).W y) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨x,rfl⟩ := (Z₀.action.motion g).W.surjective u
  rw [(Z₀.action.motion g).W.inner_map_map]
  exact tube_extend J (f := fun t => ⟪t,tubeRight C v d z y⟫_ℂ)
    (h := fun t => ⟪(Z₀.action.motion g).W t,
      tubeRight C v' e z' ((Z₀.action.motion g).W y)⟫_ℂ)
    (by fun_prop) (by fun_prop) (fun _ _ hx => tube_right_test hv hz hz' h hy hy' hx) x

theorem tube_cross_covariance (hv : C.contravariant g v v') (hw : C.contravariant g w w')
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hx : J.cut d x = x) (hx' : J.cut e ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (hy : J.cut d y = y) (hy' : J.cut e ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y) :
    ⟪x,tubeCross C v w d z y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,tubeCross C v' w' e z' ((Z₀.action.motion g).W y)⟫_ℂ := by
  simp only [tubeCross,ContinuousLinearMap.mul_apply]
  rw [tube_left_covariance hv hz hz' h hx hx',tube_right_covariance hw hz hz' h hy hy']

theorem tube_mixed_covariance (hv : C.contravariant g v v') (hw : C.contravariant g w w')
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hx : J.cut d x = x) (hx' : J.cut e ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (hy : J.cut d y = y) (hy' : J.cut e ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y) :
    ⟪x,tubeMixed C v w d z y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,tubeMixed C v' w' e z' ((Z₀.action.motion g).W y)⟫_ℂ := by
  simp only [tubeMixed,ContinuousLinearMap.add_apply,inner_add_right]
  rw [tube_cross_covariance hv hw hz hz' h hx hx' hy hy',
    tube_cross_covariance hw hv hz hz' h hx hx' hy hy']

#print axioms XuGap.EnergyUnits.tube_extend
#print axioms XuGap.EnergyUnits.tube_left_covariance
#print axioms XuGap.EnergyUnits.tube_right_covariance
#print axioms XuGap.EnergyUnits.tube_cross_covariance
#print axioms XuGap.EnergyUnits.tube_mixed_covariance

end EnergyUnits
end XuGap
