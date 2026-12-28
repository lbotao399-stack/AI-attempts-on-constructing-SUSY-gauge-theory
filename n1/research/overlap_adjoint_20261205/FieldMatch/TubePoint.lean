import TubeTransport

/-! # Exact covariance on compact spectral test vectors before removing the field cutoff -/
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



variable {g : G} {v w : V} {a b a' b' : ℝ}

theorem tube_point (C : MultipletChart Z₀ F) (v : V) (e : ℝ) (x y : H) :
    ⟪x,C.full v e y⟫_ℂ =
      C.point v ((J.input e).includeBand x) ((J.input e).includeBand y) := by
  rw [C.split,ContinuousLinearMap.add_apply,inner_add_right]
  change ⟪x,physicalPoint (Z₀.fields.form (C.label false v)) e 0 y⟫_ℂ +
    ⟪x,physicalPoint (Z₀.fields.form (C.label true v)) e 0 y⟫_ℂ = _
  rw [physicalPoint_element,physicalPoint_element]
  rfl

theorem tube_point_match (hv : C.contravariant g v w) (hx : J.cut a x = x)
    (hy : J.cut b y = y) (hx' : J.cut a' ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (hy' : J.cut b' ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y) :
    ∀ᶠ e in atTop, ⟪x,C.full v e y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,C.full w e ((Z₀.action.motion g).W y)⟫_ℂ := by
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop a',
    eventually_ge_atTop b'] with e ha hb ha' hb'
  rw [tube_point,tube_point,hv]
  congr 1
  · apply Subtype.ext
    change (Z₀.action.motion g).W (J.cut e x) = J.cut e ((Z₀.action.motion g).W x)
    rw [tube_band_up hx ha,tube_band_up hx' ha']
  apply Subtype.ext
  change (Z₀.action.motion g).W (J.cut e y) = J.cut e ((Z₀.action.motion g).W y)
  rw [tube_band_up hy hb,tube_band_up hy' hb']

theorem tube_compressed_match {f f' h h' : FourMomentum → ℂ}
    (hv : C.contravariant g v w) (hx : J.cut a x = x) (hy : J.cut b y = y)
    (hx' : J.cut a' ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (hy' : J.cut b' ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y)
    (hf : BoundedSymbol f) (hf' : BoundedSymbol f')
    (hh : BoundedSymbol h) (hh' : BoundedSymbol h')
    (ef : ∀ p ∈ tubeCone, p.1 ≤ a → (Z₀.action.momentum g p).1 ≤ a' →
      f p = f' (Z₀.action.momentum g p))
    (eh : ∀ p ∈ tubeCone, p.1 ≤ b → (Z₀.action.momentum g p).1 ≤ b' →
      h p = h' (Z₀.action.momentum g p)) :
    ∀ᶠ e in atTop, ⟪x,(J.read f * C.full v e * J.read h) y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,
        (J.read f' * C.full w e * J.read h') ((Z₀.action.motion g).W y)⟫_ℂ := by
  have l := tube_transport hf.conjugate hf'.conjugate hx hx'
    (fun p hp ha ha' => congrArg star (ef p hp ha ha'))
  have r := tube_transport hh hh' hy hy' eh
  have hl := tube_read_fixed hf'.conjugate hx'
  have hr := tube_read_fixed hh' hy'
  rw [l] at hl
  rw [r] at hr
  filter_upwards [tube_point_match hv (tube_read_fixed hf.conjugate hx) (tube_read_fixed hh hy)
    hl hr] with e he
  simp only [ContinuousLinearMap.mul_apply,tube_inner_star J hf,tube_inner_star J hf',l,r]
  exact he

omit [CompleteSpace H] in
theorem tube_pass {s t : ℝ → Op H} {u v : Op H} {x' y' : H}
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v))
    (h : ∀ᶠ e in atTop, ⟪x,s e y⟫_ℂ = ⟪x',t e y'⟫_ℂ) : ⟪x,u y⟫_ℂ = ⟪x',v y'⟫_ℂ := by
  have p : Tendsto (fun e => ⟪x,s e y⟫_ℂ) atTop (𝓝 ⟪x,u y⟫_ℂ) :=
    (tendsto_const_nhds.inner (𝕜 := ℂ) (((ContinuousLinearMap.apply ℂ H y).continuous.tendsto u).comp hs))
  have q : Tendsto (fun e => ⟪x',t e y'⟫_ℂ) atTop (𝓝 ⟪x',v y'⟫_ℂ) :=
    (tendsto_const_nhds.inner (𝕜 := ℂ) (((ContinuousLinearMap.apply ℂ H y').continuous.tendsto v).comp ht))
  exact tendsto_nhds_unique (p.congr' h) q

#print axioms XuGap.EnergyUnits.tube_point
#print axioms XuGap.EnergyUnits.tube_point_match
#print axioms XuGap.EnergyUnits.tube_compressed_match
#print axioms XuGap.EnergyUnits.tube_pass

end EnergyUnits
end XuGap
