import LocalBounds.Axial

/-!
# The unfiltered two-point spectral measure

The axial measures are recovered from local real tests on the vacuum.
Only finite spectral windows are used. Measurability of the norm
squares below is joint in the group and momentum variables even when
no action is specified on the Hilbert multiplicity space.
-/
noncomputable section
open Filter Topology MeasureTheory Set Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose
open Continuum (Fields Sector Motion Generators Currents hookTests Packet)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 165000
variable {H X Z Y Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four} {E : ℝ}
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ}

private theorem measurable_switch {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {i : α → ℕ} (hi : Measurable i) {f : ℕ → α → β} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (i x) x) := by
  intro A ha
  have h : (fun x => f (i x) x) ⁻¹' A = ⋃ n : ℕ, i ⁻¹' {n} ∩ (f n) ⁻¹' A := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton n)).inter (hf n ha)

theorem Compose.quad_measurable (C : Currents φ) (W : H →L[ℂ] Lp Y 2 μ)
    (hk : Measurable k) {A : Type*} [MeasurableSpace A]
    {j : A → Z} (hj : Measurable j) {v : A → D2.V} (hv : Measurable v) :
    Measurable (fun x => D2.quad (axialAmp C W k (j x)) (v x)) := by
  let f (n : ℕ) (x : A) := ∑ i : Fin 4, v x i • W (axialColumn C i (level n)) (j x)
  have h (n : ℕ) : StronglyMeasurable (f n) := by
    refine Finset.stronglyMeasurable_sum _ ?_
    intro i _
    exact ((measurable_pi_apply i).comp hv).stronglyMeasurable.smul
      ((Lp.stronglyMeasurable _).comp_measurable hj)
  simp only [D2.quad,axialAmp,tangent_apply,packetValue]
  exact measurable_switch (i := fun x => bandLabel (k (j x)))
    (f := fun n x => ‖f n x‖^2) ((hk.comp hj).fst.nat_ceil)
    (fun n => (h n).norm.measurable.pow_const _)

def Compose.axialTest (C : Currents φ) (f : Hook.S) : D2.V →L[ℝ] H :=
  tangent (fun i => Hook.sg i • ((C.J i f).act s.Ω:H))

private theorem projected_limit (C : Currents φ) (i : Fin 4) (a : Packet)
    (he : 0 < E) (P : D2.Op H) (h : ∀ x, P (s.P E x) = P x) :
    Tendsto (fun n => P (Hook.sg i • ((C.J i (a.probe hookTests n)).act s.Ω:H)))
      atTop (𝓝 (P (axialColumn C i E))) := by
  have r := ((φ.represents (C.realJ i)).smul (Hook.sg i)).point_limit a he
  have hΩ : s.cut.core he.le s.Ω = s.Ω := Subtype.ext (s.fix he.le)
  let L := P.comp (ContinuousLinearMap.apply ℂ H (s.Ω:H))
  refine ((L.continuous.tendsto _).comp r).congr' (Eventually.of_forall fun n => ?_)
  let B := Hook.sg i • C.J i (a.probe hookTests n)
  change P (s.P E (B.act (s.cut.core he.le s.Ω):H)) = _
  rw [h,hΩ]
  rfl

theorem Compose.axial_limit (C : Currents φ) (a : Packet) (v : D2.V)
    (he : 0 < E) (cut : s.P E = S.P E)
    {K : Set Four} (hk : MeasurableSet K) (le : K ⊆ low E) :
    Tendsto (fun n => S.proj K (axialTest C (a.probe hookTests n) v))
      atTop (𝓝 (S.proj K (axialVector C E v))) := by
  have h (x : H) : S.proj K (s.P E x) = S.proj K x := by
    rw [cut]
    exact S.nested hk (measurableSet_le measurable_fst measurable_const) le x
  let P := (S.proj K).restrictScalars ℝ
  change Tendsto (fun n => P (axialTest C (a.probe hookTests n) v))
    atTop (𝓝 (P (axialVector C E v)))
  simp only [axialTest,axialVector,tangent_apply,map_sum,map_smul]
  apply tendsto_finset_sum
  intro i _
  refine ((projected_limit C i a he _ h).const_smul (v i)).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (fun z : H => v i • z) (map_smul P (Hook.sg i) _)

/-- Covariance on compact tests implies covariance of the unfiltered
column after restricting both windows to a common energy roof. -/
theorem Compose.axial_transform (C : Currents φ) (a b : Packet) (u v : D2.V)
    (T : H ≃ₗᵢ[ℂ] H)
    (fields : ∀ n, T (axialTest C (a.probe hookTests n) u) = axialTest C (b.probe hookTests n) v)
    (he : 0 < E) (cut : s.P E = S.P E)
    {K L : Set Four} (hk : MeasurableSet K) (hl : MeasurableSet L)
    (ek : K ⊆ low E) (el : L ⊆ low E)
    (cov : ∀ x, T (S.proj K x) = S.proj L (T x)) :
    T (S.proj K (axialVector C E u)) = S.proj L (axialVector C E v) := by
  refine tendsto_nhds_unique (((T.continuous.tendsto _).comp
    (axial_limit C a u he cut hk ek)).congr' ?_) (axial_limit C b v he cut hl el)
  filter_upwards with n
  simp only [Function.comp_apply,cov,fields]

#print axioms XuGap.Compose.quad_measurable
#print axioms XuGap.Compose.axial_limit
#print axioms XuGap.Compose.axial_transform
end XuGap
