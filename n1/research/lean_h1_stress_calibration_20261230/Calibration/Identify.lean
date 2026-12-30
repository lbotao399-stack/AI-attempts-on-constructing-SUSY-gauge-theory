import Calibration.Readings
import Calibration.Difference

/-! Identification at fixed scale from limiting scalar coordinates, and exact collapse when every limiting slope vanishes. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {K : TensorBasis V} {z : ℕ → Momentum}

include P in
theorem value_affine (l : ℝ) (i : Test K) (m : ℕ) (u : H) :
    value C K z l⁻¹ i m u = (l:ℂ) * sensitivity C K z i m u + value C K z 0 i m u := by
  refine tendsto_nhds_unique (coord_limit P _ i m u) (?_ :
    Tendsto (coord C K z l⁻¹ i m u) atTop _)
  refine (((sensitivity_limit (z:=z) P i m u).const_mul (l : ℂ)).add
    (coord_limit P 0 i m u)).congr ?_
  intro n
  exact (coord_affine l i m u n).symm

include P in
theorem null_columns (hz : DenseRange z)
    (h : ∀ i m u, sensitivity C K z i m u = 0) (i : Test K)
    {n : ℕ} (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    observedColumn C K z 1 i n = observedColumn C K z 0 i n := by
  apply same_columns P hz 1 0 _ _ _ (localSample_compact _ n) (sample_support _ n) hn
    (cleared hn)
  intro d m u
  have q := sensitivity_limit (z:=z) P (K:=K) (i.1,i.2.1,i.2.2.1,d) m u
  rw [h] at q
  exact q

include P in
theorem null_scale (hz : DenseRange z) (h : ∀ i m u, sensitivity C K z i m u = 0)
    (i : Test K) (l : ℝ) {n : ℕ} (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    observedColumn C K z l⁻¹ i n = observedColumn C K z 0 i n := by
  have e := null_columns P hz h i hn
  unfold observedColumn at *
  rw [sample_affine,e,sub_self,smul_zero,zero_add]

include P in
theorem identified (hz : DenseRange z) {κ : ℝ} (h : ∀ i m u, value C K z κ i m u = 0)
    (i : Test K) {n : ℕ} (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    observedColumn C K z κ i n = 0 := by
  let v := observedColumn C K z κ i n
  have hc (m : ℕ) : J.cut m v = 0 := by
    apply ext_inner_left ℂ
    intro u
    have ha : readsAt C (fzStress F κ) z (C.label i.1 (K.basis i.2.1)) i.2.2.1
        ⟨J.cut m u,J.cut_smooth m u⟩ Z.fields.vacuum := by
      intro d ε hε N
      have q := coord_limit (z:=z) P κ (K:=K) (i.1,i.2.1,i.2.2.1,d) m u
      rw [h] at q
      obtain ⟨r,hr,hq⟩ := ((eventually_ge_atTop N).and
        (q.norm.eventually (gt_mem_nhds (by rwa [norm_zero])))).exists
      refine ⟨r,hr,?_⟩
      dsimp only
      rw [cut_read]
      exact hq
    have q := recover_read P (fun x y t => fz_even F κ t x y) (normalized_conservation κ)
      hz ha (localSample_compact _ n) (sample_support _ n) hn (cleared hn)
    rw [cut_read] at q
    rw [inner_zero_right]
    exact q
  exact tendsto_nhds_unique (J.cut_tendsto v)
    (tendsto_const_nhds.congr (fun m => (hc m).symm))

#print axioms XuGap.Calibration.value_affine
#print axioms XuGap.Calibration.null_columns
#print axioms XuGap.Calibration.null_scale
#print axioms XuGap.Calibration.identified

end XuGap.Calibration
