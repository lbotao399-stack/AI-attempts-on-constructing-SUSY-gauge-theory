import SelectedSector.ChargeFloor
import SelectedSector.ChargeGraph

/-! Every single nonzero Hermitian supercharge detects the same
vacuum line, including on its maximal domain. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)
variable (hd : 0 < d) (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    {u : WeylPair} (hu : u ≠ 0)

include hd hm hu in
theorem core_kernel (v : S.resolution.smooth) (hv : Z.coreQ u v + Z.coreBar u v = 0) :
    S.cut 0 v = v := by
  have h := charge_floor Z hm hu v
  rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  by_contra hn
  have hp := spinRay_pos hu
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  exact (not_lt_of_ge h) (by positivity)

theorem vacuum_charge (u : WeylPair) :
    (hermitian Z u).act Z.fields.vacuum = 0 := by
  simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,(Z.vacuum_susy _).1,(Z.vacuum_susy _).2,
    smul_zero,zero_add]

include hd hm hu in
theorem charge_kernel (x : H) :
    ((hermitian Z u).closure S.resolution.dense).Rel x 0 ↔
      x ∈ Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) := by
  constructor
  · intro h
    have h₁ (n : ℕ) : S.cut n x = S.cut 0 x := by
      have he := Nat.cast_nonneg (α:=ℝ) n
      have hy := graph_cut Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u) h he
      rw [map_zero] at hy
      have hf := core_kernel Z hd hm hu (Z.energy.core he x) (Subtype.ext hy)
      change S.cut 0 (S.cut n x) = S.cut n x at hf
      rw [←ContinuousLinearMap.mul_apply,S.nested he] at hf
      exact hf.symm
    have hx := tendsto_nhds_unique (S.cut_tendsto x)
      ((tendsto_const_nhds (x:=S.cut 0 x)).congr' (Eventually.of_forall fun n => (h₁ n).symm))
    rw [hx,S.vacuum_projection Z.fields.vacuum Z.fields.normalized Z.ground Z.unique]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  have ha := (hermitian Z u).closure_act S.resolution.dense (c • Z.fields.vacuum)
  rwa [map_smul,vacuum_charge,smul_zero,Submodule.coe_zero,Submodule.coe_smul] at ha

#print axioms XuGap.SelectedSector.core_kernel
#print axioms XuGap.SelectedSector.vacuum_charge
#print axioms XuGap.SelectedSector.charge_kernel
end XuGap.SelectedSector
