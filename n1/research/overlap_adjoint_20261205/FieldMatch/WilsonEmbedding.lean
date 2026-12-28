import WilsonReading
import CrossEstimate

/-!
# Recover all local fields below unit energy and each fixed field on every band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)

variable (C : MultipletChart Z₀ F) (b : ℕ)

def liftableFields : Submodule ℂ V where
  carrier := {u | ∃ T : Oph, ∀ d, 0 < d → weightedCut J (b+1) d T = C.full u d}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro u v ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨A+B,fun d hd => by rw [map_add,map_add,hA d hd,hB d hd,Pi.add_apply]⟩
  smul_mem' := by
    rintro z u ⟨A,hA⟩
    exact ⟨z • A,fun d hd => by rw [map_smul,map_smul,hA d hd,Pi.smul_apply]⟩

theorem eventually_liftable (u : V) :
    ∀ᶠ b : ℕ in atTop, u ∈ liftableFields C b := by
  have hc : heatCompatible J (fun _ => C.full u) := fun _ _ _ _ _ h => nested_field C u h
  obtain ⟨A,k,ha,h⟩ := polynomial_field C u
  have p (K : ℝ) (hk : 1 ≤ K) : ‖C.full u K‖ ≤ A * 2^k * K^k := by
    have kpos := zero_lt_one.trans_le hk
    rw [mul_assoc,← mul_pow]
    exact (h K kpos.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+K ≤ 2*K) k) ha)
  filter_upwards [wilson_lift _ hc ⟨_,k,by positivity,p⟩] with b hb
  exact ⟨_,hb⟩

theorem wilson_linear_lift :
    ∃ f : (liftableFields C b) →ₗ[ℂ] (Oph),
      ∀ u d, 0 < d → weightedCut J (b+1) d (f u) = C.full u d := by
  have ex (u : liftableFields C b) :
      ∃ T : Oph, ∀ d, 0 < d → weightedCut J (b+1) d T = C.full u d := u.property
  choose f hf using ex
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf⟩
  · intro u v
    apply weighted_cut_unique J (b+1)
    intro d hd
    rw [map_add,hf _ d hd,hf _ d hd,hf _ d hd,Submodule.coe_add,map_add,Pi.add_apply]
  intro z u
  change f (z • u) = z • f u
  apply weighted_cut_unique J (b+1)
  intro d hd
  rw [map_smul,hf _ d hd,hf _ d hd,Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply]

theorem wilson_embedding_exists :
    ∃ f : V →ₗ[ℂ] (Oph), ∀ u d, 0 < d → (d ≤ 1 ∨ u ∈ liftableFields C b) →
      weightedCut J (b+1) d (f u) = C.full u d := by
  let U := liftableFields C b
  obtain ⟨Q,hQ⟩ := U.exists_isCompl
  let p := U.linearProjOfIsCompl Q hQ
  obtain ⟨f,hf⟩ := wilson_linear_lift C b
  let D := heatDamp J (b+1)
  let g : V →ₗ[ℂ] (Oph) := (ContinuousLinearMap.mulLeftRight ℂ _ D D).toLinearMap.comp
    ((LinearMap.proj (R := ℂ) (φ := fun _ : ℝ => Oph) 1).comp C.full)
  let L := (f.comp p) + g.comp (LinearMap.id - U.subtype.comp p)
  refine ⟨L,?_⟩
  intro u d hd hu
  change weightedCut J (b+1) d (f (p u) + g (u - (p u).val)) = _
  rw [map_add,hf _ d hd]
  rcases hu with h|h
  · have e (v : V) : weightedCut J (b+1) d (g v) = C.full v d := by
      obtain ⟨h₁,h₂⟩ := undo_damp J (b+1) hd.le
      change undoBand J (b+1) d * (D * C.full v 1 * D) * undoBand J (b+1) d = _
      rw [← mul_assoc,← mul_assoc,h₁,mul_assoc _ D,h₂,nested_field C v h]
    rw [e,map_sub,Pi.sub_apply]
    abel
  have e : p u = ⟨u,h⟩ := Submodule.linearProjOfIsCompl_apply_left hQ ⟨u,h⟩
  rw [e,sub_self,map_zero,map_zero,add_zero]

def wilsonEmbedding : V →ₗ[ℂ] (Oph) := (wilson_embedding_exists C b).choose

theorem wilson_low (u : V) (hd : 0 < d) (he : d ≤ 1) :
    weightedCut J (b+1) d (wilsonEmbedding C b u) = C.full u d :=
  (wilson_embedding_exists C b).choose_spec u d hd (.inl he)

theorem wilson_high (u : V) : ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d →
    weightedCut J (b+1) d (wilsonEmbedding C b u) = C.full u d := by
  filter_upwards [eventually_liftable C u] with b hb
  exact fun d hd => (wilson_embedding_exists C b).choose_spec u d hd (.inr hb)

#print axioms XuGap.EnergyUnits.eventually_liftable
#print axioms XuGap.EnergyUnits.wilson_linear_lift
#print axioms XuGap.EnergyUnits.wilson_embedding_exists
#print axioms XuGap.EnergyUnits.wilson_low
#print axioms XuGap.EnergyUnits.wilson_high

end EnergyUnits
end XuGap
