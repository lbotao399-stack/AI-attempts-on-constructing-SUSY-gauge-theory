import LocalBounds.DegreeGap
/-! The four Cartesian components and all real compactly supported axial tests
use the same unprojected primary field. The weak integral is evaluated only
on finite-cut vectors, so no point value on the full vacuum is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {φ : Fields m hookTests Λ}

theorem Compose.vector_cart (M : PointMultiplet q.physical V τ) (w : Spacetime) :
    vectorCurrent M w = ∑ i : Fin 4, (w i:ℂ) • D1.cart (D1.J M) i := by
  simp [vectorCurrent,D1.jz,D1.mix,firstRow,secondRow,D1.cart,D1.J,Fin.sum_univ_four]
  match_scalars <;> simp <;> ring

theorem Compose.vector_column (C : Currents φ)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {B : D1.Vec → D1.Vec → V} (raw : PhysicalHook.Primaries M C encode B)
    (he : 0 < e) (w : Spacetime) :
    read e (vectorCurrent M w) s.Ω = axialVector C e w := by
  rw [vector_cart,← (same e he).2]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    axialVector,axialColumn,tangent_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [axial_band (he:=he) C a raw (G e he) (test e he) i,ContinuousLinearMap.smul_apply,Complex.coe_smul]

theorem Compose.fixed_translate (m : Motion s) (he : 0 < e)
    {u : D} (hu : s.P e u = (u:H)) (t : Spacetime) :
    s.P e (m.move t u) = (m.move t u : H) := by
  change s.P e (m.U t u) = m.U t u
  exact (DFunLike.congr_fun (ambient_reduce m he.le t).eq (u:H)).trans (congrArg (m.U t) hu)

theorem Compose.read_on_band (φ : Fields m hookTests Λ) (i : Λ)
    {f : Hook.S} (hf : HasCompactSupport (Hook.S.val f))
    (he : 0 < e) {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    Integrable (fun t => (Hook.S.val f t : ℂ) *
      ⟪(m.move t u:H),(φ.point i).block e (m.move t v)⟫_ℂ) ∧
    ⟪(u:H),((φ.read i f).act v:H)⟫_ℂ =
      ∫ t, (Hook.S.val f t : ℂ) * ⟪(m.move t u:H),(φ.point i).block e (m.move t v)⟫_ℂ := by
  have h (t : Spacetime) : s.cut.core he.le (m.move t u) = m.move t u :=
    Subtype.ext (fixed_translate m he hu t)
  have k (t : Spacetime) : s.cut.core he.le (m.move t v) = m.move t v :=
    Subtype.ext (fixed_translate m he hv t)
  have hc : f ∈ hookTests.compact := hf
  simp only [(φ.point i).matrix he,h,k,φ.read_eq i hc]
  exact ⟨φ.integrable i ⟨f,hc⟩ u v,φ.weak i ⟨f,hc⟩ u v⟩

theorem Compose.axial_pair (g : Generators m) (C : Currents φ)
    {f : Hook.S} (hf : HasCompactSupport (Hook.S.val f)) (w : D2.V)
    (he : 0 < e) {u : D} (hu : s.P e u = (u:H)) :
    ⟪(u:H), axialTest C f w⟫_ℂ =
      ∫ t, (Hook.S.val f t : ℂ) * ⟪(m.move t u:H),axialVector C e w⟫_ℂ := by
  have h (i : Fin 4) := read_on_band φ (C.axial i) hf he hu (s.fix he.le)
  have fix (t : Spacetime) : m.move t s.Ω = s.Ω := Subtype.ext (ground_fixed g t)
  simp only [fix] at h
  simp only [axialTest,axialVector,axialColumn,tangent_apply,ContinuousLinearMap.smul_apply,
    inner_sum,← Complex.coe_smul,inner_smul_right,Finset.mul_sum,Currents.J]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h i).2,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  · intro i _
    exact (((h i).1.const_mul (Hook.sg i : ℂ)).const_mul (w i : ℂ)).congr
      (Eventually.of_forall fun t => by dsimp; ring)

#print axioms XuGap.Compose.vector_cart
#print axioms XuGap.Compose.vector_column
#print axioms XuGap.Compose.fixed_translate
#print axioms XuGap.Compose.read_on_band
#print axioms XuGap.Compose.axial_pair
end XuGap
