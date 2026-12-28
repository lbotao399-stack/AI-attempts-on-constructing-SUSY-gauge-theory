import LocalBounds.OddPower
import LocalBounds.CompactFields
import LocalBounds.PacketMatch

/-!
# Passing the anomaly variation through the actual compact tests

The scalar offsets commute with a supercharge on the common domain.
Both terms therefore descend to the same compressed commutator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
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


theorem Compose.packet_action (a : Packet) (he : 0 < e)
    (G : D1.RealSmears M q.cut he.le) (same : G.read = read e)
    (test : ∀ n, G.test n = encode (a.probe hookTests n))
    {u : V} {W : hookTests.compact → Ops D}
    (h : ∀ f, (W f).act = D1.tested M (encode f) u) :
    Tendsto (fun n => cutAt s e (W ⟨_,a.valid hookTests n⟩)) atTop (𝓝 (read e u)) := by
  have k := G.moll.point (G.trans.differentiable (G.read u)).continuous (G.trans.bound (G.read u))
  rw [G.trans.origin,same] at k
  refine k.congr' (Eventually.of_forall fun n => ?_)
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [← same,G.form,test,word_matrix s he,h]
  rfl

theorem Compose.packet_label (loc : F.Local g q.positive hookTests)
    (a : Packet) (he : 0 < e) (i : Λ) :
    Tendsto (fun n => cutAt s e (F.read g q.positive hookTests i ⟨_,a.valid hookTests n⟩))
      atTop (𝓝 ((F.point i).block e)) := by
  rw [← F.original g q.positive hookTests loc i e]
  refine ((F.build g q.positive hookTests loc).point_recovery i a he).congr'
    (Eventually.of_forall fun n => ?_)
  rw [Fields.read_eq _ i (a.valid hookTests n),F.generator,cutAt,dif_pos he]
  rfl

theorem Compose.charge_compress (q : Charges g F.grade) (he : 0 < e) (i : Fin 2)
    (A : Ops D) :
    let U := q.physical.cutQ q.cut he.le i
    cutAt s e (q.Q i * A - A * q.Q i) = U * cutAt s e A - cutAt s e A * U := by
  refine word_bracket he A _ _ ?_ ?_
  · exact fun x => Subtype.ext (q.physical.preserve q.cut he.le (q.cut.core_fixed he.le x) i).1
  · rw [ContinuousLinearMap.star_eq_adjoint,q.physical.cut_adjoint q.cut he.le i]
    exact fun x => Subtype.ext (q.physical.preserve q.cut he.le (q.cut.core_fixed he.le x) i).2

theorem Compose.charge_scalar (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (v : ℂ) (f : hookTests.compact) (i : Fin 2)
    {A : Ops D} (h : A.act = scalarTest M encode v f) :
    ((descentPhase * M.cX) • (q.Q i * A - A * q.Q i)).act =
      D1.tested M (encode f) (M.Q i M.X) := by
  change (descentPhase * M.cX) • ((q.Q i).act * A.act - A.act * (q.Q i).act) = _
  simp only [h,scalarTest,D1.tested,M.hQ,M.hX,Bool.not_false,Bool.not_true,
    if_true,Bool.false_eq_true,if_false,M.common,map_zero,zero_add,
    Superalgebra.undotted,rotatedAction,LinearMap.smul_apply,gradedAction_even,anomaly]
  change _ = descentPhase • ((q.Q i).act * _ - _ * (q.Q i).act)
  simp only [sub_mul,mul_sub,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,smul_sub,smul_smul]
  module

theorem Compose.charge_packet (loc : F.Local g q.positive hookTests)
    (a : Packet) (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (same : G.read = read e) (test : ∀ n, G.test n = encode (a.probe hookTests n))
    {j : Λ} (h : ∀ f, (F.read g q.positive hookTests j f).act = scalarTest M encode v f)
    (i : Fin 2) :
    let U := q.physical.cutQ q.cut he.le i
    read e (M.Q i M.X) = (descentPhase*M.cX) •
      (U * (F.point j).block e - (F.point j).block e * U) := by
  let U := q.physical.cutQ q.cut he.le i
  have ht := packet_label (q := q) loc a he j
  let W (f : hookTests.compact) := (descentPhase*M.cX) •
    (q.Q i * F.read g q.positive hookTests j f - F.read g q.positive hookTests j f * q.Q i)
  have hp := packet_action a he G same test (W := W)
    (fun f => charge_scalar M encode v f i (h f))
  apply tendsto_nhds_unique hp
  refine (((ht.const_mul U).sub (ht.mul_const U)).const_smul (descentPhase*M.cX)).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [W,map_smul,charge_compress q he i,U]

#print axioms XuGap.Compose.packet_action
#print axioms XuGap.Compose.packet_label
#print axioms XuGap.Compose.charge_compress
#print axioms XuGap.Compose.charge_scalar
#print axioms XuGap.Compose.charge_packet
end XuGap
