import LocalBounds.ChargePacket
import LocalBounds.BarePair

/-!
# Chiral scalar descent on every physical energy band

The normalization offset is killed by the translation derivation.
The dotted supercharge acts by an anticommutator on the odd sample.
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


open Displace.Terms

theorem Compose.scalar_first (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (v : ℂ) (f : hookTests.compact) (hz : det z (perp z) = 1)
    {A B : Ops D} (hs : A.act = scalarTest M encode v f)
    (ha : B.act = nullField (M.fz (encode f)) z) :
    translationAction (generatorField g (direction z)) A =
      rotatedAction (dottedField q z) true B := by
  have h := null_first (M.fz (encode f)) hz
  rw [spin_charge,← null_action] at h
  rw [← dotted_act q,← generator_act q] at h
  apply Subtype.ext
  change translationAction (generatorField g (direction z)).act A.act =
    rotatedAction (dottedField q z).act true B.act
  rw [ha,hs,scalarTest,map_sub,map_smul,translationAction_one,smul_zero,sub_zero,h]

theorem Compose.bar_sum (q : Charges g F.grade) (he : 0 ≤ e)
    (i : Fin 2) (A : Ops D) :
    let Q := q.physical.cutBar q.cut he i
    cutWord s he ((q.Q i).dagger * A + A * (q.Q i).dagger) =
      Q * cutWord s he A + cutWord s he A * Q := by
  have b := bar_bracket q he i A
  have h : cutWord s he (A * (q.Q i).dagger) =
      cutWord s he A * q.physical.cutBar q.cut he i := by
    ext v
    have fix : s.cut.core he (q.physical.cutBar q.cut he i v) =
        (q.Q i).dagger.act (s.cut.core he v) :=
      Subtype.ext (q.physical.preserve q.cut he (q.cut.core_fixed he v) i).2
    change s.P e (A.act ((q.Q i).dagger.act (s.cut.core he v)) : H) =
      s.P e (A.act (s.cut.core he (q.physical.cutBar q.cut he i v)) : H)
    rw [fix]
  rw [map_sub (cutWord s he) ((q.Q i).dagger * A) (A * (q.Q i).dagger),h] at b
  dsimp only
  rw [map_add (cutWord s he) ((q.Q i).dagger * A) (A * (q.Q i).dagger),h,sub_left_inj.mp b]

def Compose.dottedSum (q : Charges g F.grade) (he : 0 ≤ e) (z : Z) (A : Op H) : Op H :=
  ∑ i, dottedWeights z i • (q.physical.cutBar q.cut he i * A + A * q.physical.cutBar q.cut he i)

theorem Compose.sum_cont (q : Charges g F.grade) (he : 0 ≤ e) (z : Z) :
    Continuous (dottedSum q he z) := by
  unfold dottedSum
  fun_prop

theorem Compose.sum_charge (q : Charges g F.grade) (he : 0 ≤ e) (z : Z) (A : Ops D) :
    cutWord s he (rotatedAction (dottedField q z) true A) =
      dottedSum q he z (cutWord s he A) := by
  rw [rotatedAction,LinearMap.smul_apply,dottedField,gradedAction_odd,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,map_smul,smul_smul,mul_comm descentPhase,
    bar_sum q he]
  rfl

theorem Compose.scalar_band (loc : F.Local g q.positive hookTests)
    (p : Packet) (he : 0 < e) (hz : det z (perp z) = 1) {i j : Λ}
    (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    (ha : ∀ f, (F.read g q.positive hookTests j f).act = nullField (M.fz (encode f)) z) :
    partialSum g he.le (rayWeights z) ((F.point i).block e) =
      dottedSum q he.le z ((F.point j).block e) := by
  have h := ((bareP g he.le z).continuous.tendsto _).comp (packet_label (q := q) loc p he i)
  have k := ((sum_cont q he.le z).tendsto _).comp (packet_label (q := q) loc p he j)
  refine tendsto_nhds_unique h (k.congr' (Eventually.of_forall fun n => ?_))
  let f : hookTests.compact := ⟨_,p.valid hookTests n⟩
  simp only [Function.comp_apply,cutAt,dif_pos he]
  rw [← sum_charge,← bare_translation g he,scalar_first M encode v f hz (hs f) (ha f)]

#print axioms XuGap.Compose.scalar_first
#print axioms XuGap.Compose.bar_sum
#print axioms XuGap.Compose.sum_cont
#print axioms XuGap.Compose.sum_charge
#print axioms XuGap.Compose.scalar_band
end XuGap
