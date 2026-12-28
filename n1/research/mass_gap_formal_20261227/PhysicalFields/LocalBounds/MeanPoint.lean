import LocalBounds.MeanColumn
import LocalBounds.MeanLocal
import LocalBounds.VacuumMean

/-!
# Elimination of the constant transfer mode on the physical Hilbert space

The cone average acts on actually translated fields. A fixed compact
word is moved on the smooth domain. A bounded adjoint column gives the
extension in the Hilbert norm. Finally each energy band has its own
norm-convergent compact packet, with no uniform column bound over packets.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

open BoostCover (cone shift)

theorem Compose.mean_state (g : Generators m) (he : 0 < e)
    (ha : F.parity a = false) (f : t.compact)
    (hz : ⟪s.Ω,F.smear a f s.Ω⟫_ℂ = 0) (u : H) (w : List (Λ × t.compact)) :
    Tendsto (coneMean (meanColumn m he (F.generator a f) u (F.state w))) atTop (𝓝 0) := by
  let b := (F.word w).dagger.act (s.cut.core he.le u)
  have ht := vacuum_mean g (v := (F.smear a f s.Ω:H)) hz (b:H)
  obtain ⟨R,hR⟩ := far_word g ha f w
  have h : CoreAdjoint (F.word w).dagger.act (F.word w).act := by
    simpa only [Ops.involution] using (F.word w).dagger.pair
  refine ht.congr' ?_
  filter_upwards [BoostCover.eventually_spacelike R] with n hn
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : cone.normed volume x = 0
  · simp only [hx,zero_smul]
  rw [Fields.state,mean_domain]
  apply congrArg (fun c : ℂ => cone.normed volume x • c)
  change _ = ⟪s.cut.core he.le u,m.move (-shift n x)
    (F.smear a f (m.move (shift n x) ((F.word w).act s.Ω)))⟫_ℂ
  rw [hR _ (hn x (subset_tsupport _ hx))]
  exact h (s.cut.core he.le u) (m.move (-shift n x) (F.smear a f s.Ω))

theorem Compose.mean_compact (g : Generators m) (cyclic : F.HilbertCyclic)
    (he : 0 < e) (ha : F.parity a = false) (f : t.compact)
    (hz : ⟪s.Ω,F.smear a f s.Ω⟫_ℂ = 0) :
    coneZero (m.tr e) (s.compress he.le (F.generator a f)) := by
  intro u v
  let A := F.generator a f
  refine (mean_density m he A u _ cyclic ?_ (s.P e v)).congr'
    (Eventually.of_forall fun n => mean_average m he A u v n)
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z h =>
    obtain ⟨w,rfl⟩ := h
    exact mean_state g he ha f hz u w
  | zero =>
    have ht : meanColumn m he A u 0 = fun _ => 0 := by
      funext x
      simp only [meanColumn,map_zero,inner_zero_right]
    refine (tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall fun n => ?_)
    simp only [ht,coneMean,smul_zero,integral_zero]
  | add z w _ _ h k =>
    have ht := h.add k
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [← mean_add (mean_cont ..) (mean_cont ..)]
    apply congrArg (fun r => coneMean r n)
    funext x
    simp only [meanColumn,map_add,inner_add_right]
  | smul c z _ h =>
    have ht := h.const_mul c
    rw [mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [← mean_const]
    apply congrArg (fun r => coneMean r n)
    funext x
    simp only [meanColumn,map_smul,inner_smul_right]

theorem Compose.mean_point (g : Generators m) (cyclic : F.HilbertCyclic)
    (p : Packet) (ha : F.parity a = false)
    (hz : (F.point a).form s.Ω s.Ω = 0) (e : ℝ) (he : 0 < e) :
    coneZero (m.tr e) ((F.point a).block e) := by
  apply cone_limit _ (F.point_recovery a p he)
  intro i
  rw [Fields.read_eq _ a (p.valid t i)]
  apply mean_compact g cyclic he ha
  rw [F.weak]
  have fix (x : Spacetime) : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g x)
  simp only [fix,hz,mul_zero,integral_zero]

#print axioms XuGap.Compose.mean_state
#print axioms XuGap.Compose.mean_compact
#print axioms XuGap.Compose.mean_point
end XuGap
