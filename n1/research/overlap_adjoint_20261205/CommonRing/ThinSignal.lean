import CommonRing.ThinUnits
import CommonRing.CurlMode
import CommonRing.MovingSeparation

/-! Use the unprojected free expansion as the leading shell column. Only the
weak expansion on each external word will be required, with its own error constant. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2300000

variable {D : Type} {l : Filter D} {M : D → ℝ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure ThinSignal (l : Filter D) (M : D → ℝ) (B φ : V) (P : Module.End ℂ E) where
  phase : D → ℂ
  unit : ∀ᶠ n in l, ‖phase n‖ = 1
  b : D → ℂ
  f : D → ℂ
  left : ThinUnits l M B b (2/100)
  right : ThinUnits l M φ f (102/100)
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℂ X]
  [dim : FiniteDimensional ℂ X]
  I : D → X →ₗ[ℂ] E
  v : D → X
  v₀ : X
  free : Tendsto v l (𝓝 v₀)
  detector : D → E →ₗ[ℂ] ℂ
  probe : X →ₗ[ℂ] ℂ
  rotation : ∀ w, Tendsto (fun n => detector n (P (I n w))) l (𝓝 (probe w))
  C : ℝ
  pos : 0 < C
  cost : ∀ᶠ n in l, ∀ w, ‖detector n w‖ ≤ C * M n ^ ((52:ℝ)/100) * ‖w‖
  profile : CurlProfile
  constant : ℂ
  y : Fin 2 → ℂ
  contraction : probe v₀ = profile.mode ![1,0] ![1,1] ![1,1] constant y

attribute [local instance] ThinSignal.group ThinSignal.space ThinSignal.dim
variable {B φ : V} {P : Module.End ℂ E} (T : ThinSignal l M B φ P)

def ThinSignal.column (n : D) : E :=
  shellCoefficient M T.phase T.b T.f n • T.I n (T.v n)

theorem ThinSignal.reading :
    Tendsto (fun n => T.detector n (P (T.I n (T.v n)))) l (𝓝 (T.probe T.v₀)) :=
  moving_probe (L := fun n => (T.detector n).comp (P.comp (T.I n))) T.rotation T.free

theorem ThinSignal.survives [NeBot l] (hM : Tendsto M l atTop) :
    ¬ Tendsto (fun n => ((M n ^ ((6:ℝ)/100):ℝ):ℂ) • P (T.column n)) l (𝓝 0) := by
  have hd : T.probe T.v₀ ≠ 0 := T.contraction ▸ T.profile.detect T.constant T.y
  obtain ⟨b,hb,hl⟩ := T.left.lower hM
  obtain ⟨f,hf,hr⟩ := T.right.lower hM
  obtain ⟨c,hc,hx⟩ := detector_lower hM (fun n => P (T.I n (T.v n))) T.detector T.pos
    T.cost hd T.reading
  simp only [ThinSignal.column,map_smul]
  apply signal_not_small hM _ _ _ _ T.unit hb hf hc _ _ hx
  · simpa only [neg_div] using hl
  · simpa only [neg_div] using hr

#print axioms XuGap.NativeSchwartz.ThinSignal
#print axioms XuGap.NativeSchwartz.ThinSignal.column
#print axioms XuGap.NativeSchwartz.ThinSignal.reading
#print axioms XuGap.NativeSchwartz.ThinSignal.survives
end XuGap.NativeSchwartz
