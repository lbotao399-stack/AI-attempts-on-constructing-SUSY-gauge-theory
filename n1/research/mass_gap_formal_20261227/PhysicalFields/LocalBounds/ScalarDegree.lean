import LocalBounds.QuarticDegree
import LocalBounds.CutVariation
import LocalBounds.ScalarPower
/-! Subtract two matrix elements before taking the limit. Both the anomaly
offset and the vacuum scalar disappear for pairs with equal inner product. -/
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

variable {i : Λ}

theorem Compose.fixed_label (loc : F.Local g q.positive hookTests) (a : Packet)
    (i : Λ) (he : 0 < e) {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    Tendsto (fun k => ⟪u,(F.read g q.positive hookTests i ⟨_,a.valid hookTests k⟩).act v⟫_ℂ)
      atTop (𝓝 ⟪(u:H),(F.point i).block e v⟫_ℂ) := by
  refine ((((innerSL ℂ (u:H)).comp (ContinuousLinearMap.apply ℂ H (v:H))).continuous.tendsto
    _).comp (packet_label (q:=q) loc a he i)).congr' (Eventually.of_forall fun k => ?_)
  change ⟪(u:H),cutAt s e _ v⟫_ℂ = _
  rw [word_matrix s he,show s.cut.core he.le u = u from Subtype.ext hu,
    show s.cut.core he.le v = v from Subtype.ext hv]

theorem Compose.scalar_pair (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (v : ℂ) (f : hookTests.compact) (u t x y : D) (eq : ⟪u,t⟫_ℂ = ⟪x,y⟫_ℂ) :
    ⟪u,D1.tested M (encode f) M.X t⟫_ℂ - ⟪x,D1.tested M (encode f) M.X y⟫_ℂ =
      M.cX * (⟪u,scalarTest M encode v f t⟫_ℂ - ⟪x,scalarTest M encode v f y⟫_ℂ) := by
  simp only [D1.tested,M.hX,Bool.false_eq_true,if_false,if_true,add_zero,
    anomaly,scalarTest,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.one_apply,inner_add_right,inner_sub_right,inner_smul_right,eq,M.common]
  ring

theorem Compose.scalar_difference (loc : F.Local g q.positive hookTests)
    (a : Packet) (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (test : ∀ n, G.test n = encode (a.probe hookTests n))
    (h : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    {u t x y : D} (hu : s.P e u = (u:H)) (ht : s.P e t = (t:H))
    (hx : s.P e x = (x:H)) (hy : s.P e y = (y:H)) (eq : ⟪u,t⟫_ℂ = ⟪x,y⟫_ℂ) :
    ⟪(u:H),G.read M.X t⟫_ℂ - ⟪(x:H),G.read M.X y⟫_ℂ =
      M.cX * (⟪(u:H),(F.point i).block e t⟫_ℂ - ⟪(x:H),(F.point i).block e y⟫_ℂ) := by
  have l := (fixed_test he G M.X hu ht).sub (fixed_test he G M.X hx hy)
  have r := ((fixed_label (q:=q) loc a i he hu ht).sub
    (fixed_label (q:=q) loc a i he hx hy)).const_mul M.cX
  refine tendsto_nhds_unique (l.congr' ?_) r
  filter_upwards with k
  simp only [h,test]
  exact scalar_pair M encode v ⟨_,a.valid hookTests k⟩ u t x y eq

theorem Compose.scalar_degree (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (cov : formCovariant s T read (fun _ : Unit => M.X) (fun _ i => i))
    (h : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f) :
    bandLaw s T n 0 (F.point i).block := by
  intro d hd u t x y hx hy e he hu ht hX hY
  have eq : ⟪u,t⟫_ℂ = ⟪x,y⟫_ℂ := by
    change ⟪(u:H),(t:H)⟫_ℂ = ⟪(x:H),(y:H)⟫_ℂ
    rw [←hx,←hy,LinearIsometryEquiv.inner_map_map]
  have cmp := scalar_difference loc a he (G e he) (test e he) h hu ht hX hY eq
  have hc := cov _ () u t x y hx hy e he hu ht hX hY
  rw [(same e he).2,hc,sub_self] at cmp
  have hn := (M.fz ((G e he).test 0)).nonzero
  rw [M.common] at hn
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp cmp.symm).resolve_left hn)
  simpa [packetWeight] using hv

#print axioms XuGap.Compose.fixed_label
#print axioms XuGap.Compose.scalar_pair
#print axioms XuGap.Compose.scalar_difference
#print axioms XuGap.Compose.scalar_degree
end XuGap
