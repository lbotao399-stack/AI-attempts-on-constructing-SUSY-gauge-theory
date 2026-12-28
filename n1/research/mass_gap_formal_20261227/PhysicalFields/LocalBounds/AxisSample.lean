import LocalBounds.ChartAxis
import LocalBounds.AngularRead
import LocalBounds.AngularSamples
import LocalBounds.EvenProfile
import LocalBounds.ScalarPower
import LocalBounds.ReadOrder
import LocalBounds.PacketMatch
import LocalBounds.SpinVacuum
/-! Actual labeled extremal components. Centering follows from positive
weight and invariance of the same vacuum. -/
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




variable {j : ℝ} {n : Spatial} {X : Point s} {x : V} {c : ℂ}

def Compose.axisSample (T : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (j : ℝ) (x : V) (c : ℂ) : Prop :=
  ∃ i, F.parity i = false ∧ spinWeight T (rayAxis (chartSpin c)) j (F.point i) ∧
    ∀ f, (F.read g q.positive hookTests i f).act = D1.tested M (encode f) x

theorem Compose.positive_weight_center (g : Generators m)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hj : 0 < j) (wt : spinWeight T n j X) : X.form s.Ω s.Ω = 0 := by
  have hv := spin_vacuum g T mul motion (spinBoost n (1/2))
  have h := wt (1/2) ⟨by norm_num,by norm_num⟩ s.Ω s.Ω s.Ω s.Ω hv hv
  by_contra hn
  have k : packetWeight j (1/2) = 1 :=
    mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)
  have hlt : ‖packetWeight j (1/2)‖ < 1 := by
    rw [packet_real (by norm_num : (0:ℝ) < 1/2)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hj
  rw [k,norm_one] at hlt
  exact lt_irrefl _ hlt

theorem Compose.axis_patch (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (var : rawVariations F q) (law : dottedLaw q T)
    (h : axisSample T M encode j x c)
    (f : BoostCover.Profile) (hf : BoostCover.Test f)
    (hn : ∀ k ∈ tsupport f, BoostCover.nullDir c k ≠ 0) :
    BoostCover.Bound j false (angularRead m read x) f := by
  obtain ⟨i,hi,wt,hs⟩ := h
  let u : CompactTransfer := ⟨f,hf.smooth,hf.compact⟩
  have hp : ∀ k ∈ tsupport u.f, rayCoordinate (chartSpin c) k ≠ 0 := by
    intro k hk
    rw [chart_coordinate]
    exact hn k hk
  obtain ⟨K,hK,b⟩ := even_profile q T unit mul strong motion loc var law
    (chart_normalized c) hi wt u hp
  refine (angular_bound_iff m read x j u).mpr ⟨K,hK,fun e he r hr => ?_⟩
  have h := b e he r hr
  rw [packet_match loc a he.1 (G e he.1) (same e he.1).2 (test e he.1) hs,
    packet_real he.1] at h
  rw [Real.rpow_add he.1,Real.rpow_one]
  exact h

theorem Compose.axis_power (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hj : 0 < j) (h : axisSample T M encode j x c)
    (shell : BoostCover.Bound j false (angularRead m read x) UniformGradient.shell.f) :
    x ∈ powerSpace read (j+1) := by
  obtain ⟨i,hi,wt,hs⟩ := h
  have hread : ∀ e, 0 < e → (F.point i).block e = read e x :=
    fun e he => packet_match loc a he (G e he) (same e he).2 (test e he) hs
  have hΔ : 0 ≤ j+1 := by positivity
  apply (power_read hread hΔ).mp
  apply family_order (q:=q) loc cyclic a hi (positive_weight_center g T mul motion hj wt) hΔ
  obtain ⟨K,hK,b⟩ := (angular_bound_iff m read x j UniformGradient.shell).mp shell
  refine ⟨K,hK,fun e he r hr => ?_⟩
  rw [hread e he.1]
  exact b e he r hr

#print axioms XuGap.Compose.positive_weight_center
#print axioms XuGap.Compose.axis_patch
#print axioms XuGap.Compose.axis_power
end XuGap
