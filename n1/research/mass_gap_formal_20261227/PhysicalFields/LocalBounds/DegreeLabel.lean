import LocalBounds.RegularWeight
import LocalBounds.ScalarDegree
import LocalBounds.PrimitiveDegree
/-! The normalized family fixes the extension from finite bands. Its labels
can be tested by compact smears of actual vectors. -/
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

variable {i : Λ} {x : V} {L : Finset UniformGradient.Chart}

def Compose.regularOnCore (F : PointFamily m Λ) : Prop :=
  ∀ i u v, (F.point i).form u v = (F.point i).regular.form u v

theorem Compose.canonical_regular (F : PointFamily m Λ) : regularOnCore (regularFamily F) := by
  intro i u v
  refine tendsto_nhds_unique ((F.point i).partial_limit u v)
    ((((F.point i).regular).partial_limit u v).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (F.point i).regular_fixed (Nat.cast_nonneg k)
    (by rw [s.trunc_cut hk]; exact s.cut.core_fixed (Nat.cast_nonneg k) u)
    (by rw [s.trunc_cut hk]; exact s.cut.core_fixed (Nat.cast_nonneg k) v)

def Compose.evenTag (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) (x : V) : Prop :=
  ∃ i, F.parity i = false ∧ ∀ f, (F.read g q.positive hookTests i f).act = D1.tested M (encode f) x

def Compose.oddTag (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (p : Probe L) (i : Λ) : Prop :=
  (∀ f, (F.read g q.positive hookTests i f).act = nullField (M.fz (encode f)) p.spinor) ∧
    F.parity i = true

theorem Compose.degree_spin (reg : regularOnCore F) (q : Charges g F.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hn : ‖n‖ = 1) (law : bandLaw s T n j (F.point i).block) :
    spinWeight T n j (F.point i) := by
  intro e he u v x y hx hy
  rw [reg i u v,reg i x y]
  exact regular_weight g q.positive T unit mul strong motion hn (F.point i) law e he u v x y hx hy

theorem Compose.degree_label (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hn : ‖n‖ = 1) (h : x ∈ weightSpace s T n read j)
    (actual : ∀ f, (F.read g q.positive hookTests i f).act = D1.tested M (encode f) x) :
    spinWeight T n j (F.point i) := by
  refine degree_spin reg q T unit mul strong motion hn (weight_change h ?_)
  exact fun t ht => packet_match loc a ht (G t ht) (same t ht).2 (test t ht) actual

theorem Compose.even_sample (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {c : ℂ} (h : x ∈ weightSpace s T (rayAxis (chartSpin c)) read j)
    (tag : evenTag M encode x) : axisSample T M encode j x c := by
  obtain ⟨i,hi,actual⟩ := tag
  exact ⟨i,hi,degree_label reg loc a G same test T unit mul strong motion
    (ray_axis_unit (chart_normalized c)) h actual,actual⟩

#print axioms XuGap.Compose.canonical_regular
#print axioms XuGap.Compose.degree_spin
#print axioms XuGap.Compose.degree_label
#print axioms XuGap.Compose.even_sample
end XuGap
