import LocalBounds.OddPolar
import LocalBounds.ChargeOrder
import LocalBounds.SixSamples
import LocalBounds.SitePowers

/-!
# Two odd orders from the same scalar and at most six transverse samples

Each extra sample only needs a compact null-field identity, its
parity and boost weight. No expansion or low-energy order at any
extra sample is assumed. Both lists share this one interpolation.
-/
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




variable {L N C : Finset UniformGradient.Chart}

theorem Compose.six_lists (t : Finset (Probe L)) (r : Finset (Probe N)) :
    ∃ C : Finset UniformGradient.Chart, (C = L ∨ C = N) ∧
      ∃ b : Finset (Probe C), b.card ≤ 6 ∧
        (t.Nonempty ∨ r.Nonempty → ∃ p : Probe C, ∀ i, sixAt p i ∈ b) := by
  by_cases ht : t.Nonempty
  · obtain ⟨b,hb,k⟩ := six_probes t
    obtain ⟨p,hp⟩ := ht
    obtain ⟨w,_,hw⟩ := k p hp
    exact ⟨L,Or.inl rfl,b,hb,fun _ => ⟨w,hw⟩⟩
  · obtain ⟨b,hb,k⟩ := six_probes r
    refine ⟨N,Or.inr rfl,b,hb,?_⟩
    intro h
    obtain ⟨p,hp⟩ := h.resolve_left ht
    obtain ⟨w,_,hw⟩ := k p hp
    exact ⟨w,hw⟩

def Compose.nullSample (T : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (p : Probe C) (j : Λ) : Prop :=
  (∀ f, (F.read g q.positive hookTests j f).act = nullField (M.fz (encode f)) p.spinor) ∧
  F.parity j = true ∧ spinWeight T (rayAxis p.spinor) (3/2) (F.point j)

theorem Compose.odd_orders (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {b : Finset (Probe C)} {labels : Z → Momentum → Fin 4 → Λ}
    (aux : ∀ p ∈ b, nullSample T M encode p (labels p.spinor p.w 1))
    (basis : ∃ p : Probe C, ∀ i, sixAt p i ∈ b)
    (p : Probe L) (h : compactFields M R encode v ℓ (companion p) p.w)
    (hs : singlePower (F.point (ℓ 0)) 2) (hb : singlePower (F.point (ℓ 3)) 3)
    (ha : F.parity (ℓ 1) = true) (wt : siteWeights T F p ℓ) :
    sitePowers F ℓ := by
  refine ⟨hs,null_power g q.positive T unit mul strong motion loc ha (probe_axis p) wt.2.1,?_,hb⟩
  refine offset_power loc a G same test (fun f => (h f).2.2.1) ?_
  apply offset_order
  · obtain ⟨d,hd⟩ := basis
    apply six_span d
    intro i
    obtain ⟨hk,hp,hw⟩ := aux _ (hd i)
    exact diagonal_order loc a G same test hk
      (null_power g q.positive T unit mul strong motion loc hp (probe_axis _) hw)
  · intro i
    rw [show (5:ℝ)/2 = 2 + 1/2 by norm_num]
    exact charge_order loc a G same test (fun f => (h f).1) hs i

#print axioms XuGap.Compose.six_lists
#print axioms XuGap.Compose.odd_orders
end XuGap
