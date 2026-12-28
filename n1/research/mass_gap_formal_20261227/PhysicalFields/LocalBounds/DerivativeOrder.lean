import LocalBounds.LowAbsorb
import LocalBounds.ReadOrder
import LocalBounds.PacketMatch
/-! All Cartesian and spinor derivatives gain one power on the same band.
The real-smear derivative is compared with the physical orbit at zero. -/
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


variable {Δ : ℝ} {x : V}

theorem Compose.cartesian_order
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (h : x ∈ powerSpace read Δ) (i : Fin 4) :
    D1.cart (fun u => D1.d M u x) i ∈ powerSpace read (Δ+1) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨2*K,by positivity,fun e he => ?_⟩
  have du := (G e he.1).derivative i x
  rw [(same e he.1).1,(same e he.1).2] at du
  have hx := du.unique (((m.tr e).differentiable (read e x) 0).hasFDerivAt.hasLineDerivAt _)
  rw [hx]
  exact ((band_regular g he.1 (read e x)).partials 0 i).trans
    ((mul_le_mul_of_nonneg_left (b e he) (by have := he.1; positivity : 0 ≤ 2*e)).trans_eq
      (by rw [Real.rpow_add he.1,Real.rpow_one]; ring))

theorem Compose.spin_derivative_order
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (h : x ∈ powerSpace read Δ) (i k : Fin 2) :
    M.deriv i k x ∈ powerSpace read (Δ+1) := by
  have b := cartesian_order G same h
  suffices val : D1.spin (D1.cart (fun u => D1.d M u x)) (i,k) ∈ powerSpace read (Δ+1) by
    rw [D1.spin_cart] at val
    exact val
  unfold D1.spin
  split_ifs
  · exact Submodule.add_mem _ (b _) (b _)
  · exact Submodule.sub_mem _ (b _) (b _)
  · exact Submodule.sub_mem _ (b _) (Submodule.smul_mem _ _ (b _))
  · exact Submodule.add_mem _ (b _) (Submodule.smul_mem _ _ (b _))

#print axioms XuGap.Compose.cartesian_order
#print axioms XuGap.Compose.spin_derivative_order
end XuGap
