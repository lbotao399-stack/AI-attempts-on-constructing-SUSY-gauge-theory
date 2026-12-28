import LocalBounds.SlotDense
import LocalBounds.SlotSmear
import LocalBounds.CutVariation
/-! The two-cut core suffices to transport adjoints and graded actions
across a spin transformation, with both sides tested on D. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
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
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {r : SL2} {Q R₁ : Ops D}

theorem Compose.slot_adjoint (q : Charges g F.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (Q R₁ : Ops D)
    (eq : ∀ u x : D, T r u = (x:H) → T r (Q.act u) = (R₁.act x:H))
    (u x : D) (hx : T r u = (x:H)) :
    T r (Q.dagger.act u) = (R₁.dagger.act x:H) := by
  apply two_cut_ext g q.positive T unit mul strong motion r
  intro E _ v y hy _ _
  change ⟪v,Q.dagger.act u⟫_ℂ = ⟪y,R₁.dagger.act x⟫_ℂ
  rw [←Q.pair,←R₁.pair]
  change ⟪(Q.act v:H),(u:H)⟫_ℂ = ⟪(R₁.act y:H),(x:H)⟫_ℂ
  rw [← (T r).inner_map_map (Q.act v) u,eq v y hy,hx]

theorem Compose.slot_bracket (cov : slotCovariant T M encode A)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (eq : ∀ u x : D, T r u = (x:H) → T r (Q.act u) = (R₁.act x:H))
    (f : hookTests.compact) (p : Bool) (b : V)
    (u v x y : D) (hx : T r u = (x:H)) (hy : T r v = (y:H)) :
    ⟪x,rotatedAction R₁.act p (M.smear (encode (spinTestFunction r f)) p b) y⟫_ℂ =
      ⟪u,rotatedAction Q.act p (M.smear (encode f) p (A (spinTranspose r) b)) v⟫_ℂ := by
  have adj := slot_adjoint q T unit mul strong motion r Q R₁ eq u x hx
  rw [graded_matrix,graded_matrix,cov r p b f _ _ _ _ adj hy,cov r p b f _ _ _ _ hx (eq v y hy)]

theorem Compose.slot_bar_intertwine (law : dottedLaw q T) (r : SL2) (z : Z)
    (u x : D) (hx : T r u = (x:H)) :
    T r ((rayOp q (pullSpinor r z)).dagger.act u) = ((rayOp q z).dagger.act x:H) := by
  rw [ray_dagger,ray_dagger,law r z u x hx]

theorem Compose.slot_q_intertwine (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (z : Z) (u x : D) (hx : T r u = (x:H)) :
    T r ((rayOp q (pullSpinor r z)).act u) = ((rayOp q z).act x:H) := by
  have e := slot_adjoint q T unit mul strong motion r _ _
    (slot_bar_intertwine law r z) u x hx
  rwa [Ops.involution,Ops.involution] at e

#print axioms XuGap.Compose.slot_adjoint
#print axioms XuGap.Compose.slot_bracket
#print axioms XuGap.Compose.slot_bar_intertwine
#print axioms XuGap.Compose.slot_q_intertwine
end XuGap
