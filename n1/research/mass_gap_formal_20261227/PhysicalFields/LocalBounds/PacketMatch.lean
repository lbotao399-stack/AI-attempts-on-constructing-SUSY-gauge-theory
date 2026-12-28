import LocalBounds.FrameSmear
/-!
# A single packet identifies the two cutoff endpoints

The tested matrix elements on the smooth domain are identified for
the very same compact tests in both approximate identities. Equality of
the limiting blocks follows at every positive cutoff. No relationship
between two formal point-valued distributions is postulated.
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

theorem Compose.packet_match (loc : F.Local g q.positive hookTests)
    (a : Packet) (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (same : G.read = read e)
    (test : ∀ n, G.test n = encode (a.probe hookTests n)) {i : Λ} {u : V}
    (h : ∀ f : hookTests.compact, (F.read g q.positive hookTests i f).act =
      D1.tested M (encode f) u) :
    (F.point i).block e = read e u := by
  have k := G.moll.point (G.trans.differentiable (G.read u)).continuous (G.trans.bound (G.read u))
  rw [G.trans.origin] at k
  rw [← F.original g q.positive hookTests loc i e,← same]
  symm
  refine tendsto_nhds_unique (k.congr' (Eventually.of_forall fun n => ?_))
    ((F.build g q.positive hookTests loc).point_recovery i a he)
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [G.form,test,Fields.read_eq _ i (a.valid hookTests n),F.generator,
    ← h ⟨_,a.valid hookTests n⟩]
  change ⟪s.P e x,((F.read g q.positive hookTests i ⟨_,a.valid hookTests n⟩).act
    (s.cut.core he.le y) : H)⟫_ℂ = _
  rw [s.cut.hermitian e he.le]
  rfl

theorem Compose.packet_endpoints (loc : F.Local g q.positive hookTests)
    (a : Packet) (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (same : G.read = read e)
    (test : ∀ n, G.test n = encode (a.probe hookTests n))
    (h : ∀ f : hookTests.compact, (F.read g q.positive hookTests (ℓ 1) f).act =
      nullField (M.fz (encode f)) z)
    {x y : ℕ → ℝ → physicalSite q z w}
    (hx : siteComponents F ℓ v x) (hy : siteComponents F ℓ v y) :
    limUnder atTop (fun j => cutAt s e (x j (1/2)).a) =
      (blocks m.tr (positive read)).raw e (diag (odd M) z) ((1/2:ℝ) • w) ∧
    limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a) =
      (blocks m.tr (positive read)).raw e (diag (odd M) z) (-((1/2:ℝ) • w)) :=
  component_endpoints F ℓ he (packet_match loc a he G same test
    (fun f => (h f).trans (null_tested M _ _).symm)) hx hy

#print axioms XuGap.Compose.packet_match
#print axioms XuGap.Compose.packet_endpoints
end XuGap
