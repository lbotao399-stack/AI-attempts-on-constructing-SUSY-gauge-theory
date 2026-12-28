import LocalBounds.LineProject
import LocalBounds.CompactFields
import LocalBounds.PacketMatch
/-!
# Common axes from the compact labels, with exact cutoff endpoints

The scalar and the offset use one linear restriction map. The two
coordinate terms in the offset need not themselves be labels. At every
requested direction the value is forced by the actual compact test.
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

def Compose.fieldSeed (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (v : ℂ) : SingleSeed D := fun w j r =>
  let L := lineProject D hookTests
  let x := coordinates (r • w)
  let f := siteTest j
  (L (scalarTest M encode v) x f,
    lin ![L (offsetTest M encode w UniformGradient.north) x f,
          L (offsetTest M encode w UniformGradient.south) x f])

theorem Compose.seed_eval (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (v : ℂ) (w : Momentum) (j : ℕ) (r : ℝ) (z : Z) :
    (fieldSeed M encode v w j r).2 z =
      lineProject D hookTests (offsetTest M encode w z) (coordinates (r • w)) (siteTest j) := by
  have h : offsetTest M encode w z = z.1 • offsetTest M encode w UniformGradient.north +
      z.2 • offsetTest M encode w UniformGradient.south := by
    funext a
    exact offset_linear _ _ _
  rw [h,map_add,map_smul,map_smul]
  rfl

variable {hz : det z (perp z) = 1}

theorem Compose.common_axes (rot : pointRotations M R)
    (h : compactFields M R encode v ℓ hz w) :
    sharedAxes (fieldSeed M encode v) (fieldSeed M encode v) v
      (compactSite rot h) (compactSite rot h) := by
  intro j r
  obtain ⟨a,_,b,_⟩ := compact_components rot h j r
  rw [a,b,seed_eval]
  have h₁ := line_field (A := scalarTest M encode v) g q.positive F (ℓ 0)
    (fun f => (h f).1) (coordinates (r • w)) (siteTest j)
  have h₂ := line_field (A := offsetTest M encode w z) g q.positive F (ℓ 2)
    (fun f => (h f).2.2.1) (coordinates (r • w)) (siteTest j)
  exact ⟨h₁,h₁,h₂,h₂⟩

theorem Compose.common_endpoints (loc : F.Local g q.positive hookTests)
    (rot : pointRotations M R) (h : compactFields M R encode v ℓ hz w)
    (a : Packet) (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (same : G.read = read e)
    (test : ∀ n, G.test n = encode (a.probe hookTests n)) :
    limUnder atTop (fun j => cutAt s e (compactSite rot h j (1/2)).a) =
      (blocks m.tr (positive read)).raw e (diag (odd M) z) ((1/2:ℝ) • w) ∧
    limUnder atTop (fun j => cutAt s e (compactSite rot h j (-(1/2))).a) =
      (blocks m.tr (positive read)).raw e (diag (odd M) z) (-((1/2:ℝ) • w)) :=
  packet_endpoints loc a he G same test (fun f => (h f).2.1)
    (compact_components rot h) (compact_components rot h)

#print axioms XuGap.Compose.seed_eval
#print axioms XuGap.Compose.common_axes
#print axioms XuGap.Compose.common_endpoints
end XuGap
