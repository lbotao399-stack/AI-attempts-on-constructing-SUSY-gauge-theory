import ChargeLimit.OrbitPatch.Shift

/-! The hypotheses of the short-interval estimate reduce to scalar inequalities on the patch radius and grid spacing. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}
open FlatDet (reference)
open NearRay (toll)
variable {M : Window}

def amplitude (M : Window) (δ : ℝ) := M.C * (16*δ)

structure Inputs (A : Room c) (H : NearRay.Disk) (M : Window) (β δ : ℝ) (D : ℕ) : Prop where
  beta : 0 ≤ β
  grid : 0 < D
  pos : 0 < δ
  cap : 2 ≤ Real.exp (β*(2*δ)) * Gibbs.mass (2*δ)
  guard : 8*δ ≤ A.width
  move : 4*(M.K / D) ≤ A.width
  fine : 16*δ ≤ M.width
  unit : amplitude M δ ≤ 1
  small : amplitude M δ ≤ H.radius
  write : M.K * amplitude M δ ≤ M.base.d/2

theorem Inputs.test (P : Inputs A H M β δ D) (hc : IsCutoff c) (N : ℕ+) :
    NearRay.Test N M.base.a (amplitude M δ) (price A N β (M.K / D)) D
      (source A β (2*δ)) (target β M.base.d c) := by
  refine ⟨source_cont hc ..,target_cont hc ..,source_nn hc _ _ _,target_nn hc _ _,?_,?_⟩
  · intro X hx he
    have ht := source_support P.pos he
    exact (M.read hx (ht.trans_le P.fine)).trans (mul_le_mul_of_nonneg_left ht.le M.good.le)
  intro X hx t hl hu
  have hs := scale hx (factor P.grid hl hu).1
  exact shift A hc P.beta M.base.core P.move (Window.inside P.unit hs P.write)
    (M.move P.grid (hx.trans P.unit) hl hu)

end ChargeLimit.OrbitPatch
