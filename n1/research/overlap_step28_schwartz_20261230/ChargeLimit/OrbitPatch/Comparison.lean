import ChargeLimit.OrbitPatch.Inputs

/-! Massless pressure from a pure Wilson small-orbit probability. Neither a positive regulator nor a sectorwise nonvanishing hypothesis is used. -/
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

def expense (A : Room c) (H : NearRay.Disk) (M : Window) (N : ℕ+) (β δ : ℝ) (D : ℕ) :=
  2 * (toll H N (amplitude M δ) D * price A N β (M.K/D))

lemma expense_pos (A : Room c) (H : NearRay.Disk) (M : Window) (N : ℕ+) (β δ : ℝ) (hd : 0 < D) :
    0 < expense A H M N β δ D :=
  mul_pos (by norm_num) (mul_pos (NearRay.toll_pos _ _ _ hd) (price_pos ..))

theorem comparison (P : Inputs A H M β δ D) (hc : IsCutoff c) (N : ℕ+) :
    reference (opposite N) 0 * pure N β δ c ≤
      expense A H M N β δ D * fermionic N β c := by
  have hs (V : GaugeField N) (hv : source A β (2*δ) V ≠ 0) : dist V 1 ≤ M.base.d :=
    (source_support P.pos hv).le.trans (P.fine.trans M.small)
  have h := (P.test hc N).haar P.grid P.small (price_pos ..).le hs
    (fun _ => target_support M.base.core)
  have hd := source_ge hc N P.beta P.pos P.guard P.cap
  have hh := (mul_le_mul_of_nonneg_left hd (FlatDet.reference_nn _ _)).trans
    (h.trans (mul_le_mul_of_nonneg_left (target_le hc ..)
      (mul_nonneg (NearRay.toll_pos _ _ _ P.grid).le (price_pos ..).le)))
  rw [expense]
  linarith only [hh]

end ChargeLimit.OrbitPatch
