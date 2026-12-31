import ChargeLimit.SectorMatrix
import ChargeLimit.SectorContinuous
import ChargeLimit.SectorCriterion

/-! Pass the finite interpolation formula through an ordinary
ordered limit. On the image, the resulting coefficients do not
depend on the inducing matrix chosen on the output labels. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}
variable {C : MatrixZ}

theorem evaluate_tendsto {A : ℕ → MatrixZ}
    (hc : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (C i j)))
    {v : ℕ → Rows k} {w : Rows k}
    (hv : ∀ l, Tendsto (fun n => v n l) atTop (𝓝 (w l))) (j : Range k)
    (s : List (Range k)) (l : Fin k → Paper.Field) :
    Tendsto (fun n => evaluate (A n) j (v n) s l) atTop (𝓝 (evaluate C j w s l)) := by
  induction s generalizing l with
  | nil => exact hv l
  | cons q s ih =>
    simp only [evaluate]
    apply Tendsto.div_const
    exact (generator_tendsto hc ih l).sub ((ih l).const_mul _)

def resolved (L : Regulators) (C : MatrixZ) (g : 𝓢(Points k,ℂ)) (j : Range k) : Rows k :=
  evaluate C j (fun l => L.table.get l g) (roots j)

theorem Stable.limit (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (l : Fin k → Paper.Field) (j : Range k) :
    Tendsto (probe L l g (pick j.val)) atTop (𝓝 (resolved L C g j l)) := by
  obtain ⟨A,ha,hc⟩ := hs
  refine (evaluate_tendsto hc (v:=fun n p => L.correlation p g n)
    (w:=fun p => L.table.get p g) (fun p => hl.limit p g hg) j (roots j) l).congr' ?_
  filter_upwards [ha] with n hn
  exact congrFun (matrix_recovery (L.N n) (L.a n) (L.β n) hl.cutoff hn hg j).symm l

theorem Stable.samples (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (l : Fin k → Paper.Field) : Samples L l g :=
  (criterion hl.scaling l hg).mpr fun f =>
    (sector_limits hl.scaling (hs.limit hl hg l) f).cauchySeq

theorem Stable.agrees (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (l : Fin k → Paper.Field) (j : Range k) :
    resolved L C g j l = recovered L l g j :=
  tendsto_nhds_unique (hs.limit hl hg l j)
    (converge hl.scaling hg (hs.samples hl hg l) j)

end ChargeLimit.Sector
