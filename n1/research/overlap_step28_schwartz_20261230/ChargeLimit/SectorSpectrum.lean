import ChargeLimit.SectorStable

/-! The recovered rows are eigenvectors or zero. The sum is the
original table. Both identities hold for mixed, even singular, Z. -/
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

def response (L : Regulators) (C : MatrixZ) (g : 𝓢(Points k,ℂ)) (f : ℂ → ℂ) : Rows k :=
  fun l => ∑ j : Range k, f j.val * resolved L C g j l

theorem Stable.response_limit (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (f : ℂ → ℂ) (l : Fin k → Paper.Field) :
    Tendsto (probe L l g f) atTop (𝓝 (response L C g f l)) :=
  sector_limits hl.scaling (hs.limit hl hg l) f

theorem Stable.unit (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (l : Fin k → Paper.Field) :
    ∑ j : Range k, resolved L C g j l = L.table.get l g := by
  have he := hs.response_limit hl hg (fun _ => 1) l
  rw [show probe L l g (fun _ => 1) = L.correlation l g from
    funext fun _ => literal_unweighted _ _ _ _ _ _ _] at he
  simp only [response,one_mul] at he
  exact tendsto_nhds_unique he (hl.limit l g hg)

theorem Stable.action (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (f : ℂ → ℂ) :
    generator C (response L C g f) = response L C g (fun z => z * f z) := by
  have hv := hs.response_limit hl hg
  obtain ⟨A,ha,hc⟩ := hs
  funext l
  have hr := generator_tendsto hc (v:=fun n p => probe L p g f n)
    (w:=response L C g f) (hv f) l
  refine tendsto_nhds_unique (hr.congr' ?_) (hv (fun z => z * f z) l)
  filter_upwards [ha] with n hn
  exact congrFun (matrix_action (L.N n) (L.a n) (L.β n) hl.cutoff hn hg f) l

theorem Stable.eigen (hs : Stable L C) (hl : L.Converges) (hg : TimeOrdered g)
    (j : Range k) :
    generator C (resolved L C g j) = fun l => (j.val:ℂ) * resolved L C g j l := by
  have he : response L C g (pick j.val) = resolved L C g j := by
    funext l
    exact tendsto_nhds_unique (hs.response_limit hl hg _ l) (hs.limit hl hg l j)
  have hf (z : ℂ) : z * pick j.val z = j.val * pick j.val z := by
    unfold pick
    split
    · next h => rw [h]
    rw [mul_zero,mul_zero]
  rw [← he,hs.action hl hg]
  funext l
  simp only [response,hf,mul_assoc,Finset.mul_sum]

end ChargeLimit.Sector
