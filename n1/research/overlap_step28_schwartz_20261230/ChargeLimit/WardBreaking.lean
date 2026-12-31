import ChargeLimit.WardTable

/-! The exact equivalence between vanishing of the normalized
lattice breaking and the ordered Euclidean divergence test. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {R : ℝ}

def divergenceTest (D : Data) (R : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field)
    (g : 𝓢(Points (k+1),ℂ)) :=
  ∑ μ, ∑ b, R μ α b * D.get (append l b) (diff (axis (Fin.last k) μ) g)

def breakingSequence (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients)
    (α : Fin 4) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) (n : ℕ) :=
  failure (L.N n) (L.a n) (L.β n) hc (L.Z n) (A n) α l g

def Approaches (A : ℕ → Coefficients) (B : Coefficients) :=
  ∀ μ α b, Tendsto (fun n => A n μ α b) atTop (𝓝 (B μ α b))

variable {A : ℕ → Coefficients} {B : Coefficients}

def divergenceAt (D : Data) (R : Coefficients) (α : Fin 4) (j : Fin (k+1))
    (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) :=
  ∑ μ, ∑ b, signedRow j l R μ α b * D.get (place j b l) (diff (axis j μ) g)

def sequenceAt (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) (n : ℕ) :=
  failureAt (L.N n) (L.a n) (L.β n) hc (L.Z n) (A n) α j l g

theorem breaking_at {D : Data} (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    (ha : Approaches A B) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (hg : TimeOrdered g) :
    Tendsto (sequenceAt L hl.cutoff A α j l g) atTop
      (𝓝 (divergenceAt D B α j l g)) := by
  let F := fun n μ b => signedRow j l (A n) μ α b * edgeTable (L.N n) (L.a n) (L.β n)
    L.c (L.Z n) j (place j b l) g μ
  have he : Tendsto (fun n => ∑ μ, ∑ b, F n μ b) atTop
      (𝓝 (divergenceAt D B α j l g)) := by
    exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun b _ =>
      ((ha μ α b).mul_const (cross (trail j l) b)).mul (edge_limit hl ht hg j (place j b l) μ)
  refine he.congr' ?_
  filter_upwards [hl.coupling.eventually (eventually_gt_atTop 0)] with n hn
  exact (joint (L.N n) (L.a n) (ne_of_gt hn) hl.cutoff (hl.parity n) (A n) α j l hg).symm

theorem breaking_limit {D : Data} (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    (ha : Approaches A B) (α : Fin 4) (l : Fin k → Paper.Field) (hg : TimeOrdered g) :
    Tendsto (breakingSequence L hl.cutoff A α l g) atTop
      (𝓝 (divergenceTest D B α l g)) := by
  have hv := breaking_at hl ht ha α (Fin.last k) l hg
  simp only [divergenceAt,signed_last,place_last] at hv
  exact hv

theorem breaking_iff {D : Data} (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    (ha : Approaches A B)
    (α : Fin 4) (l : Fin k → Paper.Field) (hg : TimeOrdered g) :
    Tendsto (breakingSequence L hl.cutoff A α l g) atTop (𝓝 0) ↔
      divergenceTest D B α l g = 0 := by
  have he := breaking_limit hl ht ha α l hg
  exact ⟨tendsto_nhds_unique he,fun h => h ▸ he⟩

end ChargeLimit.LatticeWard
