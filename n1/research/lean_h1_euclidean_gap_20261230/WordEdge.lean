import EdgeReading

/-!
# Individual compact words detect a closed spectral edge

No common time or mixed matrix elements are needed. A single small
normalized value for each tolerance and word suffices.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (Z : ContinuumSector S L ι)

def ContinuumSector.wordEdge (e : ℝ) (l : List (Z.fields.fields univ)) (n : ℕ) : ℝ :=
  let v : H := Z.fields.word l
  let Ω : H := Z.fields.vacuum
  Real.exp e ^ ((n+1)+(n+1)) *
    ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪Ω,v⟫_ℂ * ⟪v,Ω⟫_ℂ‖

theorem ContinuumSector.wordEdge_eq (e : ℝ) (l : List (Z.fields.fields univ)) :
    Z.wordEdge e l = S.edgeReading e (Z.fields.word l) := by
  have vac := S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  funext n
  simp only [wordEdge, JointSpectrum.edgeReading, vac, inner_smul_right]

theorem ContinuumSector.wordEdge_limit {e : ℝ} (he : 0 < e) (h : Z.wordDecay e)
    (l : List (Z.fields.fields univ)) :
    Tendsto (Z.wordEdge e l) atTop (𝓝 (‖(S.cut e - S.cut 0) (Z.fields.word l)‖ ^ 2)) ∧
    IsGLB (range (Z.wordEdge e l)) (‖(S.cut e - S.cut 0) (Z.fields.word l)‖ ^ 2) := by
  rw [Z.wordEdge_eq]
  have mass := (Z.word_iff_mass he).mp h
  exact ⟨S.edgeReading_limit he mass _, S.edgeReading_inf he mass _⟩

theorem ContinuumSector.closed_edge_iff {e : ℝ} (he : 0 < e) :
    S.cut e = S.cut 0 ↔ ∀ l : List (Z.fields.fields univ),
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Z.wordEdge e l n < ε := by
  constructor
  · intro flat l ε hε
    have decay := Z.word_read.mpr (S.denseRead_of_flat flat (range fun l => (Z.fields.word l : H)))
    have lim := (Z.wordEdge_limit he decay l).1
    have zero : Tendsto (Z.wordEdge e l) atTop (𝓝 0) := by
      simpa [flat] using lim
    exact (zero.eventually (gt_mem_nhds hε)).exists
  intro small
  let T := (S.cut e - S.cut 0).toLinearMap
  have all : Submodule.span ℂ (range fun l => (Z.fields.word l : H)) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (S.cut e - S.cut 0) (Z.fields.word l) = 0
    by_contra bad
    obtain ⟨n,hn⟩ := small l _ (pow_pos (norm_pos_iff.mpr bad) 2)
    rw [Z.wordEdge_eq] at hn
    exact (not_lt_of_ge (S.band_read he.le n _)) hn
  have extend : Set.EqOn (S.cut e) (S.cut 0)
      (↑(Submodule.span ℂ (range fun l => (Z.fields.word l : H))) : Set H) := by
    intro x hx
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all hx))
  ext v
  exact extend.closure (S.cut e).continuous (S.cut 0).continuous (Z.fields.word_dense Z.cyclic v)

#print axioms XuGap.ContinuumSector.wordEdge
#print axioms XuGap.ContinuumSector.wordEdge_eq
#print axioms XuGap.ContinuumSector.wordEdge_limit
#print axioms XuGap.ContinuumSector.closed_edge_iff
end XuGap
