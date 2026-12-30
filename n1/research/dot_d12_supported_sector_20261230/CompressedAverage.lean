import CompressedGraded
import Mathlib.Analysis.InnerProductSpace.Continuous

open Filter
open scoped Topology InnerProductSpace
namespace DotD12AverageCompression

variable {K H I : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compression of a bounded ground restriction of an original word. -/
noncomputable def compress (J : K →L[ℂ] H) (D : I → K →L[ℂ] H)
    (a : I) : K →L[ℂ] K := J.adjoint.comp (D a)

def paritySign (a b : Bool) : ℂ := if a && b then -1 else 1

/-- Source equation (9): strong convergence of the original spacelike
averages to the ground projection and the eventual graded matrix-element
identity imply ordinary compressed operator products with the correct sign. -/
theorem compressed_graded_limit (J : K →L[ℂ] H) (D : I → K →L[ℂ] H)
    (odd : I → Bool) (dual : I → I) (M : ℕ → H →L[ℂ] H)
    (hstrong : ∀ v, Tendsto (fun n => M n v) atTop (𝓝 (J (J.adjoint v))))
    (hdual : ∀ a, compress J D (dual a) = (compress J D a).adjoint)
    (hlocal : ∀ a b u v, ∀ᶠ n in atTop,
      ⟪D (dual a) u, M n (D b v)⟫_ℂ =
        paritySign (odd a) (odd b) * ⟪M n (D (dual b) u), D a v⟫_ℂ) :
    ∀ a b, compress J D a * compress J D b =
      if odd a && odd b then -(compress J D b * compress J D a)
      else compress J D b * compress J D a := by
  intro a b
  ext v
  apply ext_inner_left ℂ
  intro u
  have hl' : Tendsto (fun n => ⟪D (dual a) u, M n (D b v)⟫_ℂ) atTop
      (𝓝 ⟪D (dual a) u, J (J.adjoint (D b v))⟫_ℂ) :=
    tendsto_const_nhds.inner (hstrong (D b v))
  have hr' : Tendsto (fun n => ⟪M n (D (dual b) u), D a v⟫_ℂ) atTop
      (𝓝 ⟪J (J.adjoint (D (dual b) u)), D a v⟫_ℂ) :=
    (hstrong (D (dual b) u)).inner tendsto_const_nhds
  have hevent :
      (fun n => ⟪D (dual a) u, M n (D b v)⟫_ℂ) =ᶠ[atTop]
      (fun n => paritySign (odd a) (odd b) * ⟪M n (D (dual b) u), D a v⟫_ℂ) :=
    hlocal a b u v
  have he := tendsto_nhds_unique hl'
    (((tendsto_const_nhds (x := paritySign (odd a) (odd b))).mul hr').congr' hevent.symm)
  have hleft : ⟪D (dual a) u, J (J.adjoint (D b v))⟫_ℂ =
      ⟪u, (compress J D a * compress J D b) v⟫_ℂ := by
    rw [← J.adjoint_inner_left]
    change ⟪compress J D (dual a) u, compress J D b v⟫_ℂ = _
    rw [hdual, (compress J D a).adjoint_inner_left]
    rfl
  have hright : ⟪J (J.adjoint (D (dual b) u)), D a v⟫_ℂ =
      ⟪u, (compress J D b * compress J D a) v⟫_ℂ := by
    rw [← J.adjoint_inner_right]
    change ⟪compress J D (dual b) u, compress J D a v⟫_ℂ = _
    rw [hdual, (compress J D b).adjoint_inner_left]
    rfl
  rw [hleft, hright] at he
  split <;> rename_i h
  · simp only [paritySign, h, if_true, neg_one_mul] at he
    simpa only [neg_apply, inner_neg_right] using he
  · simpa [paritySign, h] using he

/-- One theorem from strong ground-projection convergence and eventual
graded locality to vanishing odd words and commuting compressions. -/
theorem compressed_commutativity_from_averages
    (J : K →L[ℂ] H) (D : I → K →L[ℂ] H)
    (odd : I → Bool) (dual : I → I) (M : ℕ → H →L[ℂ] H)
    (hstrong : ∀ v, Tendsto (fun n => M n v) atTop (𝓝 (J (J.adjoint v))))
    (hdual : ∀ a, compress J D (dual a) = (compress J D a).adjoint)
    (hodd : ∀ a, odd (dual a) = odd a)
    (hlocal : ∀ a b u v, ∀ᶠ n in atTop,
      ⟪D (dual a) u, M n (D b v)⟫_ℂ =
        paritySign (odd a) (odd b) * ⟪M n (D (dual b) u), D a v⟫_ℂ) :
    (∀ a, odd a = true → compress J D a = 0) ∧
      (∀ a b, Commute (compress J D a) (compress J D b)) :=
  DotD12Compressed.graded_compressed_commutative (compress J D) odd dual hdual hodd
    (compressed_graded_limit J D odd dual M hstrong hdual hlocal)

end DotD12AverageCompression
#print axioms DotD12AverageCompression.compressed_graded_limit

#print axioms DotD12AverageCompression.compressed_commutativity_from_averages
