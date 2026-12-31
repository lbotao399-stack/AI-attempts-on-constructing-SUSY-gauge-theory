import LatticeDag.FieldNodes

/-!
# `NullFields` from the short distance limit in the vacua

`NullFields` says that up to each dimension there are at most as many null fields as in the free theory. In almost every sector `SectorFreeLimit` gives rescaled two-point functions of fields of `P.R`,
and their limit vanishes only on free null labels. A null label contributes 0 to each of these functions, so the null space of the limit is at least as large (`rank_dim`). One good sector is enough.
So the leaf `FreeLimitLevel` (or `FreeLimit`), the same statement for the vacuum of the full theory, is no hypothesis of the final theorems.

`null_from_sectors` is `SourcedLimits.null_from_sectors` of #2105 (`n1/research/overlap_sector_rank_20261231/SfrNull.lean` at `ea3e4d43b`, its statement `NullSectorClaim` from `SfrClaim.lean` written out),
by GPT-6.3 (OpenAI), operator Guo Shaoyang. The proof is copied unchanged. The DAG package does not import that package, because that package imports this one.
-/

open scoped InnerProductSpace
open MeasureTheory GoT LatticeGap

namespace LatticeDag.FieldNodes
noncomputable section

/-- **Node `NullFields`**, from `SectorFreeLimit` and a decomposition into sectors. -/
theorem null_from_sectors : ∀ {P : Programme}, SectorFreeLimit P → P.VacuumEnergyZero →
    (∀ s, ∃ D : Decomposition (P.limit s).T, Decomposes D) → P.NullFields := by
  intro P sf z dec s n
  obtain ⟨D,hD⟩ := dec s
  letI := D.prob
  obtain ⟨x,hx⟩ := (sf s (z s) D hD).exists
  obtain ⟨_,T,m,_,h,Γ,_,_,_,_,_,t,ker⟩ := hx n
  let M := P.limit s
  let A := D.F x
  refine rank_dim (J := Label.dim n) (LinearMap.ker M.read) freeNull T
    (fun q W => ∑ b, innerₛₗ ℂ (A.field (M.read (T q W)) (h q b) A.Ω : A.H) ∘ₗ
      A.U.smooth.subtype ∘ₗ LinearMap.applyₗ A.Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ A.field ∘ₗ
        M.read ∘ₗ (Label.dim n).subtype ∘ₗ T q) Γ ?_ ?_ (fun V hV => ker V (hV V))
  · intro q W V hV
    have a : M.read (T q V) = 0 := LinearMap.mem_ker.mp hV
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    change ⟪(A.field (M.read (T q W)) (h q b) A.Ω : A.H),
      (A.field (M.read (T q V)) (h q b) A.Ω : A.H)⟫_ℂ = 0
    rw [a]
    simp
  intro W V
  simp only [LinearMap.sum_apply]
  exact t V W

end
end LatticeDag.FieldNodes
