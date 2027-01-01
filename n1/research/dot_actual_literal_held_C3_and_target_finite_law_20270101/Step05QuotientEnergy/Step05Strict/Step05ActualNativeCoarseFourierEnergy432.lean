import Step05ActualNativeCoarseFourier432

namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {M:ℕ}[NeZero M]

theorem rawTopCoarseParseval432(f:RawTopCoarseFourierSite432 M→ℂ):
    ∑k,‖rawTopCoarseDFT432 f k‖^2=(Fintype.card (RawTopCoarseFourierSite432 M):ℝ)*∑x,‖f x‖^2:=by
  have h:=rawTopCoarseDFTParsevalComplex432 f
  have he(z:ℂ):star z*z=(‖z‖^2:ℝ):=by
    change (starRingEnd ℂ) z*z=_
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  simp_rw [he] at h
  exact_mod_cast h

theorem rawTopCoarseParsevalSlots432 {I:Type}[Fintype I](f:RawTopCoarseFourierSite432 M→I→ℂ):
    ∑k,∑i,‖rawTopCoarseDFT432 (fun x=>f x i) k‖^2=
      (Fintype.card (RawTopCoarseFourierSite432 M):ℝ)*∑x,∑i,‖f x i‖^2:=by
  rw [Finset.sum_comm]
  simp_rw [rawTopCoarseParseval432,←Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopCoarseParsevalSlots432
