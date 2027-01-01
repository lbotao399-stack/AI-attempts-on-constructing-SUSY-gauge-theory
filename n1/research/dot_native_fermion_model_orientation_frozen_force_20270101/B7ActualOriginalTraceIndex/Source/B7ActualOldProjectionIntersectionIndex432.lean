import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Projection
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Trace

/-! For two finite Hermitian projections P and T, the difference of
common range and common kernel dimensions equals rankP+rankT−dim.
Rectangular row/column adjoint rank gives the orthogonal-complement
dimension identity without choosing a normal eigenbasis. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open Matrix
open scoped Matrix ComplexOrder
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem actual_proj_trace_rank (P:Matrix ι ι ℂ)(h:P*P=P):P.trace=(P.rank:ℂ):=by
  have hi:IsIdempotentElem P.mulVecLin:=by
    apply LinearMap.ext
    intro v
    change P*ᵥ(P*ᵥv)=P*ᵥv
    rw [Matrix.mulVec_mulVec,h]
  have ht:=((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  change LinearMap.trace ℂ (ι→ℂ) P.toLin'=((Module.finrank ℂ (LinearMap.range P.mulVecLin)):ℂ) at ht
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht

theorem actual_rows_ker (P T:Matrix ι ι ℂ):
    LinearMap.ker (Matrix.fromRows P T).mulVecLin=
      LinearMap.ker P.mulVecLin ⊓ LinearMap.ker T.mulVecLin:=by
  ext v
  change Matrix.fromRows P T*ᵥv=0 ↔ P*ᵥv=0 ∧ T*ᵥv=0
  rw [Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i=>congrFun h (Sum.inl i),funext fun i=>congrFun h (Sum.inr i)⟩
  · rintro ⟨hp,ht⟩
    rw [hp,ht]
    funext i
    cases i <;> rfl

theorem actual_cols_range (P T:Matrix ι ι ℂ):
    LinearMap.range (Matrix.fromCols P T).mulVecLin=
      LinearMap.range P.mulVecLin ⊔ LinearMap.range T.mulVecLin:=by
  ext v
  constructor
  · rintro ⟨w,hw⟩
    change Matrix.fromCols P T*ᵥw=v at hw
    rw [Matrix.fromCols_mulVec] at hw
    exact Submodule.mem_sup.mpr ⟨P*ᵥ(w∘Sum.inl),⟨w∘Sum.inl,rfl⟩,T*ᵥ(w∘Sum.inr),⟨w∘Sum.inr,rfl⟩,hw⟩
  · intro hv
    obtain ⟨p,⟨u,hu⟩,q,⟨w,hw⟩,he⟩:=Submodule.mem_sup.mp hv
    refine ⟨Sum.elim u w,?_⟩
    change Matrix.fromCols P T*ᵥSum.elim u w=v
    rw [Matrix.fromCols_mulVec_sumElim]
    exact (congrArg₂ (·+·) hu hw).trans he

theorem actual_rows_rank_hermitian (P T:Matrix ι ι ℂ)(hp:star P=P)(ht:star T=T):
    (Matrix.fromRows P T).rank=
      Module.finrank ℂ (↑(LinearMap.range P.mulVecLin ⊔ LinearMap.range T.mulVecLin) : Type _):=by
  rw [←Matrix.rank_conjTranspose,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
  change (Matrix.fromCols (star P) (star T)).rank=_
  rw [hp,ht]
  unfold Matrix.rank
  rw [actual_cols_range]

theorem actual_projection_intersection_index (P T:Matrix ι ι ℂ)(hp:star P=P)(ht:star T=T):
    (Module.finrank ℂ (↑(LinearMap.range P.mulVecLin ⊓ LinearMap.range T.mulVecLin) : Type _):ℤ)-
      (Module.finrank ℂ (↑(LinearMap.ker P.mulVecLin ⊓ LinearMap.ker T.mulVecLin) : Type _):ℤ)=
      (P.rank:ℤ)+(T.rank:ℤ)-(Fintype.card (ι):ℤ):=by
  have h1:=LinearMap.finrank_range_add_finrank_ker (Matrix.fromRows P T).mulVecLin
  rw [←Matrix.rank,actual_rows_rank_hermitian P T hp ht,actual_rows_ker,Module.finrank_fintype_fun_eq_card] at h1
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin) (LinearMap.range T.mulVecLin)
  rw [←Matrix.rank,←Matrix.rank] at h2
  omega
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_proj_trace_rank
#print axioms B7ActualOldOriginalObsGauge.actual_projection_intersection_index
