import OriginalActualRosterHeightCap432
noncomputable section
namespace U08Rect
open Matrix Equiv
open scoped BigOperators
variable {ι κ σ ξ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [DecidableEq σ] [Fintype ξ]

/-- Actual literal row index labels each occurrence separately. In the
    transposed matrix B the physical source occurrences are columns. -/
def multistartRows (B:(ι×Bool)→ξ→(κ×Bool)→ℂ):
    Matrix (κ×Bool) (ι×Bool) ℂ:=fun p q=>∑ t:ξ,B q t p

def pickedRows (B:(ι×Bool)→ξ→(κ×Bool)→ℂ)(t:(ι×Bool)→ξ):
    Matrix (κ×Bool) (ι×Bool) ℂ:=fun p q=>B q (t q) p

omit [Fintype κ] [DecidableEq κ] in
theorem actualDetMultistart (B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (f:(ι×Bool)→κ×Bool):
    det (of fun p q=>multistartRows B (f p) q)=
      ∑ t:(ι×Bool)→ξ,det (of fun p q=>pickedRows B t (f p) q):=by
  classical
  simp only [Matrix.det_apply',of_apply,multistartRows,pickedRows]
  simp_rw [Finset.prod_univ_sum (fun _=>Finset.univ),Fintype.piFinset_univ,Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem actualFiberMultistart (w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (f:(ι×Bool)→κ×Bool):
    fiberTerm w (multistartRows B) f= ∑ t:(ι×Bool)→ξ,fiberTerm w (pickedRows B t) f:=by
  classical
  simp only [fiberTerm,actualDetMultistart,Finset.sum_mul]

theorem actualModeMultistart (w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)
    (A:Finset (κ×Bool)):
    modeCoeff w (multistartRows B) A= ∑ t:(ι×Bool)→ξ,modeCoeff w (pickedRows B t) A:=by
  classical
  unfold modeCoeff
  simp_rw [actualFiberMultistart]
  rw [Finset.sum_comm,Finset.sum_div]

def heightCoeff (h:κ→σ)(w:κ→ℂ)(B:Matrix (κ×Bool) (ι×Bool) ℂ)(α:Multiset σ):ℂ:=
  ((actualKeys (ι:=ι) (κ:=κ)).filter (fun A=>pairedHeightKey h A=α)).sum (modeCoeff w B)

theorem actualHeightMultistart (h:κ→σ)(w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ)(α:Multiset σ):
    heightCoeff h w (multistartRows B) α=∑ t:(ι×Bool)→ξ,heightCoeff h w (pickedRows B t) α:=by
  classical
  unfold heightCoeff
  simp_rw [actualModeMultistart]
  exact Finset.sum_comm

def heightL1 (h:κ→σ)(w:κ→ℂ)(B:Matrix (κ×Bool) (ι×Bool) ℂ):ℝ:=
  ((actualKeys (ι:=ι) (κ:=κ)).image (pairedHeightKey h)).sum (fun α=>‖heightCoeff h w B α‖)

theorem actualGroupedMultistartL1 (h:κ→σ)(w:κ→ℂ)(B:(ι×Bool)→ξ→(κ×Bool)→ℂ):
    heightL1 h w (multistartRows B)≤∑ t:(ι×Bool)→ξ,heightL1 h w (pickedRows B t):=by
  classical
  unfold heightL1
  simp_rw [actualHeightMultistart]
  calc
    _≤((actualKeys (ι:=ι) (κ:=κ)).image (pairedHeightKey h)).sum
      (fun α=>∑ t:(ι×Bool)→ξ,‖heightCoeff h w (pickedRows B t) α‖) :=
       Finset.sum_le_sum (fun α _=>norm_sum_le _ _)
    _=_:=Finset.sum_comm

def signedDifference (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(q:ι×Bool)(t:ℕ)(p:κ×Bool):ℂ:=
  match t with
  | 0=>B q 0 p
  | t+1=>B q (t+1) p-B q t p

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem actualScalarStartTelescope (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(q:ι×Bool)(p:κ×Bool)(N:ℕ):
    (∑ t∈Finset.range (N+1),signedDifference B q t p)=B q N p:=by
  induction N with
  | zero=>simp [signedDifference]
  | succ N ih=>rw [Finset.sum_range_succ,ih];simp [signedDifference]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem actualRowStartTelescope (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(N:ℕ):
    multistartRows (ξ:=Fin (N+1)) (fun q t p=>signedDifference B q t.val p)=
      (of fun p q=>B q N p):=by
  ext p q
  change (∑ t:Fin (N+1),signedDifference B q t.val p)=B q N p
  exact (Fin.sum_univ_eq_sum_range (fun t:ℕ=>signedDifference B q t p) (N+1)).trans (actualScalarStartTelescope B q p N)

/-- The exact signed retained row, on every draw, has its fully grouped
whole-height absolute budget bounded by the finite sum of each multistart
assignment. This does not claim independent height selection per slot. -/
theorem actualRetainedGroupedTelescope (h:κ→σ)(w:κ→ℂ)
    (B:(ι×Bool)→ℕ→(κ×Bool)→ℂ)(N:ℕ):
    heightL1 h w (of fun p q=>B q N p)≤
      ∑ t:(ι×Bool)→Fin (N+1),
        heightL1 h w (pickedRows (fun q t p=>signedDifference B q t.val p) t):=by
  classical
  rw [←actualRowStartTelescope B N]
  exact actualGroupedMultistartL1 _ _ _


end U08Rect
end
#print axioms U08Rect.actualDetMultistart
#print axioms U08Rect.actualFiberMultistart
#print axioms U08Rect.actualModeMultistart
#print axioms U08Rect.actualHeightMultistart
#print axioms U08Rect.actualGroupedMultistartL1

#print axioms U08Rect.actualScalarStartTelescope
#print axioms U08Rect.actualRowStartTelescope
#print axioms U08Rect.actualRetainedGroupedTelescope
