import ActualOldNativeInputCarryBoundedDefect432
import ActualOldNativeInputRoughMismatch432

/-! Split actual raw physical vector at the physical chord, before
transported ell or ellc; their linear responses retain the same
matrix rows. The small contribution costs only O(t²) with actual
carry and weighted row prices. Large remainder not discarded. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
local instance(p:Prop):Decidable p:=Classical.propDecidable p
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq C]
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Inp" => Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)

def actualOldNativeSmallCurvature432 (s:ℝ)(g:SU2)(a:Fin 3):ℝ:=
  if chord g≤s then curvature g a else 0

theorem actualOldNativeSmallCurvatureAbs432 (s:ℝ)(hs:0≤s)(g:SU2)(a:Fin 3):
    |actualOldNativeSmallCurvature432 s g a|≤s:=by
  unfold actualOldNativeSmallCurvature432
  split
  next h =>
    have h1:(curvature g a)^2≤∑j:Fin 3,(curvature g j)^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg (curvature g j)) (Finset.mem_univ a)
    have h2:=h1.trans (curvature_chord_le g)
    exact (abs_le_of_sq_le_sq h2 (by unfold chord;positivity)).trans h
  next _=>simpa

def actualOldNativeSmallE432 (X:Inp)(t u:ℝ):InputRow F B→ℝ:=
  Sum.elim
    (fun p=>if p.2.1=0 then Real.sqrt X.cd*actualOldNativeSmallCurvature432 t (X.fineGroup p.1) p.2.2
      else (X.ell*ᵥfun p:F×Fin 3=>actualOldNativeSmallCurvature432 t (X.fineGroup p.1) p.2) (p.1,p.2.2))
    (fun b=>Real.sqrt X.κ*actualOldNativeSmallCurvature432 u (X.noiseGroup b.1) b.2)

def actualOldNativeSmallCoarse432 (X:Inp)(s:ℝ):CC C→ℝ:=
  fun q=>if q.2.1=0 then Real.sqrt X.cdc*actualOldNativeSmallCurvature432 s (X.coarseGroup q.1) q.2.2
    else (X.ellc*ᵥfun q:C×Fin 3=>actualOldNativeSmallCurvature432 s (X.coarseGroup q.1) q.2) (q.1,q.2.2)

def actualOldNativeSmallMismatch432 (X:Inp)(t u s:ℝ)(q:C):ℝ:=
  ∑i:Fin 2,∑a:Fin 3,carry X.eval (q,i,a)*
    ((X.Mᵀ*ᵥactualOldNativeSmallE432 X t u) (q,i,a)-actualOldNativeSmallCoarse432 X s (q,i,a))

def actualOldNativeLargeMismatch432 (X:Inp)(t u s:ℝ)(q:C):ℝ:=
  ∑i:Fin 2,∑a:Fin 3,carry X.eval (q,i,a)*
    ((X.Mᵀ*ᵥfun p=>eAll X.eval p-actualOldNativeSmallE432 X t u p) (q,i,a)-
     (X.eval.coarse (q,i,a)-actualOldNativeSmallCoarse432 X s (q,i,a)))

theorem actualOldNativeMismatchSplit432 (X:Inp)(t u s:ℝ)(q:C):
    mismatchEnergy X.eval q=actualOldNativeSmallMismatch432 X t u s q+
      actualOldNativeLargeMismatch432 X t u s q:=by
  unfold mismatchEnergy actualOldNativeSmallMismatch432 actualOldNativeLargeMismatch432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change carry X.eval (q,i,a)*((X.Mᵀ*ᵥeAll X.eval) (q,i,a)-X.eval.coarse (q,i,a))=_
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

theorem actualOldNativeMatrixAbsoluteRowBound432 {I J:Type}[Fintype J]
    (A:Matrix I J ℝ)(f:J→ℝ)(s H:ℝ)(hs:0≤s)
    (hf:∀j,|f j|≤s)(i:I)(hH:∑j,|A i j|≤H):
    |(A*ᵥf) i|≤H*s:=by
  change |∑j,A i j*f j|≤_
  calc
    _≤∑j,|A i j*f j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j,|A i j| * s:=Finset.sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _))
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hH hs

theorem actualOldNativeSmallEAbs432 (X:Inp)(t u Ke:ℝ)(ht:0≤t)(hu:0≤u)(hKe:0≤Ke)
    (he:∀i:F×Fin 3,∑j:F×Fin 3,|X.ell i j|≤Ke)(p:InputRow F B):
    |actualOldNativeSmallE432 X t u p|≤(Real.sqrt X.cd+Ke)*t+Real.sqrt X.κ*u:=by
  cases p with
  | inl p =>
    unfold actualOldNativeSmallE432
    simp only [Sum.elim_inl]
    split
    · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hh:=mul_le_mul_of_nonneg_left (actualOldNativeSmallCurvatureAbs432 t ht (X.fineGroup p.1) p.2.2) (Real.sqrt_nonneg X.cd)
      nlinarith [mul_nonneg hKe ht,mul_nonneg (Real.sqrt_nonneg X.κ) hu]
    · have hh:=actualOldNativeMatrixAbsoluteRowBound432 X.ell
        (fun p:F×Fin 3=>actualOldNativeSmallCurvature432 t (X.fineGroup p.1) p.2) t Ke ht
        (fun p=>actualOldNativeSmallCurvatureAbs432 t ht _ _) (p.1,p.2.2) (he _)
      exact hh.trans (by nlinarith [mul_nonneg (Real.sqrt_nonneg X.cd) ht,mul_nonneg (Real.sqrt_nonneg X.κ) hu])
  | inr p=>
    unfold actualOldNativeSmallE432
    simp only [Sum.elim_inr,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh:=mul_le_mul_of_nonneg_left (actualOldNativeSmallCurvatureAbs432 u hu (X.noiseGroup p.1) p.2) (Real.sqrt_nonneg X.κ)
    exact hh.trans (by nlinarith [mul_nonneg (Real.sqrt_nonneg X.cd) ht,mul_nonneg hKe ht])

theorem actualOldNativeSmallCoarseAbs432 (X:Inp)(s Kc:ℝ)(hs:0≤s)(hKc:0≤Kc)
    (hc:∀i:C×Fin 3,∑j:C×Fin 3,|X.ellc i j|≤Kc)(q:CC C):
    |actualOldNativeSmallCoarse432 X s q|≤(Real.sqrt X.cdc+Kc)*s:=by
  unfold actualOldNativeSmallCoarse432
  split
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh:=mul_le_mul_of_nonneg_left (actualOldNativeSmallCurvatureAbs432 s hs (X.coarseGroup q.1) q.2.2) (Real.sqrt_nonneg X.cdc)
    exact hh.trans (by nlinarith [mul_nonneg hKc hs])
  · have hh:=actualOldNativeMatrixAbsoluteRowBound432 X.ellc
        (fun p:C×Fin 3=>actualOldNativeSmallCurvature432 s (X.coarseGroup p.1) p.2) s Kc hs
        (fun p=>actualOldNativeSmallCurvatureAbs432 s hs _ _) (q.1,q.2.2) (hc _)
    exact hh.trans (by nlinarith [mul_nonneg (Real.sqrt_nonneg X.cdc) hs])

theorem actualOldNativeSmallMismatchAbs432 (X:Inp)(t u s Ke Kc Cm B0:ℝ)
    (ht:0≤t)(hu:0≤u)(hs:0≤s)(hKe:0≤Ke)(hKc:0≤Kc)(hCm:0≤Cm)(hB:0≤B0)
    (he:∀i:F×Fin 3,∑j:F×Fin 3,|X.ell i j|≤Ke)
    (hc:∀i:C×Fin 3,∑j:C×Fin 3,|X.ellc i j|≤Kc)
    (hM:∀q:CC C,∑p:InputRow F B,|X.M p q|≤Cm)
    (hCarry:∀q:CC C,|carry X.eval q|≤B0)(q:C):
    |actualOldNativeSmallMismatch432 X t u s q|≤
      6*B0*(Cm*((Real.sqrt X.cd+Ke)*t+Real.sqrt X.κ*u)+(Real.sqrt X.cdc+Kc)*s):=by
  let P:=Cm*((Real.sqrt X.cd+Ke)*t+Real.sqrt X.κ*u)+(Real.sqrt X.cdc+Kc)*s
  have hP:0≤P:=by dsimp [P];positivity
  have hOne (z:CC C):|(X.Mᵀ*ᵥactualOldNativeSmallE432 X t u) z-actualOldNativeSmallCoarse432 X s z|≤P:=by
    have hm:=actualOldNativeMatrixAbsoluteRowBound432 X.Mᵀ (actualOldNativeSmallE432 X t u)
      ((Real.sqrt X.cd+Ke)*t+Real.sqrt X.κ*u) Cm (by positivity)
      (fun p=>actualOldNativeSmallEAbs432 X t u Ke ht hu hKe he p) z (hM z)
    exact (abs_sub _ _).trans (add_le_add hm (actualOldNativeSmallCoarseAbs432 X s Kc hs hKc hc z))
  unfold actualOldNativeSmallMismatch432
  calc
    _≤∑i:Fin 2,|∑a:Fin 3,carry X.eval (q,i,a)*
      ((X.Mᵀ*ᵥactualOldNativeSmallE432 X t u) (q,i,a)-actualOldNativeSmallCoarse432 X s (q,i,a))|:=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 2,∑a:Fin 3,|carry X.eval (q,i,a)*
      ((X.Mᵀ*ᵥactualOldNativeSmallE432 X t u) (q,i,a)-actualOldNativeSmallCoarse432 X s (q,i,a))|:=
        Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑i:Fin 2,∑a:Fin 3,B0*P:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun a _=>by
      rw [abs_mul];exact mul_le_mul (hCarry _) (hOne _) (abs_nonneg _) hB))
    _=_:=by simp [P];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchSplit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmallMismatchAbs432
