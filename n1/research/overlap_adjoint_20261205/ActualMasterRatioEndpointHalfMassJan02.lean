import ActualOldNativeRatioRootMassFromDegree432
import ActualOldNativeRatioOrderedMarkedInternalMass432
import ActualOldNativeSelectedCovarianceRowPrice432

/-! Original complete ordered linear/quadratic labels: actual endpoint
root half-price, not square-root of a signed summed coefficient.
Source-only until native replay. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped BigOperators Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]

def actualMasterSqrtAbsMatrixJan02(A:Matrix G G ℝ):Matrix G G ℝ:=fun i j=>Real.sqrt |A i j|

theorem actualMasterSqrtAbsChainJan02(A E:Matrix G G ℝ)(i j:G)(l:List G):
    Real.sqrt |actualRatioChain A E i j l|=
      actualOldNativePositiveRatioChain432 (actualMasterSqrtAbsMatrixJan02 A)
        (actualMasterSqrtAbsMatrixJan02 E) i j l:=by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    rw [actualRatioChain,abs_mul,abs_neg,Real.sqrt_mul (abs_nonneg _),ih,
      actualOldNativePositiveRatioChain432]
    rfl

theorem actualMasterSqrtAbsDegreeJan02(A E:Matrix G G ℝ)(n:ℕ)(i j:G):
    (∑x:G,∑p:Fin n→G,Real.sqrt |actualRatioChain A E i j (x::List.ofFn p)|)=
      ((actualMasterSqrtAbsMatrixJan02 E)^(n+1)*actualMasterSqrtAbsMatrixJan02 A) i j:=by
  have h:=actualOldNativeRatioPositiveOrderedSum432
    (actualMasterSqrtAbsMatrixJan02 A) (actualMasterSqrtAbsMatrixJan02 E) (n+1) i j
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>G)),Fintype.sum_prod_type] at h
  simp_rw [List.ofFn_succ] at h
  simpa only [actualMasterSqrtAbsChainJan02] using h

theorem actualMasterRatioQuadraticHalfDegreeJan02(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(i k:I)(n:ℕ):
    let E:=A*actualSymCovariance A O-1
    let D:=(actualMasterSqrtAbsMatrixJan02 E)^(n+1)*actualMasterSqrtAbsMatrixJan02 A
    let c:=Real.sqrt ‖β*(g:ℂ)^2/2‖
    (∑x:G,∑p:Fin n→G,ratioPrice A O j β g loc (.quadratic i k x (List.ofFn p)))=
      c*D (loc i) (loc k):=by
  intro E D c
  have ht(x:G)(p:Fin n→G):
      ratioPrice A O j β g loc (.quadratic i k x (List.ofFn p))=
        c*Real.sqrt |actualRatioChain A E (loc i) (loc k) (x::List.ofFn p)|:=by
    unfold ratioPrice ratioCoefficient c E
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.sqrt_mul (norm_nonneg _)]
  simp_rw [ht,←Finset.mul_sum,actualMasterSqrtAbsDegreeJan02]
  rfl

theorem actualMasterRatioEndpointHalfMassJan02(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)
    (p q:ℝ)(hp:0≤p)(hp1:p<1)(hq:0≤q)
    (hEr:rowCap (actualMasterSqrtAbsMatrixJan02 (A*actualSymCovariance A O-1)) p)
    (hEc:colCap (actualMasterSqrtAbsMatrixJan02 (A*actualSymCovariance A O-1)) p)
    (hAr:rowCap (actualMasterSqrtAbsMatrixJan02 A) q)
    (hAc:colCap (actualMasterSqrtAbsMatrixJan02 A) q)
    (F:Finset (RatioLabel G I))(i0:I):
    let c:=Real.sqrt ‖β*(g:ℂ)^2/2‖
    (∑l∈F,if i0∈ratioEndpoints l then ratioPrice A O j β g loc l else 0)≤
      ratioPrice A O j β g loc (.linear i0)+2*c*q*p/(1-p):=by
  classical
  intro c
  let f:=fun l:RatioLabel G I=>if i0∈ratioEndpoints l then ratioPrice A O j β g loc l else 0
  let E:=actualMasterSqrtAbsMatrixJan02 (A*actualSymCovariance A O-1)
  let B:=actualMasterSqrtAbsMatrixJan02 A
  let d:=fun n:ℕ=>2*c*q*p^(n+1)
  have hc:0≤c:=Real.sqrt_nonneg _
  have hf:∀l,0≤f l:=by intro l;unfold f ratioPrice;split <;> positivity
  have hlin:(∑i:I,f (.linear i))≤ratioPrice A O j β g loc (.linear i0):=by
    simp only [f,ratioEndpoints,List.mem_singleton]
    simp [eq_comm]
  have hDegree(n:ℕ):
      (∑i:I,∑k:I,∑x:G,∑u:Fin n→G,f (.quadratic i k x (List.ofFn u)))≤d n:=by
    let D:=E^(n+1)*B
    have hr:rowCap D (p^(n+1)*q):=
      actualAbsRowMul _ _ _ _ (by positivity) hq
        (actualOldNativeRatioPowerRowCap432 E p hp hEr (n+1)) hAr
    have hcol:colCap D (p^(n+1)*q):=
      actualAbsColMul _ _ _ _ (by positivity) hq
        (actualOldNativeRatioPowerColCap432 E p hp hEc (n+1)) hAc
    have hDrow:∀i:I,∑k:I,D (loc i) (loc k)≤p^(n+1)*q:=by
      intro i
      have h:=actualOldNativeSubmatrixRowPrice432 D (p^(n+1)*q) loc hr hcol
      exact (Finset.sum_le_sum (fun k _=>le_abs_self (D (loc i) (loc k)))).trans (h.1 i)
    have hDcol:∀k:I,∑i:I,D (loc i) (loc k)≤p^(n+1)*q:=by
      intro k
      have h:=actualOldNativeSubmatrixRowPrice432 D (p^(n+1)*q) loc hr hcol
      exact (Finset.sum_le_sum (fun i _=>le_abs_self (D (loc i) (loc k)))).trans (h.2 k)
    have hTerm(i k:I):
        (∑x:G,∑u:Fin n→G,f (.quadratic i k x (List.ofFn u)))≤
          c*((if i=i0 then D (loc i) (loc k) else 0)+
             (if k=i0 then D (loc i) (loc k) else 0)):=by
      have h:=actualMasterRatioQuadraticHalfDegreeJan02 A O j β g loc i k n
      change (∑x:G,∑u:Fin n→G,ratioPrice A O j β g loc (.quadratic i k x (List.ofFn u)))=
        c*D (loc i) (loc k) at h
      have hnon:0≤c*D (loc i) (loc k):=by
        rw [←h]
        exact Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun u _=>Real.sqrt_nonneg _
      by_cases hi:i=i0 <;> by_cases hk:k=i0
      · simp [f,ratioEndpoints,hi,hk,eq_comm] at h ⊢
        rw [h];linarith
      · simp [f,ratioEndpoints,hi,hk,eq_comm,h]
      · simp [f,ratioEndpoints,hi,hk,eq_comm,h]
      · simp [f,ratioEndpoints,hi,hk,eq_comm]
    have hLeft:(∑i:I,∑k:I,if i=i0 then D (loc i) (loc k) else 0)≤p^(n+1)*q:=by
      rw [Finset.sum_eq_single i0]
      · simpa using hDrow i0
      · intro i _ hi;simp [hi]
      · simp
    have hRight:(∑i:I,∑k:I,if k=i0 then D (loc i) (loc k) else 0)≤p^(n+1)*q:=by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i0]
      · simpa using hDcol i0
      · intro k _ hk;simp [hk]
      · simp
    calc
      _≤∑i:I,∑k:I,c*((if i=i0 then D (loc i) (loc k) else 0)+
                       (if k=i0 then D (loc i) (loc k) else 0)):=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun k _=>hTerm i k))
      _=c*((∑i:I,∑k:I,if i=i0 then D (loc i) (loc k) else 0)+
           (∑i:I,∑k:I,if k=i0 then D (loc i) (loc k) else 0)):=by
        simp_rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _≤c*(p^(n+1)*q+p^(n+1)*q):=mul_le_mul_of_nonneg_left (add_le_add hLeft hRight) hc
      _=d n:=by unfold d;ring
  have hGeom:Summable (fun n:ℕ=>p^n):=summable_geometric_of_lt_one hp hp1
  have hd:Summable d:=by
    simpa [d,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hGeom.mul_left (2*c*q*p)
  obtain ⟨hSum,hMass⟩:=actualOldNativeRatioRootMassFromDegree432 f hf _ d hd hlin hDegree
  have hfin:(∑l∈F,f l)≤∑'l,f l:=hSum.sum_le_tsum F (fun i _=>hf i)
  have hseries:(∑'n,d n)=2*c*q*p/(1-p):=by
    simp_rw [d,pow_succ]
    rw [show (fun n:ℕ=>2*c*q*(p^n*p))=fun n:ℕ=>(2*c*q*p)*p^n by funext n;ring,
      tsum_mul_left,tsum_geometric_of_lt_one hp hp1]
    ring
  exact hfin.trans (hMass.trans_eq (by rw [hseries]))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualMasterSqrtAbsChainJan02
#print axioms Step17Source.Occupied.Marked.actualMasterSqrtAbsDegreeJan02
#print axioms Step17Source.Occupied.Marked.actualMasterRatioQuadraticHalfDegreeJan02
#print axioms Step17Source.Occupied.Marked.actualMasterRatioEndpointHalfMassJan02
