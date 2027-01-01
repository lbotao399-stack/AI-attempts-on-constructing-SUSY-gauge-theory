import ActualOldRegisteredDefectGaugeCore432

/-! Return actual full physical mismatch/defect bounds from the
proof-only common weak gauge to the original physical color
coordinates. Absolute row norm is not gauge invariant: pay at most
one fixed factor 3 for mismatch, a conservative 9 for defect. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 1000000
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S"=>actualOldDiagonalHistory432 steps
variable (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 gf U) (actualOldLocalGaugeField432 gf Ubar)
  (actualOldLocalGaugeField432 g W) (actualOldLocalGaugeField432 g Q) R


theorem actualOldNativeAdjointEntryAbs432(u:SU2)(a b:Fin 3):|Ad u a b|≤1:=by
  have h:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>M b b) (actualOldNativeAdjointRealLeft432 u)
  have hs:∑i:Fin 3,(Ad u i b)^2=1:=by simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply,if_true] using h
  have hle:(Ad u a b)^2≤1:=by
    rw [←hs]
    exact Finset.single_le_sum (f:=fun i:Fin 3=>(Ad u i b)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ a)
  exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hle) (by norm_num)

include hNM in
theorem actualOldRegisteredMismatchGaugeReturn432(q:C)(k:Fin 2)(E:ℝ)(hE:0≤E)
    (h:∀a:Fin 3,|((Y).Mᵀ*ᵥeAll (Y).eval) (q,k,a)-(Y).eval.coarse (q,k,a)|≤E)
    (a:Fin 3):
    |((X).Mᵀ*ᵥeAll (X).eval) (q,k,a)-(X).eval.coarse (q,k,a)|≤3*E:=by
  let x:=fun a:Fin 3=>((X).Mᵀ*ᵥeAll (X).eval) (q,k,a)-(X).eval.coarse (q,k,a)
  let y:=fun a:Fin 3=>((Y).Mᵀ*ᵥeAll (Y).eval) (q,k,a)-(Y).eval.coarse (q,k,a)
  have hy:y=Ad (g q.1)*ᵥx:=actualOldRegisteredMismatchGaugeColor432 steps step row hNM v U Ubar W Q R g q k
  have hx:x=(Ad (g q.1))ᵀ*ᵥy:=by rw [hy,Matrix.mulVec_mulVec,actualOldNativeAdjointRealLeft432,Matrix.one_mulVec]
  change |x a|≤_
  rw [hx,Matrix.mulVec,dotProduct]
  calc
    _≤∑b:Fin 3,|(Ad (g q.1))ᵀ a b*y b|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑b:Fin 3,E:=by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul,Matrix.transpose_apply]
      exact (mul_le_mul (actualOldNativeAdjointEntryAbs432 _ _ _) (h b) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _=3*E:=by simp [Finset.sum_const,nsmul_eq_mul]

include hNM in
theorem actualOldRegisteredDefectGaugeReturn432(q:C)(k:Fin 2)(E:ℝ)(hE:0≤E)
    (h:∀a:Fin 3,∑j:CC C,|defectMatrix (Y).eval (q,k,a) j|≤E)
    (a:Fin 3):
    ∑j:CC C,|defectMatrix (X).eval (q,k,a) j|≤9*E:=by
  have hb:∀q':C,∀l:Fin 2,
      (Matrix.of (fun a b=>defectMatrix (X).eval (q,k,a) (q',l,b)))=
      (Ad (g q.1))ᵀ*(Matrix.of (fun a b=>defectMatrix (Y).eval (q,k,a) (q',l,b)))*Ad (g q'.1):=by
    intro q' l
    rw [actualOldRegisteredDefectGaugeColor432 steps step row hNM v U Ubar W Q R g q q' k l]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,actualOldNativeAdjointRealLeft432,one_mul,
      Matrix.mul_assoc,actualOldNativeAdjointRealLeft432,mul_one]
  have hentry:∀q':C,∀l:Fin 2,∀b:Fin 3,
      |defectMatrix (X).eval (q,k,a) (q',l,b)|≤
        ∑i:Fin 3,∑j:Fin 3,|defectMatrix (Y).eval (q,k,i) (q',l,j)|:=by
    intro q' l b
    have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>M a b) (hb q' l)
    simp only [Matrix.of_apply] at he
    rw [he,Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    -- Expand inner finite color and use actual orthogonal-entry caps.
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Matrix.of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    simp only [abs_mul]
    have h1:=actualOldNativeAdjointEntryAbs432 (g q.1) j a
    have h2:=actualOldNativeAdjointEntryAbs432 (g q'.1) i b
    have hn:=abs_nonneg (defectMatrix (Y).eval (q,k,j) (q',l,i))
    nlinarith [mul_le_mul_of_nonneg_right h1 hn,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (Ad (g q.1) j a)) hn)]
  calc
    _=∑q':C,∑l:Fin 2,∑b:Fin 3,|defectMatrix (X).eval (q,k,a) (q',l,b)|:=by simp [Fintype.sum_prod_type]
    _≤∑q':C,∑l:Fin 2,∑b:Fin 3,∑i:Fin 3,∑j:Fin 3,
        |defectMatrix (Y).eval (q,k,i) (q',l,j)|:=by
      exact Finset.sum_le_sum (fun q' _=>Finset.sum_le_sum (fun l _=>Finset.sum_le_sum (fun b _=>hentry q' l b)))
    _=3*(∑i:Fin 3,∑j:CC C,|defectMatrix (Y).eval (q,k,i) j|):=by
      let f:=fun (q':C) (l:Fin 2) (i j:Fin 3)=>|defectMatrix (Y).eval (q,k,i) (q',l,j)|
      have hread (i:Fin 3): (∑j:CC C,f j.1 j.2.1 i j.2.2)=∑q':C,∑l:Fin 2,∑j:Fin 3,f q' l i j:=by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro q' _
        rw [Fintype.sum_prod_type]
      change (∑q':C,∑l:Fin 2,∑_:Fin 3,∑i:Fin 3,∑j:Fin 3,f q' l i j)=3*(∑i:Fin 3,∑j:CC C,f j.1 j.2.1 i j.2.2)
      simp_rw [hread]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      simp_rw [←Finset.mul_sum]
      congr 1
      calc
        (∑q':C,∑l:Fin 2,∑i:Fin 3,∑j:Fin 3,f q' l i j)=
            ∑q':C,∑i:Fin 3,∑l:Fin 2,∑j:Fin 3,f q' l i j:=by
          apply Finset.sum_congr rfl
          intro q' _
          exact Finset.sum_comm
        _=∑i:Fin 3,∑q':C,∑l:Fin 2,∑j:Fin 3,f q' l i j:=Finset.sum_comm
    _≤3*(∑i:Fin 3,E):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>h i)) (by norm_num)
    _=9*E:=by simp [Finset.sum_const,nsmul_eq_mul];ring

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointEntryAbs432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMismatchGaugeReturn432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredDefectGaugeReturn432
