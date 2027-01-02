import Step05ActualNativeLaurentShiftWeighted432

/-! Actual original evaluation of one independent momentum group at
one, represented as literal weighted grouping of all integral
exponents onto group-zero coordinates. The true fiber equals every
four-coordinate exponent, no dropped multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopNativeLaurentResetGroup432 {k:ℕ}(g:Fin k)(n:ActualStationaryLaurentExponent432 k):
    ActualStationaryLaurentExponent432 k:=fun r=>if r.1=g then 0 else n r

theorem rawTopNativeLaurentResetGroupLength432 {k:ℕ}(g:Fin k)(n:ActualStationaryLaurentExponent432 k):
    rawTopNativeLaurentLength432 (rawTopNativeLaurentResetGroup432 g n)≤rawTopNativeLaurentLength432 n:=by
  apply Finset.sum_le_sum
  intro r _
  unfold rawTopNativeLaurentResetGroup432
  split <;>simp

def rawTopNativeLaurentResetFiber432 {k:ℕ}(g:Fin k)(n:ActualStationaryLaurentExponent432 k)
    (hz:∀j:Fin 4,n (g,j)=0):
    (Fin 4→ℤ)≃{p:ActualStationaryLaurentExponent432 k//rawTopNativeLaurentResetGroup432 g p=n} where
  toFun w:=⟨fun r=>if r.1=g then w r.2 else n r,by
    funext r
    unfold rawTopNativeLaurentResetGroup432
    by_cases h:r.1=g
    · have he:r=(g,r.2):=Prod.ext h rfl
      rw [he]
      simp [hz r.2]
    · simp [h]⟩
  invFun p:=fun j=>p.val (g,j)
  left_inv w:=by funext j;simp
  right_inv p:=by
    apply Subtype.ext
    funext r
    by_cases h:r.1=g
    · have he:r=(g,r.2):=Prod.ext h rfl
      rw [he]
      simp
    · have he:=congrFun p.property r
      simp [rawTopNativeLaurentResetGroup432,h] at he
      simp [h,he]

theorem rawTopNativeActualTensorEvaluateGroupWeighted432 {k:ℕ}(g:Fin k)
    (C:ActualStationaryTensorExterior432 k)(η:ℝ)(hη:0≤η)
    (hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 (actualTensorEvaluateGroup432 g C) η:=by
  classical
  intro S
  let φ:=rawTopNativeLaurentResetGroup432 g
  let f:=fun n:ActualStationaryLaurentExponent432 k=>C n S
  have hW(n):rawTopNativeLaurentWeight432 η (φ n)≤rawTopNativeLaurentWeight432 η n:=by
    unfold rawTopNativeLaurentWeight432
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast rawTopNativeLaurentResetGroupLength432 g n) hη)
  have hs:Summable (fun n=>rawTopNativeLaurentWeight432 η (φ n)*|f n|):=
    Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (fun n=>mul_le_mul_of_nonneg_right (hW n) (abs_nonneg _)) (hC S)
  have hPush:=rawTopNativeWeightedCoverPushforward432 φ f (rawTopNativeLaurentWeight432 η)
    (rawTopNativeLaurentWeightOne432 η hη) hs
  have he(n:ActualStationaryLaurentExponent432 k):
      actualTensorEvaluateGroup432 g C n S=∑'p:ActualStationaryLaurentExponent432 k,if φ p=n then f p else 0:=by
    unfold actualTensorEvaluateGroup432
    by_cases hz:∀j:Fin 4,n (g,j)=0
    · rw [if_pos hz]
      have hsub:(∑'p:ActualStationaryLaurentExponent432 k,if φ p=n then f p else 0)=
        ∑'p:{p:ActualStationaryLaurentExponent432 k//φ p=n},f p.val:=by
        change _ = ∑'p:φ ⁻¹' {n},f p
        rw [tsum_subtype]
        apply tsum_congr
        intro p
        by_cases hp:φ p=n <;>simp [Set.indicator,hp]
      rw [hsub]
      exact (rawTopNativeLaurentResetFiber432 g n hz).tsum_eq (fun p=>f p.val)
    · rw [if_neg hz]
      symm
      have hp(p:ActualStationaryLaurentExponent432 k):φ p≠n:=by
        intro h
        apply hz
        intro j
        have he:=congrFun h (g,j)
        simpa [φ,rawTopNativeLaurentResetGroup432] using he.symm
      simp [hp]
  simpa only [he] using hPush.1

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentResetFiber432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualTensorEvaluateGroupWeighted432
