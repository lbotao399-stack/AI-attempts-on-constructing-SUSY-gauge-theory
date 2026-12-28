import XuGap.EqualTime
noncomputable section
open Filter Topology
namespace XuGap
variable {D H ι:Type*} [AddCommGroup D] [Module ℂ D]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {E:EnergyPieces D H} {m n:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 (T:SeparatedFields ι E m C b) (S:ℕ→SeparatedFields ι E m C b)
 (A:ℕ→ι→Module.End ℂ D)
 (hc:0≤C)
 (hIn:∀ j:ℕ,∀ i:ι, SmoothApprox E
    (fun k:ℕ=>((S j).field i).smear (timeDilate timeLow (2^(k+firstShell n)))) (A j i))
 (hOut:∀ i:ι,∀ K:ℝ, SmoothApprox E (fun j=>((S j).field i).smear (timeDilate timeLow K))
    ((T.field i).smear (timeDilate timeLow K)))
 (l:List ι) (hl:l.Nodup) (a:EnergyInput E n)
include hc hIn hOut hl in
theorem actualSeparatedShapeLimit (V:H→L[ℂ]H) (hv:T.AtTimeZero l a V):
    ∃ U:ℕ→H→L[ℂ]H,
      (∀ j v,U j v=E.read n (((l.map fun i=>A j i).prod) (a.includeBand v)))∧
      Tendsto U atTop (𝓝 V):=by
  obtain ⟨r,M,_,hs⟩:=SeparatedFields.bound (E:=fun _ :ℕ=>E) S hc l hl
  obtain ⟨p,N,_,ht⟩:=SeparatedFields.bound (E:=fun _ :Unit=>E) (fun _=>T) hc l hl
  obtain ⟨V',_,hv'⟩:=ht () n a
  have hh:=T.zero_unique (T.zero_of_tail l a V' (N*(1+(n:ℝ))^p) hv') hv
  subst V'
  choose U hU using fun j=>hs j n a
  refine ⟨U,fun j v=>?_,?_⟩
  · have hS:SmoothApprox E (fun k:ℕ=>(S j).word timeLow l (2^(k+firstShell n)))
        ((l.map fun i=>A j i).prod):=by
      simp_rw [SeparatedFields.word_apply,SeparatedFields.smoothWord]
      exact smooth_product l _ _ (hIn j)
    obtain ⟨d,_,hd,he⟩:=hS.external a
    apply tendsto_nhds_unique ((S j).zero_of_tail l a _ (M*(1+(n:ℝ))^r) (hU j).2 v)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _=>norm_nonneg _) (fun k=>he k v) ?_
    simpa only [zero_mul] using hd.mul_const ‖v‖
  · apply equal_time_three_errors (M*(1+(n:ℝ))^r) (N*(1+(n:ℝ))^p)
      (A:=fun j k v=>E.read n ((S j).word timeLow l (2^(k+firstShell n)) (a.includeBand v)))
      (B:=fun k v=>E.read n (T.word timeLow l (2^(k+firstShell n)) (a.includeBand v)))
      (fun j=>(hU j).2) hv'
    intro k
    have hS:SmoothApprox E (fun j=>(S j).word timeLow l (2^(k+firstShell n)))
        (T.word timeLow l (2^(k+firstShell n))) :=by
      simp_rw [SeparatedFields.word_apply,SeparatedFields.smoothWord]
      exact smooth_product l _ _ (fun i=>hOut i _)
    obtain ⟨d,_,hd,he⟩:=hS.external a
    exact ⟨d,hd,he⟩
#print axioms XuGap.actualSeparatedShapeLimit
end XuGap
