import ActualOrdinaryA0NativeX0MeanColumnCount432

/-! Native complete stationary X0 positive path occurrence
normalization. True rectangular pair labels and original ordered
J draw tuple count. Numerical physical read/source and curvature
signed closure remain original external imports. No new projected
matrix coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open NativeRectOccurrence
open scoped BigOperators
noncomputable section

abbrev ActualA0NativeRectPairRowPath432(n:ℕ)(a:ActualStationaryRectPoint432 n):Type:=
  Σ b:ActualStationaryRectPoint432 n,Σ π:FrameOrder,Σ i:Fin 4,
    ActualRectAxisOccurrence432 n a b i

theorem actualA0NativeRectAxisOccurrenceCardLe432(n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):
    Fintype.card (ActualRectAxisOccurrence432 n a b i)≤n-1:=by
  simp only [ActualRectAxisOccurrence432,Fintype.card_fin]
  unfold actualRectAxisDifference432
  have ha:=(a i).isLt
  have hb:=(b i).isLt
  omega

theorem actualA0NativeRectPairRowPathCount432(n:ℕ)(a:ActualStationaryRectPoint432 n):
    Fintype.card (ActualA0NativeRectPairRowPath432 n a)≤n^4*24*(4*(n-1)):=by
  simp only [ActualA0NativeRectPairRowPath432,Fintype.card_sigma]
  calc
    _≤∑b:ActualStationaryRectPoint432 n,∑π:FrameOrder,∑i:Fin 4,(n-1):=by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro π _
      exact Finset.sum_le_sum (fun i _=>actualA0NativeRectAxisOccurrenceCardLe432 n a b i)
    _=_:=by
      have hp:Fintype.card FrameOrder=24:=by norm_num [FrameOrder,Fintype.card_perm]
      simp [ActualStationaryRectPoint432,Fintype.card_fun,hp,nsmul_eq_mul,mul_assoc]

theorem actualA0NativeRectPairNormalizedRowMass432(n:ℕ)(h:0<n)(a:ActualStationaryRectPoint432 n):
    (Fintype.card (ActualA0NativeRectPairRowPath432 n a):ℝ)/((n:ℝ)^4*24)≤4*((n-1:ℕ):ℝ):=by
  have hn:0<(n:ℝ):=by exact_mod_cast h
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualA0NativeRectPairRowPath432 n a):ℝ)≤
      (n:ℝ)^4*24*(4*((n-1:ℕ):ℝ)):=by exact_mod_cast actualA0NativeRectPairRowPathCount432 n a
  exact hc.trans_eq (by ring)

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "n"=>(2*P+1:ℕ)
local notation "Q"=>(((2*P)/step.L+1)^4:ℕ)
local notation "Draw"=>ActualA0NativeStationaryDraw432 step

theorem actualA0NativeX0RootIncidenceCapBound432:Q≤(2*step.J+6)^4:=by
  unfold actualA0NativeStationaryPatchRadius432
  apply Nat.pow_le_pow_left
  have hL:=step.hL
  have h0:1≤(step.J+3)*step.L:=Nat.succ_le_of_lt (Nat.mul_pos (by omega) hL)
  have hA:2*((step.J+3)*step.L-1)<(2*step.J+6)*step.L:=by
    rw [show (2*step.J+6)*step.L=2*((step.J+3)*step.L) by ring]
    omega
  have hh:= (Nat.div_lt_iff_lt_mul hL).mpr hA
  omega

theorem actualA0NativeX0MeanPairRowPathCount432:
    Fintype.card (Σ d:Draw,ActualA0NativeRectPairRowPath432 n (actualA0NativeStationaryDrawMember432 step d))≤
      step.L^(4*step.J)*(n^4*24*(4*(n-1))):=by
  rw [Fintype.card_sigma]
  calc
    _≤∑d:Draw,n^4*24*(4*(n-1)):=Finset.sum_le_sum fun d _=>
      actualA0NativeRectPairRowPathCount432 n (actualA0NativeStationaryDrawMember432 step d)
    _=_:=by simp [ActualA0NativeStationaryDraw432,Fintype.card_fun,nsmul_eq_mul,←pow_mul]

theorem actualA0NativeX0MeanNormalizedRowBound432:
    (Fintype.card (Σ d:Draw,ActualA0NativeRectPairRowPath432 n (actualA0NativeStationaryDrawMember432 step d)):ℝ)/
      ((step.L:ℝ)^(4*step.J)*(n:ℝ)^4*24)≤4*((n-1:ℕ):ℝ):=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hn:0<(n:ℝ):=by positivity
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (Σ d:Draw,ActualA0NativeRectPairRowPath432 n (actualA0NativeStationaryDrawMember432 step d)):ℝ)≤
      (step.L:ℝ)^(4*step.J)*((n:ℝ)^4*24*(4*((n-1:ℕ):ℝ))):=by
      exact_mod_cast actualA0NativeX0MeanPairRowPathCount432 step
  exact hc.trans_eq (by ring)

theorem actualA0NativeX0CenteredNormalizedRowBound432(x:A0NativeSite432 N):
    (Fintype.card (ActualA0NativeRectPairRowPath432 n (actualA0NativeStationaryCentralMember432 step x)):ℝ)/((n:ℝ)^4*24)+
    (Fintype.card (Σ d:Draw,ActualA0NativeRectPairRowPath432 n (actualA0NativeStationaryDrawMember432 step d)):ℝ)/
      ((step.L:ℝ)^(4*step.J)*(n:ℝ)^4*24)≤8*((n-1:ℕ):ℝ):=by
  have h1:=actualA0NativeRectPairNormalizedRowMass432 n (by omega) (actualA0NativeStationaryCentralMember432 step x)
  have h2:=actualA0NativeX0MeanNormalizedRowBound432 step
  linarith

include hNM

theorem actualA0NativeX0CenteredNormalizedColumnBound432(hJ:0<step.J)(i:Fin 4)(e:A0NativeSite432 N):
    (Fintype.card (ActualA0NativeX0FirstPathHit432 (M:=M) step i e):ℝ)/((n:ℝ)^4*24)+
    (Fintype.card (ActualA0NativeX0MeanPathHit432 (M:=M) step i e):ℝ)/
      ((n:ℝ)^4*24*(step.L:ℝ)^(4*step.J))≤2*(n:ℝ)*((2*step.J+6:ℕ):ℝ)^4:=by
  have h1:=actualA0NativeX0FirstNormalizedColumnBound432 step hNM i e
  have h2:=actualA0NativeX0MeanNormalizedColumnBound432 step hNM hJ i e
  have hQ:(Q:ℝ)≤((2*step.J+6:ℕ):ℝ)^4:=by exact_mod_cast actualA0NativeX0RootIncidenceCapBound432 step
  have hn:0≤(n:ℝ):=by positivity
  push_cast at *
  linarith [mul_le_mul_of_nonneg_left hQ hn]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeRectPairNormalizedRowMass432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0MeanNormalizedRowBound432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0CenteredNormalizedRowBound432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0CenteredNormalizedColumnBound432
