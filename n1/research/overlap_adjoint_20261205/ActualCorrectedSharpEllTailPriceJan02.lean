import ActualCorrectedCurrentCompactLeafPricesJan02
import ActualSmallOneMayerBoundJan02

/-! Exact original relaxed-selector long ell column and pair
price. All distances refer to the actual registered lifted
column target, and the coefficient is the same native Fourier
coefficient as the physical raw long Mayer. The original
selector is tested once, before both columns. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualSharpEllColumnPriceJan02(F:FlatSymbol HistTwo HistTwo)(t rsel:ℝ)
    (p:RegisteredFace n)(q:ActualOldNativeEllColumn432):ℝ:=
  3*|actualPhysicalFourierCoefficient F q.1 p.2 q.2|*
    (t*Real.exp (registeredFaceDistance p (actualOldNativeEllColumnTarget432 p q)/rsel))

def actualSharpEllPairPriceJan02(F:FlatSymbol HistTwo HistTwo)(t rsel:ℝ)
    (p:RegisteredFace n)(q q':ActualOldNativeEllColumn432):ℝ:=
  (3/2)*actualSharpEllColumnPriceJan02 F t rsel p q*
    actualSharpEllColumnPriceJan02 F t rsel p q'

theorem actualSharpEllColumnPriceNonnegJan02(F:FlatSymbol HistTwo HistTwo)(t rsel:ℝ)
    (ht:0≤t)(p:RegisteredFace n)(q:ActualOldNativeEllColumn432):
    0≤actualSharpEllColumnPriceJan02 F t rsel p q:=by
  unfold actualSharpEllColumnPriceJan02
  positivity

theorem actualSharpEllColumnBoundJan02(F:FlatSymbol HistTwo HistTwo)(U:Config n)
    (t rsel:ℝ)(ht:0≤t)(p:RegisteredFace n)(q:ActualOldNativeEllColumn432)(a:Fin 3)
    (hkeep:actualOldNativeEllKeep432 U t rsel p=true)
    (hT:∀c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c|≤1):
    |actualOldNativeEllColumnValue432 F U p q a|≤actualSharpEllColumnPriceJan02 F t rsel p q:=by
  let b:=actualOldNativeEllColumnTarget432 p q
  let cap:=t*Real.exp (registeredFaceDistance p b/rsel)
  have hcap:0≤cap:=by dsimp [cap]; positivity
  have hch:chord (plaquetteGroup U b.1 (orderedFaceAxis b.2 0)
      (orderedFaceAxis b.2 1))≤cap:=by
    unfold actualOldNativeEllKeep432 at hkeep
    exact (retained_iff _ _ _ _ _).mp hkeep b
  unfold actualOldNativeEllColumnValue432 actualSharpEllColumnPriceJan02
  dsimp only
  rw [abs_mul]
  calc
    _≤|actualPhysicalFourierCoefficient F q.1 p.2 q.2|*
      ∑c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c*
        faceK U b.1 (orderedFaceAxis b.2 0) (orderedFaceAxis b.2 1) c|:=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _≤|actualPhysicalFourierCoefficient F q.1 p.2 q.2|*∑c:Fin 3,cap:=by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      have hk:|faceK U b.1 (orderedFaceAxis b.2 0) (orderedFaceAxis b.2 1) c|≤cap:=
        (curvatureAbs _ c).trans hch
      exact (mul_le_mul (hT c) hk (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _=_:=by simp [cap,b];ring

theorem actualSharpEllPairBoundJan02(F:FlatSymbol HistTwo HistTwo)(U:Config n)
    (t rsel:ℝ)(ht:0≤t)(p:RegisteredFace n)(q q':ActualOldNativeEllColumn432)
    (hT:∀a c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c|≤1)
    (hT':∀a c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q') a c|≤1):
    |actualOldNativeEllPair432 F U t rsel p q q'|≤actualSharpEllPairPriceJan02 F t rsel p q q':=by
  unfold actualOldNativeEllPair432 actualSharpEllPairPriceJan02
  split
  next hkeep=>
    rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have h:|∑a:Fin 3,actualOldNativeEllColumnValue432 F U p q a*
        actualOldNativeEllColumnValue432 F U p q' a|≤
        ∑a:Fin 3,actualSharpEllColumnPriceJan02 F t rsel p q*
          actualSharpEllColumnPriceJan02 F t rsel p q':=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (actualSharpEllColumnBoundJan02 F U t rsel ht p q a hkeep (hT a))
        (actualSharpEllColumnBoundJan02 F U t rsel ht p q' a hkeep (hT' a)) (abs_nonneg _)
        (actualSharpEllColumnPriceNonnegJan02 F t rsel ht p q)
    norm_num at h
    linarith
  next=>simp; unfold actualSharpEllColumnPriceJan02; positivity

/-- Tail reserve on the actual ordered pair, including
the both-excluded branch ONCE. Literal total lift length
already exceeds cut, so both independent actual column
prices can use the same stronger absolute path weight.
No additional volume or number of possible tail labels. -/
theorem actualSharpEllPairTailReserveJan02(F:FlatSymbol HistTwo HistTwo)(t rsel:ℝ)
    (ht:0≤t)(p:RegisteredFace n)(q q':ActualOldNativeEllColumn432)
    (cut:ℕ)(a:ℝ)(ha:0≤a)(hTail:actualOldNativeEllTail432 cut q q'):
    actualSharpEllPairPriceJan02 F t rsel p q q'≤
      (3/2:ℝ)*Real.exp (-a*cut)*
        (actualSharpEllColumnPriceJan02 F t rsel p q*
          Real.exp (a*(actualOldNativeEllColumnPath432 q).length))*
        (actualSharpEllColumnPriceJan02 F t rsel p q'*
          Real.exp (a*(actualOldNativeEllColumnPath432 q').length)):=by
  let x:=actualSharpEllColumnPriceJan02 F t rsel p q
  let y:=actualSharpEllColumnPriceJan02 F t rsel p q'
  have hx:=actualSharpEllColumnPriceNonnegJan02 F t rsel ht p q
  have hy:=actualSharpEllColumnPriceNonnegJan02 F t rsel ht p q'
  have hcut:(cut:ℝ)≤(actualOldNativeEllColumnPath432 q).length+
      (actualOldNativeEllColumnPath432 q').length:=by
    unfold actualOldNativeEllTail432 at hTail
    rcases hTail with h|h <;> exact_mod_cast (by omega:
      cut≤(actualOldNativeEllColumnPath432 q).length+
        (actualOldNativeEllColumnPath432 q').length)
  have he:1≤Real.exp (-a*cut+a*(actualOldNativeEllColumnPath432 q).length+
      a*(actualOldNativeEllColumnPath432 q').length):=by
    apply Real.one_le_exp
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hcut)]
  change (3/2:ℝ)*x*y≤_
  calc
    _≤(3/2:ℝ)*x*y*Real.exp (-a*cut+
        a*(actualOldNativeEllColumnPath432 q).length+
        a*(actualOldNativeEllColumnPath432 q').length):=
      le_mul_of_one_le_right (by positivity) he
    _=_:=by rw [Real.exp_add,Real.exp_add]; ring

/-- Complete finite actual kept tail population on one
physical p. The row is its literal actual Fourier/selector
weighted column sum; no arbitrary per-tail scalar cap.
The countable convergent version follows by monotone finite
sums with the same constant. -/
theorem actualSharpEllTailFiniteRowJan02(F:FlatSymbol HistTwo HistTwo)(t rsel:ℝ)
    (ht:0≤t)(p:RegisteredFace n)(Q:Finset ActualOldNativeEllColumn432)
    (cut:ℕ)(a W:ℝ)(ha:0≤a)(hW:0≤W)
    (hRow:(∑q∈Q,actualSharpEllColumnPriceJan02 F t rsel p q*
      Real.exp (a*(actualOldNativeEllColumnPath432 q).length))≤W):
    (∑q∈Q,∑q'∈Q,if actualOldNativeEllTail432 cut q q' then
      actualSharpEllPairPriceJan02 F t rsel p q q' else 0)≤
    (3/2:ℝ)*Real.exp (-a*cut)*W^2:=by
  classical
  let b:=fun q=>actualSharpEllColumnPriceJan02 F t rsel p q*
      Real.exp (a*(actualOldNativeEllColumnPath432 q).length)
  have hb:∀q,0≤b q:=fun q=>mul_nonneg
    (actualSharpEllColumnPriceNonnegJan02 F t rsel ht p q) (Real.exp_pos _).le
  have hsum:0≤∑q∈Q,b q:=Finset.sum_nonneg (fun q _=>hb q)
  calc
    _≤∑q∈Q,∑q'∈Q,(3/2:ℝ)*Real.exp (-a*cut)*b q*b q':=by
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro q' _
      split
      · exact actualSharpEllPairTailReserveJan02 F t rsel ht p q q' cut a ha ‹_›
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
          (hb q)) (hb q')
    _=(3/2:ℝ)*Real.exp (-a*cut)*(∑q∈Q,b q)^2:=by
      simp only [Finset.mul_sum,Finset.sum_mul,pow_two]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro q' _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (by nlinarith [hsum,hW,hRow])
      (by positivity)

end Step17Source.Occupied.Marked
