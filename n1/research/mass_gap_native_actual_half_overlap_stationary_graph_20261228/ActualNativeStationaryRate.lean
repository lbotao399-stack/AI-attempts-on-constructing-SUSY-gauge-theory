import XuGap.ActualNativeStationaryRows
import XuGap.ActualNativePhysicalSignMatrix
namespace XuGap.ActualNativeStationaryRate
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualNativeStationaryRows XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
variable {α:Type*}

theorem torusNatDist_four_of_lift (n:ℕ) [NeZero n] (x y:Site n)
    (r:ActualNativeHaarWeights.Index) (R:ℕ) (hshift:torusShift n x r=y)
    (hR:∀ i,(r i).natAbs≤R): torusNatDist n x y≤4*R:=by
  refine (torusNatDist_le n x y r hshift).trans ?_
  unfold indexNatLength
  calc
    _≤∑ _i:Fin 4,R:=Finset.sum_le_sum (fun i _=>hR i)
    _=_:=by simp

theorem stationary_weight_reserve (n:ℕ) [NeZero n] (a c:ℝ) (_ha:0≤a) (hc:0≤c) (hcA:8*c≤a)
    (i j:FullIndex n) (r:ℕ) (hr:torusNatDist n i.1 j.1≤4*r):
    torusWeight n c i.1 j.1*Real.exp ((a/2)*r)≤Real.exp (a*r):=by
  unfold torusWeight
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hrad: (torusNatDist n i.1 j.1:ℝ)≤4*(r:ℝ):=by exact_mod_cast hr
  have ht:=mul_le_mul_of_nonneg_left hrad hc
  have hs:=mul_le_mul_of_nonneg_right hcA (show (0:ℝ)≤r by positivity)
  nlinarith

theorem native_stationary_row_rate (n:ℕ) [NeZero n]
    (R:FullIndex n→FullIndex n→Finset α) (t:FullIndex n→FullIndex n→α→RowTerm)
    (ε B a c A:ℝ) (hε:0≤ε) (hε1:ε≤1) (hB:1≤B) (ha:0≤a) (hc:0≤c) (hcA:8*c≤a)
    (hf:∀ i j l,‖(t i j l).first‖≤ (if (t i j l).winding then B else ε))
    (hs:∀ i j l z,(t i j l).second=some z→‖z‖≤ (if (t i j l).winding then B else ε))
    (hwind:∀ i j l,(t i j l).winding=true→n≤(t i j l).radius)
    (hrad:∀ i j l,torusNatDist n i.1 j.1≤4*(t i j l).radius)
    (hAr:∀ i,∑ j,∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius)≤A)
    (hAc:∀ j,∑ i,∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius)≤A):
    rowBound (fun i j=>torusWeight n c i.1 j.1) (stationaryRows R t) (A*(ε+B^2*Real.exp (-(a/2)*n))) ∧
    colBound (fun i j=>torusWeight n c i.1 j.1) (stationaryRows R t) (A*(ε+B^2*Real.exp (-(a/2)*n))):=by
  let w (i j:FullIndex n):ℝ:=torusWeight n c i.1 j.1
  have hw (i j:FullIndex n):0≤w i j:=zero_le_one.trans (torusWeight_ge n c hc i.1 j.1)
  have hsum (i j:FullIndex n):w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp ((a/2)*(t i j l).radius)≤
    ∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    calc
      _=‖(t i j l).coef‖*(w i j*Real.exp ((a/2)*(t i j l).radius)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (stationary_weight_reserve n a c ha hc hcA i j _ (hrad i j l)) (norm_nonneg _)
  have hr (i:FullIndex n):∑ j,w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp ((a/2)*(t i j l).radius)≤A:=
    (Finset.sum_le_sum (fun j _=>hsum i j)).trans (hAr i)
  have hcol (j:FullIndex n):∑ i,w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp ((a/2)*(t i j l).radius)≤A:=
    (Finset.sum_le_sum (fun i _=>hsum i j)).trans (hAc j)
  exact ⟨stationaryRows_row w hw R t ε B (a/2) A n hε hε1 hB (by positivity) hf hs hwind hr,
    stationaryRows_col w hw R t ε B (a/2) A n hε hε1 hB (by positivity) hf hs hwind hcol⟩

end
end XuGap.ActualNativeStationaryRate
#print axioms XuGap.ActualNativeStationaryRate.stationary_weight_reserve
#print axioms XuGap.ActualNativeStationaryRate.native_stationary_row_rate
#print axioms XuGap.ActualNativeStationaryRate.torusNatDist_four_of_lift
