import ActualSameTagRelevant
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker
open YM.CF.Tap YM.CF.Tap.Charged YM.CF.Haro
attribute [local instance] opCStarAlgebra
/-- No mixed projection or opposite-tag wing. -/
lemma groveSameSplit (j m:ℕ)(e:Even j)(p:4≤j)(ht:2≤m)(u b:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}(G:Ratio c f)(ho:Odd G.count.val)(T:Script Male)
    (s:Use j G.count @T)(M:Male)(I R:Cover→Pal)(k r:ℝ),0≤k→0≤r→
    ChargedMoments m I k→RailP m R r→∀ x:Single c,
    let V:=cwing b (fan G ho T j u M [])
    let F:=Vᵀ*love f (Rush.cart f (I+R))*V
    paidX (perk m x) (fun y:Single c=>F x y)≤
      C*(k/G.count.val+r*G.count.val):=by
  obtain ⟨C,hC,H⟩:=groveSame j m e p ht u b
  obtain ⟨D,hD,J⟩:=groveSameRelevant j m e p ht u b
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),
    fun {c f} G ho T s M I R k r hk hr hm hmR x=>?_⟩
  intro V F
  let FI:=Vᵀ*love f (Rush.cart f I)*V
  let FR:=Vᵀ*love f (Rush.cart f R)*V
  have hcart: Rush.cart f (I+R)=Rush.cart f I+Rush.cart f R:=by
    ext i j
    simp only [Rush.cart,Matrix.of_apply]
    have hx(z:Cover):Rush.wagon f (I+R) z i j=
        Rush.wagon f I z i j+Rush.wagon f R z i j:=by
      obtain ⟨x,i⟩:=i
      obtain ⟨y,j⟩:=j
      simp [Rush.wagon_app,mul_add]
    simp_rw [hx]
    exact (Rush.wagon_sum (readsP hm.rail) i j).tsum_add (Rush.wagon_sum (readsP hmR) i j)
  have he:F=FI+FR:=by unfold F FI FR;rw [hcart,map_add,Matrix.mul_add,Matrix.add_mul]
  rw [he]
  have hI:=H G ho T s M I k hk hm x
  have hR:=J G ho T s M R r hr hmR x
  refine (p_sum (H:=perk m x) (fun i=>by unfold perk;positivity) _ _).trans ?_
  refine (add_le_add hI hR).trans ?_
  have hL:0<(G.count.val:ℝ):=side_pos _
  have h1:C*k/(G.count.val:ℝ)≤max C D*k/(G.count.val:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hk) hL.le
  have h2:D*r*(G.count.val:ℝ)≤max C D*r*(G.count.val:ℝ):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hL.le
  exact (add_le_add h1 h2).trans_eq (by ring)
end YM.CF.Haro.Charged

namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open YM.CF.Tap YM.CF.Tap.Charged YM.CF.Haro
attribute [local instance] opCStarAlgebra
lemma sameThinSplit (j m:ℕ)(e:Even j)(p:4≤j)(h:2≤m)(tag:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}{ι:Type*}(S:ι→Male)(K:WG ι),
      (∀ i n,K i n 1=0)→∀ (i:ι)(G:Ratio c f)(ho:Odd G.count.val){t:ℝ}
      (Y:cro G t)(W:Meter TailB G t)(V:Meter Grave G t)
      (I A R:Cover→Pal)(k k' r:ℝ),0≤k'→0≤r→RailP m I k→
      projectedSame j (S i) tag I=A+R→ChargedMoments m A k'→RailP m R r→
      (∀ b,Along j G.count ho (Thread j) b (S i) G 1)→Y.val=1→
      fulfills G ho t (j:=j) S K i W V Y→∀ x:Single c,
      paidX (perk m x) (fun y=>finiteSame G Y W (love f (Rush.cart f I)) tag univ x y)
        ≤ C*(k'/G.count.val+r*G.count.val):=by
  obtain ⟨C,hC,H⟩:=groveSameSplit j m e p h (!tag) tag
  refine ⟨C,hC,fun {c f ι} S K q i G ho t Y W V I A R k k' r hk hr hI he hm hR a flat fv x=>?_⟩
  rw [sameHue j e (by omega) S K q i G ho Y W V _ tag a flat fv]
  rw [←projectedSame_cart j m (by omega) (S i) tag I k hI,he]
  exact H G ho (Thread j) (canUse j _ ho) (S i) A R k' r hk hr hm hR x

end YM.CF.Haro.Charged
