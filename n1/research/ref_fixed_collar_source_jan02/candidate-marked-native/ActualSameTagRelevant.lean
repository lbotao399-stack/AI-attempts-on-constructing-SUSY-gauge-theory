import ActualSameTagThin
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace YM.CF.Tap.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker
open YM.CF.Tap
attribute [local instance] opCStarAlgebra
variable {ι:Type*}[Fintype ι][DecidableEq ι]{A:Cover→ℂ}{a m}{H:ι→ℝ}

lemma direct_stage_p {F:Cover→ι→ℂ}(p:Cp m A a)(u:∀ i,1≤H i)
    {B:ℝ}(v:∀ x,paidX H (F x)≤B*tweight m x)(z:0≤B):
    paidX H (fun i=>∑' x,A x*F x i)≤B*a:=by
  let P(x:Cover):=‖A x‖*(B*tweight m x)
  have he(x):P x=B*(tweight m x*‖A x‖):=by unfold P;ring
  have hp:Summable P:=funext he ▸ p.2.1.mul_left B
  let G(x:Cover)(i:ι):=A x*F x i
  have hT(x):paidX H (G x)≤P x:=by
    change paidX H (A x•F x)≤_
    rw [p_smul]
    exact mul_le_mul_of_nonneg_left (v x) (norm_nonneg _)
  let Q(x:Cover)(i:ι):=H i*‖G x i‖
  have hu(x i):0≤Q x i:=mul_nonneg (zero_le_one.trans (u i)) (norm_nonneg _)
  have hh(x i):Q x i≤P x:=(Finset.single_le_sum (fun i _=>hu x i) (mem_univ _)).trans (hT x)
  have hd(x i):‖G x i‖≤Q x i:=le_mul_of_one_le_left (norm_nonneg _) (u i)
  have hv(i):Summable (fun x=>‖G x i‖):=hp.of_nonneg_of_le (fun _=>norm_nonneg _) (fun x=>(hd x i).trans (hh x i))
  unfold paidX
  calc
    _ ≤ ∑ i,∑' x,Q x i:=by
      apply sum_le_sum
      intro i _
      unfold Q
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hv i)) (zero_le_one.trans (u i))
    _ ≤ ∑' x,P x:=by
      have hp'(i):Summable fun x=>Q x i:=(hv i).mul_left _
      rw [←Summable.tsum_finsetSum (fun i _=>hp' i)]
      exact (summable_sum (fun i _=>hp' i)).tsum_le_tsum hT hp
    _ ≤ _:=by simp_rw [funext he,tsum_mul_left];exact mul_le_mul_of_nonneg_left p.2.2 z
lemma general_charged_giant (j m:ℕ)(h:Even j)(v:4≤j)(p:2≤m)(u b:Bool):
    ∃ B:ℝ,0<B∧∀ {c f:Side}(G:Ratio c f)(w:Odd G.count.val)(T:Script Male),
    Use j G.count @T → ∀ (M:Male)(I:Cover→Pal)(k:ℝ),
    RailP m I k → ∀ x:Single f,
    let K:=love f (Rush.cart f I)*cwing b (fan G w T j u M [])
    paidX (streak G m x) (fun y:Single c=>K x y)≤ B*k*lace 0 G.count:=by
  obtain ⟨D,d,Y⟩:=lumpK j m h v u
  let l:=Fintype.card (coneA SU.Slot)
  refine ⟨D*l,by positivity,fun {c f} G w T s M I k Q x=>?_⟩
  obtain ⟨⟨x,a⟩,i⟩:=x
  intro K
  let z:Single f:=((x,a),i)
  let F:=fan G w T j u M []
  let V(b':coneA SU.Slot):Single f:=((x,b'.1),b'.2)
  let X(b':coneA SU.Slot)(y:Single c):=∑' q:Cover,I q (a,i) b'*
      (if b then star (pax G w T j u M (V b') [] q y)
       else pax G w T j u M (V b') [] q y)
  have hb(b':coneA SU.Slot)(q:Cover):
      paidX (streak G m z) (fun y=>if b then star (pax G w T j u M (V b') [] q y)
        else pax G w T j u M (V b') [] q y)≤ D*lace 0 G.count*tweight m q:=by
    have h:=Y G w T s M (V b') q [] (by simp)
    have hL:1≤oneF G:=by unfold oneF;exact_mod_cast G.count.property
    have hs:(Laurent.size q:ℝ)/oneF G≤Laurent.size q:=by
      exact div_le_self (Nat.cast_nonneg _) hL
    have htw:(1+(Laurent.size q:ℝ)/oneF G)^m≤tweight m q:=by
      unfold tweight
      gcongr
    have hp:=h.trans (mul_le_mul_of_nonneg_left htw (by unfold lace;positivity))
    cases b <;> simpa [paidX,streak,V,z,norm_star] using hp
  have hp(b'):paidX (streak G m z) (X b')≤ D*lace 0 G.count*k:=by
    apply direct_stage_p (Q (a,i) b')
      (fun y=>by unfold streak gum;exact one_le_pow₀ (by simp)) (hb b')
      (by unfold lace;positivity)
  have hm:(fun y:Single c=>K z y)=∑ b',X b':=by
    ext y
    simp only [Finset.sum_apply,X]
    change (love f (Rush.cart f I)*cwing b F) z y=_
    rw [mornY (cwing b F) I x (a,i) y k m Q]
    apply sum_congr rfl
    intro b' _
    apply tsum_congr
    intro q
    cases b <;> simp [pax,cwing,F,V,plot,star_mul,Rush.wind,Rush.fee_real]
  change paidX _ (fun y=> K z y)≤_
  rw [hm]
  have hR:∀ y,0≤ streak G m z y:=fun _=>streak_pos ..
  refine (show paidX (streak G m z) (∑ b',X b')≤∑ b',paidX (streak G m z) (X b') from ?_).trans
    ((sum_le_sum (fun b' _=>hp b')).trans_eq ?_)
  · unfold paidX
    rw [sum_comm]
    simp_rw [Finset.sum_apply]
    apply sum_le_sum
    intro y _
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (hR y)
  · simp [l]
    ring
end YM.CF.Tap.Charged
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker
open YM.CF.Tap YM.CF.Tap.Charged YM.CF.Haro
attribute [local instance] opCStarAlgebra
/-- No mixed projection or opposite-tag wing. -/
lemma groveSameRelevant (j m:ℕ)(e:Even j)(p:4≤j)(ht:2≤m)(u b:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}(G:Ratio c f)(ho:Odd G.count.val)(T:Script Male)
    (s:Use j G.count @T)(M:Male)(I:Cover→Pal)(k:ℝ),0≤k→RailP m I k→
    ∀ x:Single c,
    let V:=cwing b (fan G ho @T j u M [])
    let B:=Vᵀ*love f (Rush.cart f I)*V
    paidX (perk m x) (fun y:Single c=>B x y)≤ C*k*G.count.val:=by
  obtain ⟨a,U,v,c0,H⟩:=bluff j e (by omega) u
  obtain ⟨R,w,J⟩:=general_charged_giant j m e p ht u b
  let D:ℝ:= (max 1 ((a/(m+1))⁻¹))^m
  have hd:0<D:=by unfold D;positivity
  have hpoly(y:ℝ)(hy:0≤y):gum m y≤D*Real.exp (a*y):=by
    let r:=a/(m+1)
    have hr:0<r:=by positivity
    let F:=max 1 r⁻¹
    have hF:1≤F:=le_max_left ..
    have hY:y≤F*(r*y):=by
      rw [←mul_assoc]
      exact le_mul_of_one_le_left hy ((inv_le_iff_one_le_mul₀ hr).mp (le_max_right ..))
    have h₁:gum m y≤(F*Real.exp (r*y))^m:=by
      unfold gum
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hY,Real.add_one_le_exp (r*y),mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*y)) (show 0≤F by positivity),hF]) _
    refine h₁.trans ?_
    rw [mul_pow,←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_monotone
    unfold r
    field_simp
    nlinarith
  refine ⟨D*U*R,by positivity,fun {c f} G ho T s M I k hk Q x=>?_⟩
  intro V B
  let F:=fan G ho @T j u M []
  let Z:=love f (Rush.cart f I)*V
  have hn(i:Single f)(y:Single c):‖V i y‖=‖F i y‖:=by
    cases b <;> simp [V,F,cwing,Matrix.map_apply,norm_star]
  have hcol:∑ i:Single f,streak G m i x*‖V i x‖≤
      D*(U*((G.count.val:ℝ)^4*followV [] G.count)):=by
    simp_rw [hn]
    apply le_trans ?_ (mul_le_mul_of_nonneg_left ((H G ho @T s M).hip x) hd.le)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [←fan_s G ho @T j s e u M i x,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpoly (dish G i x) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hrow(i:Single f):paidX (streak G m i) (fun y:Single c=>Z i y)≤R*k*lace 0 G.count:=
    J G ho T s M I k Q i
  have hmul:B=Vᵀ*Z:=by unfold B Z;rw [Matrix.mul_assoc]
  rw [hmul]
  unfold paidX
  simp_rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i:Single f,(streak G m i x*‖V i x‖)*
       (∑ y:Single c,streak G m i y*‖Z i y‖):=by
       simp_rw [Finset.mul_sum]
       rw [sum_comm]
       apply sum_le_sum
       intro y _
       refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by unfold perk;positivity)).trans ?_
       rw [Finset.mul_sum]
       apply sum_le_sum
       intro i _
       rw [norm_mul,Matrix.transpose_apply]
       exact (mul_le_mul_of_nonneg_right (sting m G x y i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ ≤ ∑ i:Single f,(streak G m i x*‖V i x‖)*(R*k*lace 0 G.count):=by
       apply sum_le_sum
       intro i _
       exact mul_le_mul_of_nonneg_left (hrow i) (by positivity)
    _ ≤ (D*(U*((G.count.val:ℝ)^4*followV [] G.count)))*(R*k*lace 0 G.count):=by
       rw [←Finset.sum_mul]
       exact mul_le_mul_of_nonneg_right hcol (by unfold lace;positivity)
    _ = _:=by
       unfold followV lace
       have hL:0<(G.count.val:ℝ):=side_pos _
       field_simp
       rw [Real.sq_sqrt hL.le]
       ring

lemma groveSameMeasured (j m:ℕ)(e:Even j)(p:4≤j)(ht:2≤m)(u b:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}(G:Ratio c f)(ho:Odd G.count.val)(T:Script Male)
    (s:Use j G.count @T)(M:Male)(I R:Cover→Pal)(k q:ℝ),0≤k→
    ChargedMoments m I k→RailP m R (k*q^2)→∀ x:Single c,
    let V:=cwing b (fan G ho T j u M [])
    let F:=Vᵀ*love f (Rush.cart f (I+R))*V
    paidX (perk m x) (fun y:Single c=>F x y)≤
      C*k*((G.count.val:ℝ)⁻¹+G.count.val*q^2):=by
  obtain ⟨C,hC,H⟩:=groveSame j m e p ht u b
  obtain ⟨D,hD,J⟩:=groveSameRelevant j m e p ht u b
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),
    fun {c f} G ho T s M I R k q hk hm hmR x=>?_⟩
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
  have hR:=J G ho T s M R (k*q^2) (by positivity) hmR x
  refine (p_sum (H:=perk m x) (fun i=>by unfold perk;positivity) _ _).trans ?_
  refine (add_le_add hI hR).trans ?_
  have hL:0<(G.count.val:ℝ):=side_pos _
  have h1:C*k/(G.count.val:ℝ)≤max C D*k/(G.count.val:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hk) hL.le
  have h2:D*(k*q^2)*(G.count.val:ℝ)≤max C D*(k*q^2)*(G.count.val:ℝ):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hL.le
  exact (add_le_add h1 h2).trans_eq (by ring)
end YM.CF.Haro.Charged
