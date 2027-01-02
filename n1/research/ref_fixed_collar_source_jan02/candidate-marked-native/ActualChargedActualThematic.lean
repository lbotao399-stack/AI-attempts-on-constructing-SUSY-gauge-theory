import ActualChargedThematic
import ActualChargedSelectedRoot
import ActualSameTagGlobalPull
import ActualSameTagArea
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open YM.CF.Haro.Charged YM.CF.Haro YM.CF.Tap YM.CF.Tap.Charged
open YM.CF.Scree.EvenSource
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec Scree Skye RG
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic
open scoped Topology ContDiff BigOperators ComplexConjugate Classical Matrix
variable {N P B:Side}{G:Ratio (mid N B) (mid P B)}{t:ℝ}
lemma directSame_is_finite (T:Rill.Arch G t)(W:Meter TailB G t)(p:0<t)
    (b:Bool)(F:RegBudget (mid P B))(D:Finset (Hub (mid P B)))
    (J:Finset (Support (Domain P B))):
    directSame T W p b F D J =
      finiteSame G (bring p T) W (sameStackC F D b) b J:=rfl

lemma directSame_of_zero (T:Rill.Arch G t)(W:Meter TailB G t)(p:0<t)
    (b:Bool)(D:Finset (Hub (mid P B)))(J:Finset (Support (Domain P B))):
    directSame T W p b (0:RegBudget (mid P B)) D J=0:=by
  unfold directSame sameStack sameInput pulledSame
  have hz: (∑ i∈D,Matrix.of (fun u v:Single (mid P B)=>portB (0:FC (Dwell (mid P B))) (b,u) (b,v)))=0:=by
    apply sum_eq_zero
    intro i hi
    ext u v
    simp [portB,port_eq,crumb]
  rw [hz]
  simp

-- The actual selected short stack, same AP translations, prices and owners.
-- No arbitrary replacement of the full input array is permitted.
lemma actualDirectThemed (j m:ℕ)(ej:Even j)(vj:4≤j)(pm:2≤m)(tag:Bool):
    ∃ C:ℝ,0<C∧∀ {N P B:Side}{G:Ratio (mid N B) (mid P B)}{t:ℝ}
      {ι:Type*} (S:ι→Male)(K:WG ι),
      (∀ i n,K i n 1=0)→∀ (i:ι)
      (T:Rill.Arch G t)(ht:0<t)(ho:Odd G.count.val)
      (W:Meter TailB G t)(V:Meter Grave G t)
      (F:RegBudget (mid P B))(P1:BudgetPoint)(h v:ℝ)(L:ℕ),
      P1.power=m→0<h→0≤v→EvenIncX Ione.Utrue F P1 h v→
      (∀ b,Along j G.count ho (Thread j) b (S i) G 1)→
      (bring ht T).val=1→fulfills G ho t (j:=j) S K i W V (bring ht T)→
      ∀ {a b D rho:ℝ}{ν l:ℕ}
      (X:∀ i:TailB,Support (More (mid P B))→Toll (Iota G)),
      (∀ i E,Suite (badge _) (pinH G t true) (pinH G t false) E (X i E) (W i E))→
      (∀ i,incline (hall G t) ν rho (fun _=>D) b (X i))→
      0≤rho→3*a≤b→0<a→a≤1→0≤D→
      ∀ (J:Finset (Support (More (mid P B)))),(∀ E:Support (More (mid P B)),E∉J→l≤E.card)→
      ∀ (P0:BudgetPoint)(hp:P0.power=m)(d:ℕ)(x:Prism.Rock (mid N B)),
      let Λ:=((2:ℝ)^(m+1)*(16*v)/h^2)
      let k:=((4:ℝ)^m*Λ)
      ∑ y:Prism.Rock (mid N B),joinV (tariff P0 (posG x) h)
        (manifestSame d tag (directSame T W ht tag F (treeΘ P1 L) J) x y)≤
        ((stakeH d*h^2)*(flavor*(2*mintY m (a:=a)(C:=D) l*
           ((2:ℝ)^m*(Λ*mintY m (a:=a)(C:=D) 0))+
           C*k*G.count.val)))/2:=by
  obtain ⟨C,hC,H⟩:=sameThinSplit j m ej vj pm tag
  obtain ⟨C',hC',H'⟩:=projectedSame_rail j m (by omega)
  refine ⟨C*C',by positivity,?_⟩
  intro N P B G t ι S K hk0 i T ht ho W V F P1 h v L hp1 hh hv w hAlong hflat hV
  intro a b D rho ν l X hX hInc hρ hab ha ha1 hD J hJ P0 hp d x
  let F0:=sameStackC F (treeΘ P1 L) tag
  let I:=loft F0
  let Λ:ℝ:=(2:ℝ)^(m+1)*(16*v)/h^2
  let k:ℝ:=(4:ℝ)^m*Λ
  have hΛ:0≤Λ:=by unfold Λ;positivity
  have h0:0≤k:=by unfold k;positivity
  obtain ⟨hRead,hF,hRail,hRow⟩:=selectedSameSilver w L hh tag
  rw [hp1] at hRail hRow
  have hr:RailP m (projectedSame j (S i) tag I) (C'*k):=H' _ _ _ _ hRail
  have hz:ChargedMoments m (0:Cover→Pal) 0:=by
    refine ⟨fun u v=>?_,fun i j=>by simp,fun i j d=>by simp⟩
    unfold Cp
    simp only [Pi.zero_apply,Matrix.zero_apply,norm_zero,mul_zero]
    exact ⟨fun _=>le_rfl,summable_zero,by simp⟩
  have hd:projectedSame j (S i) tag I=0+projectedSame j (S i) tag I:=(zero_add _).symm
  rw [directSame_is_finite]
  let Q:=finiteSame G (bring ht T) W F0 tag J
  let Q0:=finiteSame G (bring ht T) W F0 tag univ
  let Ztail:=2*mintY m (a:=a)(C:=D) l*((2:ℝ)^m*(Λ*mintY m (a:=a)(C:=D) 0))
  have hG(u:Single (mid N B)):paidX (perk m u) (fun v=>Q0 u v)≤C*(C'*k*G.count.val):=by
    unfold Q0; rw [hF]
    simpa only [zero_div,zero_add] using H S K hk0 i G ho (bring ht T) W V I 0
      (projectedSame j (S i) tag I) k 0 (C'*k) zero_le_zero (by positivity)
      hRail hd hz hr hAlong hflat hV u
  have hT(u:Single (mid N B)):paidX (perk m u) (fun v=>Q u v-Q0 u v)≤Ztail:=
    sameWindy m G ho (bring ht T) W F0 tag hRow X hX hInc hρ hab ha ha1 hΛ hD J hJ u
  have hQ(u:Single (mid N B)):paidX (perk P0.power u) (fun v=>Q u v)≤Ztail+C*(C'*k*G.count.val):=by
    rw [hp,show (fun v=>Q u v)=(fun v=>Q u v-Q0 u v)+(fun v=>Q0 u v) from by ext v;simp]
    exact (p_sum (H:=perk m u) (fun i=>by unfold perk;positivity) _ _).trans
      (add_le_add (hT u) (hG u))
  have E:=sameMercy P0 Q _ h d tag hh.le hQ x
  simpa only [Ztail,mul_assoc] using E

end YM.CF.Oath.SameTag
