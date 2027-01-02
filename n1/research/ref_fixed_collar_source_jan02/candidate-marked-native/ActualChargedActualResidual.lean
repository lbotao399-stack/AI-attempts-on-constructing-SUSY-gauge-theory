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

lemma actualDirectThemedResidual (j m:ℕ)(ej:Even j)(vj:4≤j)(pm:2≤m)(tag:Bool):
    ∃ C:ℝ,0<C∧∀ {N P B:Side}{G:Ratio (mid N B) (mid P B)}{t:ℝ}
      {ι:Type*} (S:ι→Male)(K:WG ι),
      (∀ i n,K i n 1=0)→∀ (i:ι)
      (T:Rill.Arch G t)(ht:0<t)(ho:Odd G.count.val)
      (W:Meter TailB G t)(V:Meter Grave G t)
      (F:RegBudget (mid P B))(P1:BudgetPoint)(h v q C0:ℝ)(L:ℕ),
      P1.power=m→0<h→0≤v→EvenIncX Ione.Utrue F P1 h v→
      0<C0→0≤q→q≤Real.exp (-(G.count.val:ℝ))→
      (let I:=loft (sameStackC F (treeΘ P1 L) tag)
       let k:=((4:ℝ)^m*((2:ℝ)^(m+1)*(16*v)/h^2))
       ∃ A R:Cover→Pal,
         projectedSame j (S i) tag I=A+R ∧
         ChargedMoments m A (C0*k) ∧ RailP m R (C0*q^2*k))→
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
           C*C0*k/(G.count.val:ℝ))))/2:=by
  obtain ⟨C,hC,H⟩:=sameThinSplit j m ej vj pm tag
  refine ⟨2*C,by positivity,?_⟩
  intro N P B G t ι S K hk0 i T ht ho W V F P1 h v q C0 L hp1 hh hv w hC0 hq hqsmall hsplit hAlong hflat hV
  intro a b D rho ν l X hX hInc hρ hab ha ha1 hD J hJ P0 hp d x
  let F0:=sameStackC F (treeΘ P1 L) tag
  let I:=loft F0
  let Λ:ℝ:=(2:ℝ)^(m+1)*(16*v)/h^2
  let k:ℝ:=(4:ℝ)^m*Λ
  have hΛ:0≤Λ:=by unfold Λ;positivity
  have h0:0≤k:=by unfold k;positivity
  obtain ⟨hRead,hF,hRail,hRow⟩:=selectedSameSilver w L hh tag
  rw [hp1] at hRail hRow
  obtain ⟨A,R,hDsplit,hA,hR⟩:=hsplit
  have hcount:0<(G.count.val:ℝ):=by positivity
  have hqL:q*(G.count.val:ℝ)≤1:=by
    calc
      _≤Real.exp (-(G.count.val:ℝ))*(G.count.val:ℝ):=
        mul_le_mul_of_nonneg_right hqsmall hcount.le
      _=(G.count.val:ℝ)/Real.exp (G.count.val:ℝ):=by rw [Real.exp_neg,div_eq_mul_inv,mul_comm]
      _≤1:=(div_le_one (Real.exp_pos _)).mpr
        ((le_add_of_nonneg_left zero_le_one).trans (Real.add_one_le_exp _))
  have htail:C0*q^2*k*(G.count.val:ℝ)≤C0*k/(G.count.val:ℝ):=by
    apply (le_div_iff₀ hcount).mpr
    have hs:(q*(G.count.val:ℝ))^2≤1:=by
      simpa using pow_le_pow_left₀ (mul_nonneg hq hcount.le) hqL 2
    calc
      _=C0*k*(q*(G.count.val:ℝ))^2:=by ring
      _≤C0*k*1:=mul_le_mul_of_nonneg_left hs (mul_nonneg hC0.le h0)
      _=_:=mul_one _
  rw [directSame_is_finite]
  let Q:=finiteSame G (bring ht T) W F0 tag J
  let Q0:=finiteSame G (bring ht T) W F0 tag univ
  let Ztail:=2*mintY m (a:=a)(C:=D) l*((2:ℝ)^m*(Λ*mintY m (a:=a)(C:=D) 0))
  have hG(u:Single (mid N B)):paidX (perk m u) (fun v=>Q0 u v)≤
      2*C*C0*k/(G.count.val:ℝ):=by
    unfold Q0
    rw [hF]
    have H0:=H S K hk0 i G ho (bring ht T) W V I A R k (C0*k) (C0*q^2*k)
      (by positivity) (by positivity) hRail hDsplit hA hR hAlong hflat hV u
    exact H0.trans (by
      calc
        C*(C0*k/(G.count.val:ℝ)+C0*q^2*k*(G.count.val:ℝ))
            ≤C*(C0*k/(G.count.val:ℝ)+C0*k/(G.count.val:ℝ)):=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) hC.le
        _=2*C*C0*k/(G.count.val:ℝ):=by ring)
  have hT(u:Single (mid N B)):paidX (perk m u) (fun v=>Q u v-Q0 u v)≤Ztail:=
    sameWindy m G ho (bring ht T) W F0 tag hRow X hX hInc hρ hab ha ha1 hΛ hD J hJ u
  have hQ(u:Single (mid N B)):paidX (perk P0.power u) (fun v=>Q u v)≤Ztail+2*C*C0*k/(G.count.val:ℝ):=by
    rw [hp,show (fun v=>Q u v)=(fun v=>Q u v-Q0 u v)+(fun v=>Q0 u v) from by ext v;simp]
    exact (p_sum (H:=perk m u) (fun i=>by unfold perk;positivity) _ _).trans
      (add_le_add (hT u) (hG u))
  have E:=sameMercy P0 Q _ h d tag hh.le hQ x
  simpa only [Ztail,mul_assoc] using E


end YM.CF.Oath.SameTag
