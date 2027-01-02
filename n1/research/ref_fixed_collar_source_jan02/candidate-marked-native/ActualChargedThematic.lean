import ActualChargedSelectedRoot
import ActualSameTagMercy
import ActualSameTagFullRow
/-! Actual equal-tag ordinary flat return budget, including native support
truncation. All original row/wing/owner variables retained. Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open YM.CF.Haro.Charged YM.CF.Haro YM.CF.Tap YM.CF.Tap.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec Scree Skye RG
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic
variable {N P B:Side}
lemma themedSame (j m:ℕ)(ej:Even j)(vj:4≤j)(pm:2≤m)(tag:Bool):
    ∃ C:ℝ,0<C∧∀ {ι:Type*} (S:ι→Male)(K:WG ι),
      (∀ i n,K i n 1=0)→∀ (i:ι)
      (G:Ratio (mid N B) (mid P B))(ho:Odd G.count.val){t:ℝ}
      (Y:cro G t)(W:Meter TailB G t)(V:Meter Grave G t)
      (F:Op (Single (mid P B)))(I A R:Cover→Pal)(k k' r Λ:ℝ),
      0≤k'→0≤r→0≤Λ→RailP m I k→F=love _ (Rush.cart _ I)→
      (∀ x,paidX (perk m x) (fun y=>F x y)≤Λ)→
      projectedSame j (S i) tag I=A+R→ChargedMoments m A k'→RailP m R r→
      (∀ b,Along j G.count ho (Thread j) b (S i) G 1)→Y.val=1→
      fulfills G ho t (j:=j) S K i W V Y→
      ∀ {a b D ρ:ℝ}{ν l:ℕ}
      (X:∀ i:TailB,Support (More (mid P B))→Toll (Iota G)),
      (∀ i E,Suite (badge _) (pinH G t true) (pinH G t false) E (X i E) (W i E))→
      (∀ i,incline (hall G t) ν ρ (fun _=>D) b (X i))→
      0≤ρ→3*a≤b→0<a→a≤1→0≤D→
      ∀ (J:Finset (Support (More (mid P B)))),(∀ E:Support (More (mid P B)),E∉J→l≤E.card)→
      ∀ (P0:BudgetPoint)(hp:P0.power=m)(h:ℝ),0≤h→∀ (d:ℕ)(x:Prism.Rock (mid N B)),
      ∑ y:Prism.Rock (mid N B),joinV (tariff P0 (posG x) h)
        (manifestSame d tag (finiteSame G Y W F tag J) x y)≤
        ((stakeH d*h^2)*(flavor*(2*mintY m (a:=a)(C:=D) l*
           ((2:ℝ)^m*(Λ*mintY m (a:=a)(C:=D) 0))+
           C*(k'/G.count.val+r*G.count.val))))/2:=by
  obtain ⟨C,hC,H⟩:=sameThinSplit j m ej vj pm tag
  refine ⟨C,hC,fun {ι} S K k0 i G ho t Y W V F I A R k k' r Λ hk hr hΛ hI hF hw hD hA hR hAlong hY hV
    {a b D ρ} {ν l} X hX hInc hρ hab ha ha1 hD0 J hJ P0 hp h hh d x=>?_⟩
  let Q:=finiteSame G Y W F tag J
  let Q0:=finiteSame G Y W F tag univ
  let Z:=2*mintY m (a:=a)(C:=D) l*((2:ℝ)^m*(Λ*mintY m (a:=a)(C:=D) 0))
  have hG(u:Single (mid N B)):paidX (perk m u) (fun v=>Q0 u v)≤
      C*(k'/G.count.val+r*G.count.val):=by
    unfold Q0
    rw [hF]
    exact H S K k0 i G ho Y W V I A R k k' r hk hr hI hD hA hR hAlong hY hV u
  have hT(u:Single (mid N B)):paidX (perk m u) (fun v=>Q u v-Q0 u v)≤Z:=
    sameWindy m G ho Y W F tag hw X hX hInc hρ hab ha ha1 hΛ hD0 J hJ u
  have hQ(u:Single (mid N B)):paidX (perk P0.power u) (fun v=>Q u v)≤
      Z+C*(k'/G.count.val+r*G.count.val):=by
    rw [hp,show (fun v=>Q u v)=(fun v=>Q u v-Q0 u v)+(fun v=>Q0 u v) from by ext v;simp]
    exact (p_sum (H:=perk m u) (fun i=>by unfold perk;positivity) _ _).trans
      (add_le_add (hT u) (hG u))
  exact sameMercy P0 Q _ h d tag hh hQ x
end YM.CF.Oath.SameTag
