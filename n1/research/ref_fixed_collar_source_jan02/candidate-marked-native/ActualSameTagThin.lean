import ActualChargedDirectZeroJet
import ActualSameTagMercy
/-! Same-tag analogue of Haro.thin on the exact actual flat complete wing.
The zero-symbol leakage is explicit, not an exact measured-zero claim.
Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
attribute [local instance] opCStarAlgebra
open YM.CF.Tap.Charged Tap Hake Urn Yaw Levier Proa Rill Branch Laic
open YM.CF.Haro
lemma sameThin (j m:ℕ)(e:Even j)(p:4≤j)(h:2≤m)(tag:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}{ι:Type*}(S:ι→Male)(K:WG ι),
      (∀ i n,K i n 1=0)→∀ (i:ι)(G:Ratio c f)(ho:Odd G.count.val){t:ℝ}
      (Y:cro G t)(W:Meter TailB G t)(V:Meter Grave G t)
      (I:Cover→Pal)(k k':ℝ),0≤k'→RailP m I k→
      ChargedMoments m (projectedSame j (S i) tag I) k'→
      (∀ b,Along j G.count ho (Thread j) b (S i) G 1)→Y.val=1→
      fulfills G ho t (j:=j) S K i W V Y→∀ x:Single c,
      paidX (perk m x) (fun y=>finiteSame G Y W (love f (Rush.cart f I)) tag univ x y)
        ≤ C*k'/G.count.val:=by
  obtain ⟨C,hC,H⟩:=groveSame j m e p h (!tag) tag
  refine ⟨C,hC,fun {c f ι} S K q i G ho t Y W V I k k' hk hI hm a flat fv x=>?_⟩
  rw [sameHue j e (by omega) S K q i G ho Y W V _ tag a flat fv]
  rw [←projectedSame_cart j m (by omega) (S i) tag I k hI]
  exact H G ho (Thread j) (canUse j _ ho) (S i) _ k' hk hm x

end YM.CF.Haro.Charged
