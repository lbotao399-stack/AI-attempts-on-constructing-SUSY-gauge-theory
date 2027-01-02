import MayerRoots.Compare

/-! Uniform connected tails with a prescribed derivative origin. One extra unit of support exponent pays for the transfer to each marked position. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open RatioGas (Control volume Bounds attached anchored pointed)
open MayerDerivatives (cost speed)
open SourceWeights (moment)
open scoped Classical
variable {m : ℕ} [NeZero m] {J : Type} {n P N r : ℕ} {o : Site m}
    {A : J → Finset (Site m)} {S : Finset (Site m)} {v : Finset J}
    {α C L : ℝ} {p a : J → ℝ}
variable {f : Finset J → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ C) (le : n ≤ N)
    (e : ∀ i, 0 ≤ a i ∧ ∃ x ∈ A i, a i ≤ cost N*(1+(nativeSupDist x o:ℝ))^P)
    (maj : ∀ v, f v ≤ C * ((∑ i ∈ v, a i)^n * ∏ i ∈ v, p i))

def Tails (A : J → Finset (Site m)) (r : ℕ) (o : Site m) (f : Finset J → ℝ)
    (α L B : ℝ) : Prop :=
  (∀ S, o ∈ S → ∀ d, Summable (anchored A S r f α d) ∧
    (∑' v, anchored A S r f α d v) ≤ B * Real.exp ((α+1) * coverNumber r S) *
      (volume r*L)^d * Real.exp ((volume r)⁻¹*S.card)) ∧
  ∀ d, Summable (pointed A o r f α d) ∧
    (∑' v, pointed A o r f α d v) ≤ B * L * (volume r*L)^d

include hf hp hc le e maj in
theorem tails (ha : 0 ≤ α)
    (w : Control A r (fun i => 2^N*p i) (α+1) L) :
    Tails A r o f α L (C*loss N P r) := by
  have pos := mul_nonneg hc (loss_nn N P r)
  let g := fun v : Finset J => ∏ i ∈ v, (2^N*p i)
  have b := Control.bounds A r _ (show 0 ≤ α+1 by positivity) g
    (fun v => Finset.prod_nonneg fun i _ => w.2.2.1 i)
    (fun v => by rw [one_mul]) zero_le_one w
  constructor
  · intro S ho d
    have q := RatioGas.collect (fun v => ?_) pos (anchor hp hc le e maj r α ho d) (b.1 S d)
    · exact ⟨q.1,q.2.trans_eq (by ring)⟩
    unfold anchored
    split
    · exact mul_nonneg (hf _) (Real.exp_nonneg _)
    exact le_rfl
  intro d
  have q := RatioGas.collect (fun v => ?_) pos (point hp hc le e maj r α d) (b.2 o d)
  · exact ⟨q.1,q.2.trans_eq (by ring)⟩
  unfold pointed
  split
  · exact mul_nonneg (hf _) (Real.exp_nonneg _)
  exact le_rfl

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Tails
#print axioms XuGap.MayerRoots.tails
