import B7ActualOldRatioOrderedTargetCover432
import ActualOldRatioProjectedRootRegistry432
import YM.RG.Masks

/-! Literal target BudgetPoint.mass weight on same actual
ratio-specific projected support, before full selected Γ.
The actual original ratio price remains unchanged.
Source-only target reentry. -/
namespace Step17Source.Occupied.Marked
open YM.Lattice
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}{G I Γ:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
  [Fintype Γ][DecidableEq Γ]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "YS"=>YM.Lattice.Site M
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(src:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)
local notation "E"=>A*actualSymCovariance A O-1
variable (readL:I→Finset YS)(readE readG:G→G→Finset YS)(anchor:G→YS)
variable (p:YM.RG.BudgetPoint)(kL kE kG:ℕ)

def actualOldRatioTargetRead432:RatioLabel G I→Finset YS
  | .linear i=>readL i
  | .quadratic i j x l=>actualOldRatioOrderedFactorReadUnion432 readE readG (loc i) (loc j) (x::l)

def actualOldRatioTargetCoverWeight432(q:RatioLabel G I):ℝ:=
  p.mass (actualOldRatioTargetRead432 loc readL readE readG q) 1

theorem actualOldRatioTargetCoverWeightGeOne432(q:RatioLabel G I):
    1≤actualOldRatioTargetCoverWeight432 loc readL readE readG p q:=by
  unfold actualOldRatioTargetCoverWeight432
  exact p.loMass _ 1 (by norm_num)

theorem actualOldRatioRawFactorNonzero432(i j:G)(l:List G):
    actualRatioChain A E i j l≠0↔actualOldHalfPathFactor432 E A i j l≠0:=by
  induction l generalizing i with
  | nil=>rfl
  | cons k l ih=>simp [actualRatioChain,actualOldHalfPathFactor432,mul_eq_zero,ih]

theorem actualOldRatioPriceChainNonzero432(i j:I)(x:G)(l:List G)
    (hn:ratioPrice A O src β g loc (.quadratic i j x l)≠0):
    actualOldHalfPathFactor432 E A (loc i) (loc j) (x::l)≠0:=by
  apply (actualOldRatioRawFactorNonzero432 A O _ _ _).mp
  intro hz
  exact hn (by simp [ratioPrice,ratioCoefficient,hz])

variable (hEndE:∀q k,anchor q∈readE q k∧anchor k∈readE q k)
variable (hEndG:∀q k,anchor q∈readG q k∧anchor k∈readG q k)
variable (hRL:∀i,ratioPrice A O src β g loc (.linear i)≠0→∀x∈readL i,
  nativeSupDist (anchor (loc i)) x≤kL*p.B)
variable (hRE:∀q k,E q k≠0→∀x∈readE q k,nativeSupDist (anchor q) x≤kE*p.B)
variable (hRG:∀q k,A q k≠0→∀x∈readG q k,nativeSupDist (anchor q) x≤kG*p.B)
local notation "α" k=>Real.exp (p.supportExponent*((k+k+1)^4:ℕ))

theorem actualOldRatioTargetMassDomination432(q:RatioLabel G I)(hn:ratioPrice A O src β g loc q≠0):
    actualOldRatioTargetCoverWeight432 loc readL readE readG p q≤match q with
      | .linear _=>α kL
      | .quadratic i j x l=>(α kE)^(l.length+1)*(α kG):=by
  cases q with
  | linear i=>
    have h:=actualOldTargetHaloWitness432 p.B (kL*p.B) p.B_pos kL le_rfl
      (readL i) (anchor (loc i)) (hRL i hn)
    unfold actualOldRatioTargetCoverWeight432 actualOldRatioTargetRead432 YM.RG.BudgetPoint.mass
    rw [mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) p.exponent_pos.le)
  | quadratic i j x l=>
    unfold actualOldRatioTargetCoverWeight432 actualOldRatioTargetRead432 YM.RG.BudgetPoint.mass
    rw [mul_one]
    exact actualOldRatioOrderedTargetCoverExp432 E A readE readG anchor p.B kE kG p.B_pos
      hEndE hEndG hRE hRG (loc i) (loc j) (x::l)
      (actualOldRatioPriceChainNonzero432 A O src β g loc i j x l hn)
      p.supportExponent p.exponent_pos.le

theorem actualOldRatioOrderedMetricWeightGeOne432(d:G→G→ℝ)(ρ:ℝ)
    (hd:∀i j,0≤d i j)(hρ:0≤ρ)(i j:G)(l:List G):
    1≤actualOldRatioOrderedMetricWeight432 d ρ i j l:=by
  induction l generalizing i with
  | nil=>exact Real.one_le_exp (mul_nonneg hρ (hd _ _))
  | cons k l ih=>
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg hρ (hd i k))) (ih k)

/-- Direct actual weight inequality required by B1's
physical weighted root trace, with spare metric factor≥1. -/
theorem actualOldRatioTargetMassMetricDomination432(d:G→G→ℝ)(ρ:ℝ)
    (hd:∀i j,0≤d i j)(hρ:0≤ρ)(q:RatioLabel G I)
    (hn:ratioPrice A O src β g loc q≠0):
    actualOldRatioTargetCoverWeight432 loc readL readE readG p q≤match q with
      | .linear _=>α kL
      | .quadratic i j x l=>(α kE)^(l.length+1)*(α kG)*
          actualOldRatioOrderedMetricWeight432 d ρ (loc i) (loc j) (x::l):=by
  have h:=actualOldRatioTargetMassDomination432 A O src β g loc readL readE readG anchor
    p kL kE kG hEndE hEndG hRL hRE hRG q hn
  cases q with
  | linear i=>exact h
  | quadratic i j x l=>
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (actualOldRatioOrderedMetricWeightGeOne432 d ρ hd hρ _ _ _))

end
end Step17Source.Occupied.Marked
