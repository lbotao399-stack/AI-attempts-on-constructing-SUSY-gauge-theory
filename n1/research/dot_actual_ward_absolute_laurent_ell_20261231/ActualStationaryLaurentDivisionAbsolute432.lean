import ActualStationaryLaurentDivisionRoster432
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Int.Order.Lemmas

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Actual Laurent coefficient length on numbered independent
momentum groups and four physical axes. -/
def actualStationaryLaurentLength432 {k:ℕ}
    (n:ActualStationaryLaurentExponent432 k):ℕ:=
  ∑ q,(n q).natAbs

theorem actualStationaryLaurentPartialAbs432 (a:ℤ)(j:Fin a.natAbs):
    (actualStationaryLaurentPartialExp432 a j).natAbs≤a.natAbs:=by
  cases a with
  | ofNat n=>
    simpa [actualStationaryLaurentPartialExp432] using Nat.le_of_lt j.isLt
  | negSucc n=>
    simpa [actualStationaryLaurentPartialExp432,Int.negSucc_eq] using
      actualLaurentNegativePartialRange432 (n+1) j.val j.isLt

/-- True partial Laurent coordinate replacement does not
increase total exponent length. All untouched axes retained. -/
theorem actualStationaryLaurentDivLength432 {k:ℕ}(q:Fin k×Fin 4)
    (p:ActualStationaryLaurentDivisionKey432 k q):
    actualStationaryLaurentLength432 (actualStationaryLaurentDivExponent432 q p)≤
      actualStationaryLaurentLength432 p.1:=by
  apply Finset.sum_le_sum
  intro r _
  by_cases h:r=q
  · subst r
    rw [actualStationaryLaurentDivRead432]
    exact actualStationaryLaurentPartialAbs432 _ _
  · rw [actualStationaryLaurentDivOther432 _ _ h]

def actualStationaryLaurentWeightedAbs432 {k:ℕ}(η:ℝ)
    (C:ActualStationaryLaurentExponent432 k→ℝ)(n:ActualStationaryLaurentExponent432 k):ℝ:=
  |C n|*Real.exp (η*(actualStationaryLaurentLength432 n:ℝ))

def actualStationaryLaurentDivWeightedMass432 {k:ℕ}(η:ℝ)(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)(p:ActualStationaryLaurentDivisionKey432 k q):ℝ:=
  |actualStationaryLaurentDivValue432 q C p|*
    Real.exp (η*(actualStationaryLaurentLength432
      (actualStationaryLaurentDivExponent432 q p):ℝ))

theorem actualStationaryLaurentAxisLength432 {k:ℕ}(q:Fin k×Fin 4)
    (n:ActualStationaryLaurentExponent432 k):
    (n q).natAbs≤actualStationaryLaurentLength432 n:=by
  unfold actualStationaryLaurentLength432
  exact Finset.single_le_sum (f:=fun r=>(n r).natAbs)
    (fun r _=>Nat.zero_le _) (Finset.mem_univ q)

/-- The genuine one-coordinate monomial fiber price. No
absolute value of grouped output used, every signed partial
occurrence charged once BEFORE regrouping. -/
theorem actualStationaryLaurentDivFiberCap432 {k:ℕ}
    (η η':ℝ)(hη':0≤η')(hη:η'<η)(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)(n:ActualStationaryLaurentExponent432 k):
    (∑ j:Fin ((n q).natAbs),actualStationaryLaurentDivWeightedMass432 η' q C ⟨n,j⟩)≤
      (η-η')⁻¹*actualStationaryLaurentWeightedAbs432 η C n:=by
  have hsign:|actualStationaryLaurentDivisionSign432 (n q)|=1:=by
    unfold actualStationaryLaurentDivisionSign432
    split <;> norm_num
  calc
    _≤∑ j:Fin ((n q).natAbs),
      |C n|*Real.exp (η'*(actualStationaryLaurentLength432 n:ℝ)):=by
      apply Finset.sum_le_sum
      intro j _
      unfold actualStationaryLaurentDivWeightedMass432 actualStationaryLaurentDivValue432
      simp only [abs_mul,hsign,one_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hη'
      exact_mod_cast actualStationaryLaurentDivLength432 q ⟨n,j⟩
    _=((n q).natAbs:ℝ)*
      (|C n|*Real.exp (η'*(actualStationaryLaurentLength432 n:ℝ))):=by
      simp [nsmul_eq_mul]
    _≤(actualStationaryLaurentLength432 n:ℝ)*
      (|C n|*Real.exp (η'*(actualStationaryLaurentLength432 n:ℝ))):=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast actualStationaryLaurentAxisLength432 q n) (by positivity)
    _=|C n|*((actualStationaryLaurentLength432 n:ℝ)*
      Real.exp (η'*(actualStationaryLaurentLength432 n:ℝ))):=by ring
    _≤|C n|*((η-η')⁻¹*Real.exp (η*(actualStationaryLaurentLength432 n:ℝ))):=
      mul_le_mul_of_nonneg_left
        (actualLaurentDivisionWidth432 η η' (actualStationaryLaurentLength432 n) hη)
        (abs_nonneg _)
    _=_:=by unfold actualStationaryLaurentWeightedAbs432; ring

/-- Concrete absolute weighted countable path pre-sum of the
actual monomial division, using the genuine input width
receipt. This is not a claim that an arbitrary source C
has that receipt or that the entire coupled lift is replayed. -/
theorem actualStationaryLaurentDivSummable432 {k:ℕ}
    (η η':ℝ)(hη':0≤η')(hη:η'<η)(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (hC:Summable (actualStationaryLaurentWeightedAbs432 η C)):
    Summable (actualStationaryLaurentDivWeightedMass432 η' q C):=by
  apply (summable_sigma_of_nonneg (fun _=>by
    unfold actualStationaryLaurentDivWeightedMass432
    positivity)).mpr
  constructor
  · intro n
    exact summable_fintype _
  · apply Summable.of_nonneg_of_le
      (f:=fun n=>(η-η')⁻¹*actualStationaryLaurentWeightedAbs432 η C n)
    · intro n
      apply tsum_nonneg
      intro j
      unfold actualStationaryLaurentDivWeightedMass432
      positivity
    · intro n
      rw [tsum_fintype]
      exact actualStationaryLaurentDivFiberCap432 η η' hη' hη q C n
    · exact hC.mul_left _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivFiberCap432
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivSummable432
