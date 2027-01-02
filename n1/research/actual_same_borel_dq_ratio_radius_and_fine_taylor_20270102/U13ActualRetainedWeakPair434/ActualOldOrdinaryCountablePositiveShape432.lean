import ActualOccupiedCountableColourPath432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! Positive countable mass of the literal native path algebra,
before signed sums. ENNReal Tonelli retains every intermediate
spin/site and every repeated path label. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J K Read:Type}
def pricedEntry (A:ActualCountableColorPath I J Read)
    (i:I)(j:J)(p:A.Path i j)(c d:Fin 3):ℝ≥0∞:=
  ENNReal.ofReal (‖A.coeff i j p c d‖*A.weight i j p)

def positiveEntryMass (A:ActualCountableColorPath I J Read)
    (i:I)(j:J)(c d:Fin 3):ℝ≥0∞:=
  ∑'p:A.Path i j,A.pricedEntry i j p c d

def positiveRowMass (A:ActualCountableColorPath I J Read)(i:I)(c:Fin 3):ℝ≥0∞:=
  ∑'j:J,∑'d:Fin 3,A.positiveEntryMass i j c d

def positiveColumnMass (A:ActualCountableColorPath I J Read)(j:J)(d:Fin 3):ℝ≥0∞:=
  ∑'i:I,∑'c:Fin 3,A.positiveEntryMass i j c d

theorem pricedEntry_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(p:(A.mul B).Path i k)(c d:Fin 3):
    (A.mul B).pricedEntry i k p c d≤
      ∑e:Fin 3,A.pricedEntry i p.1 p.2.1 c e*B.pricedEntry p.1 k p.2.2 e d:=by
  unfold pricedEntry
  simp only [mul,Matrix.mul_apply]
  calc
    _≤ENNReal.ofReal ((∑e:Fin 3,‖A.coeff i p.1 p.2.1 c e*B.coeff p.1 k p.2.2 e d‖)*
        (A.weight i p.1 p.2.1*B.weight p.1 k p.2.2)):=by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _)
        (mul_nonneg (A.weight_nonneg _ _ _) (B.weight_nonneg _ _ _))
    _=_:=by
      rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro e _
        rw [norm_mul]
        rw [show ‖A.coeff i p.1 p.2.1 c e‖*‖B.coeff p.1 k p.2.2 e d‖*
          (A.weight i p.1 p.2.1*B.weight p.1 k p.2.2)=
          (‖A.coeff i p.1 p.2.1 c e‖*A.weight i p.1 p.2.1)*
          (‖B.coeff p.1 k p.2.2 e d‖*B.weight p.1 k p.2.2) by ring]
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))]
      · intro e _
        exact mul_nonneg (norm_nonneg _) (mul_nonneg (A.weight_nonneg _ _ _) (B.weight_nonneg _ _ _))

/-- Exact matrix-style envelope for the true complete path label
product. The RHS is the sum of positive path masses, not the
product of signed path sums. -/
theorem positiveEntryMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(c d:Fin 3):
    (A.mul B).positiveEntryMass i k c d≤
      ∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
  unfold positiveEntryMass
  calc
    _≤∑'p:(A.mul B).Path i k,∑e:Fin 3,A.pricedEntry i p.1 p.2.1 c e*
          B.pricedEntry p.1 k p.2.2 e d:=
      ENNReal.tsum_le_tsum (pricedEntry_mul_le A B i k · c d)
    _=_:=by
      change (∑'p:Σj:J,A.Path i j×B.Path j k,_) = _
      rw [ENNReal.tsum_sigma' _]
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_prod']
      calc
        _=∑'p:A.Path i j,∑'q:B.Path j k,∑'e:Fin 3,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          simp only [tsum_fintype]
        _=∑'p:A.Path i j,∑'e:Fin 3,∑'q:B.Path j k,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          apply tsum_congr
          intro p
          rw [ENNReal.tsum_comm]
        _=∑'e:Fin 3,∑'p:A.Path i j,∑'q:B.Path j k,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked

/-! Actual native complete path row/column composition.
Every color and intermediate spin/site sum is before taking
the positive bound. Source-only ENNReal Tonelli. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J K Read:Type}

theorem positiveRowMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(i:I)(c:Fin 3)(b:ℝ≥0∞)
    (hB:∀j e,B.positiveRowMass j e≤b):
    (A.mul B).positiveRowMass i c≤A.positiveRowMass i c*b:=by
  unfold positiveRowMass
  calc
    _≤∑'k:K,∑'d:Fin 3,∑'j:J,∑'e:Fin 3,
        A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum (fun k=>ENNReal.tsum_le_tsum (fun d=>positiveEntryMass_mul_le A B i k c d))
    _=∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*B.positiveRowMass j e:=by
      calc
        _=∑'k:K,∑'j:J,∑'d:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          apply tsum_congr
          intro k
          rw [ENNReal.tsum_comm]
        _=∑'j:J,∑'k:K,∑'d:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by
          apply tsum_congr
          intro j
          calc
            _=∑'k:K,∑'e:Fin 3,∑'d:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              apply tsum_congr
              intro k
              rw [ENNReal.tsum_comm]
            _=∑'e:Fin 3,∑'k:K,∑'d:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              rw [ENNReal.tsum_comm]
            _=_:=by simp only [positiveRowMass,ENNReal.tsum_mul_left]
    _≤∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*b:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun e=>mul_le_mul_left' (hB j e) _))
    _=_:=by simp only [ENNReal.tsum_mul_right]

theorem positiveColumnMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(k:K)(d:Fin 3)(a:ℝ≥0∞)
    (hA:∀j e,A.positiveColumnMass j e≤a):
    (A.mul B).positiveColumnMass k d≤a*B.positiveColumnMass k d:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,∑'j:J,∑'e:Fin 3,
        A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>positiveEntryMass_mul_le A B i k c d))
    _=∑'j:J,∑'e:Fin 3,A.positiveColumnMass j e*B.positiveEntryMass j k e d:=by
      calc
        _=∑'i:I,∑'j:J,∑'c:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          apply tsum_congr
          intro i
          rw [ENNReal.tsum_comm]
        _=∑'j:J,∑'i:I,∑'c:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by
          apply tsum_congr
          intro j
          calc
            _=∑'i:I,∑'e:Fin 3,∑'c:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              apply tsum_congr
              intro i
              rw [ENNReal.tsum_comm]
            _=∑'e:Fin 3,∑'i:I,∑'c:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              rw [ENNReal.tsum_comm]
            _=_:=by simp only [positiveColumnMass,ENNReal.tsum_mul_right]
    _≤∑'j:J,∑'e:Fin 3,a*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun e=>mul_le_mul_right' (hA j e) _))
    _=_:=by simp only [ENNReal.tsum_mul_left]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked

/-! Literal native power and disjoint degree series positive
row/column recurrence. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J Read:Type}

theorem positiveRowMass_one [Fintype I][DecidableEq I](i:I)(c:Fin 3):
    (one:ActualCountableColorPath I I Read).positiveRowMass i c=1:=by
  classical
  unfold positiveRowMass positiveEntryMass pricedEntry one
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton,mul_one]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro e _ he;simp [Ne.symm he]
    · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp
theorem positiveColumnMass_one [Fintype I][DecidableEq I](j:I)(d:Fin 3):
    (one:ActualCountableColorPath I I Read).positiveColumnMass j d=1:=by
  classical
  unfold positiveColumnMass positiveEntryMass pricedEntry one
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton,mul_one]
  symm
  rw [Finset.sum_eq_single j]
  · simp [Matrix.one_apply,eq_comm]
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he;simp [Ne.symm he]
    · simp
  · intro i _ hi;simp [Ne.symm hi,hi]
  · simp

theorem positiveRowMass_pow_le [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveRowMass i c≤b):
    ∀n:ℕ,∀i c,(E.pow n).positiveRowMass i c≤b^n:=by
  intro n
  induction n with
  | zero=>intro i c; simp [pow,positiveRowMass_one]
  | succ n ih=>
    intro i c
    simp only [pow]
    exact (positiveRowMass_mul_le E (E.pow n) i c (b^n) ih).trans
      (by rw [pow_succ']; exact mul_le_mul_right' (hE i c) _)

theorem positiveColumnMass_pow_le [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveColumnMass i c≤b):
    ∀n:ℕ,∀j d,(E.pow n).positiveColumnMass j d≤b^n:=by
  intro n
  induction n with
  | zero=>intro j d; simp [pow,positiveColumnMass_one]
  | succ n ih=>
    intro j d
    simp only [pow]
    exact (positiveColumnMass_mul_le E (E.pow n) j d b hE).trans
      (by rw [pow_succ']; exact mul_le_mul_left' (ih j d) _)

theorem positiveEntryMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(i:I)(j:J)(c d:Fin 3):
    (series a A).positiveEntryMass i j c d≤∑'n,(A n).positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  change (∑'p:Σn:ℕ,(A n).Path i j,(series a A).pricedEntry i j p c d)≤_
  rw [ENNReal.tsum_sigma' _]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.tsum_le_tsum
  intro p
  unfold pricedEntry
  simp only [series,Matrix.smul_apply,smul_eq_mul,norm_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (ha n)) ((A n).weight_nonneg _ _ _)

theorem positiveRowMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(i:I)(c:Fin 3):
    (series a A).positiveRowMass i c≤∑'n,(A n).positiveRowMass i c:=by
  unfold positiveRowMass
  calc
    _≤∑'j:J,∑'d:Fin 3,∑'n,(A n).positiveEntryMass i j c d:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun d=>positiveEntryMass_series_le A a ha i j c d))
    _=∑'j:J,∑'n,∑'d:Fin 3,(A n).positiveEntryMass i j c d:=by
      apply tsum_congr; intro j; rw [ENNReal.tsum_comm]
    _=_:=by rw [ENNReal.tsum_comm]

theorem positiveColumnMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(j:J)(d:Fin 3):
    (series a A).positiveColumnMass j d≤∑'n,(A n).positiveColumnMass j d:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,∑'n,(A n).positiveEntryMass i j c d:=
      ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>positiveEntryMass_series_le A a ha i j c d))
    _=∑'i:I,∑'n,∑'c:Fin 3,(A n).positiveEntryMass i j c d:=by
      apply tsum_congr; intro i; rw [ENNReal.tsum_comm]
    _=_:=by rw [ENNReal.tsum_comm]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.pricedEntry_mul_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveEntryMass_mul_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_mul_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_mul_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_pow_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_pow_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_series_le
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_series_le
