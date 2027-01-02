import CloudTransfer
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-! # Creation and removal channels of an off-diagonal block

The CAR calculation follows the generic part of YM.CF.Reflect.Carrier.
The two arguments are ordered as the positive configuration x and
the configuration y to reflect.
-/

namespace Paper.Reflection
noncomputable section
open YM.CF YM.CF.Fock YM.CF.Reflect Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction
attribute [local instance] opCStarAlgebra

variable {n : Type*} [LinearOrder n] [Fintype n] {S : Finset n} {U : UNI n}

private theorem cross_odd_pair (hS : twist U (cutM S) = cutM Sᶜ)
    (x y : Ket n) (hx : acts (cutM S) x = x) (hy : acts (cutM S) y = y) :
    chord true • (theta U (remove x) * remove y) +
      chord true • (theta U (create x) * create y) =
      -(create (acts U.val x) * remove y) - create y * remove (acts U.val x) := by
  have hr : acts (cutM Sᶜ) (acts U.val x) = acts U.val x := by
    rw [← hS,← swivel,hx]
  have he := Sector.apart ((Sector.makeP (acts U.val x) hr).contr)
    (Sector.makeP y hy) disjoint_compl_left
  have ha : remove (acts U.val x) * create y = -(create y * remove (acts U.val x)) := by
    simpa only [Sector.grainB,Bool.and_true,ite_true,neg_smul,one_smul] using he
  rw [theta_downV,theta_upV,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,
    smul_smul,smul_smul,ha]
  change (Complex.I * Complex.I) • _ + (Complex.I * -Complex.I) • _ = _
  rw [mul_neg,Complex.I_mul_I,neg_smul,one_smul,neg_neg,one_smul]
  abel

/-- Both odd channels have the same phase. The disjoint-support CAR
identity gives the second minus sign. -/
theorem cross_dg_pair (hS : twist U (cutM S) = cutM Sᶜ)
    (A B : Op n) (ha : cutM S * A = A) (hb : cutM S * B = B) :
    dg (-(U.val * A * star B)) + dg (star (-(U.val * A * star B))) =
      ∑ j : n, (chord true •
        (theta U (remove (acts A (basisKet j))) * remove (acts B (basisKet j))) +
        chord true • (theta U (create (acts A (basisKet j))) * create (acts B (basisKet j)))) := by
  rw [dg_star,dg_neg,prizeUV,star_neg,star_sum,← sum_neg_distrib,← sum_neg_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cross_odd_pair hS (acts A (basisKet j)) (acts B (basisKet j))
      (by rw [← act_mul,ha]) (by rw [← act_mul,hb]),
    star_mul,show ∀ x : Ket n, star (remove x) = create x from fun x => star_star _,act_mul]
  change -(create _ * remove _) + -(create _ * remove _) = _
  rw [sub_eq_add_neg]

variable {D : Type*} [TopologicalSpace D]

private def createColumn (j : n) : Op n →L[ℂ] FC n where
  toFun A := create (acts A (basisKet j))
  map_add' A B := by rw [act_add,map_add]
  map_smul' c A := by
    change create (acts (c • A) (basisKet j)) = c • create (acts A (basisKet j))
    rw [act_smul,map_smul]
  cont := create_cont.comp (acts_cont.clm_apply (continuous_const (y := basisKet j)))

def crossCreate (A : D →ᵇ Op n) (j : n) : CBox D n :=
  (createColumn j).compLeftContinuousBounded D A

def crossChannel (U : UNI n) (A : D →ᵇ Op n) : CSeat D n :=
  ∑ j : n, (tile U true (star (crossCreate A j)) + tile U true (crossCreate A j))

theorem crossChannel_faced (U : UNI n) (A : D →ᵇ Op n) (ha : ∀ x, cutM S * A x = A x) :
    Faced U S (crossChannel U A) := by
  unfold crossChannel
  refine Faced.sumX _ _ fun j _ => ?_
  have hp : Hut S true (crossCreate A j) := by
    intro x
    change Sector S true (create (acts (A x) (basisKet j)))
    exact Sector.makeP _ (by rw [← act_mul,ha x])
  have hm : Hut S true (star (crossCreate A j)) := fun x => (hp x).contr
  exact (Faced.square _ _ hm).plus (Faced.square _ _ hp)

theorem crossChannel_apply (hS : twist U (cutM S) = cutM Sᶜ)
    (A : D →ᵇ Op n) (ha : ∀ x, cutM S * A x = A x) (x y : D) :
    crossChannel U A (x,y) = dg (-(U.val * A y * star (A x))) +
      dg (star (-(U.val * A y * star (A x)))) := by
  rw [crossChannel,BoundedContinuousFunction.sum_apply]
  exact (cross_dg_pair hS (A y) (A x) (ha y) (ha x)).symm

variable [CompactSpace D]

/-- A factorization of the one-particle block gives a single bounded
continuous cone representative for all pairs of half configurations. -/
theorem crossChannel_decomp (hS : twist U (cutM S) = cutM Sᶜ)
    (H : D → D → Op n) (A : D → Op n) (hc : Continuous A)
    (ha : ∀ x, cutM S * A x = A x)
    (h : ∀ x y, cutM Sᶜ * H x y * cutM S = -(U.val * A y * star (A x))) :
    ∃ C : CSeat D n, Faced U S C ∧ ∀ x y,
      C (x,y) = dg (cutM Sᶜ * H x y * cutM S) + dg (star (cutM Sᶜ * H x y * cutM S)) := by
  let B := BoundedContinuousFunction.mkOfCompact (⟨A,hc⟩ : C(D,Op n))
  refine ⟨crossChannel U B,crossChannel_faced U B ha,?_⟩
  intro x y
  rw [h x y]
  exact crossChannel_apply hS B ha x y

/-- Separate factors for the two reflection planes, even when the
positive time half has width one. No orthogonality between A and B is used. -/
theorem crossChannel_two (hS : twist U (cutM S) = cutM Sᶜ)
    (H : D → D → Op n) (A B : D → Op n) (hc : Continuous A) (hd : Continuous B)
    (ha : ∀ x, cutM S * A x = A x) (hb : ∀ x, cutM S * B x = B x)
    (h : ∀ x y, cutM Sᶜ * H x y * cutM S =
      -(U.val * A y * star (A x)) + -(U.val * B y * star (B x))) :
    ∃ C : CSeat D n, Faced U S C ∧ ∀ x y,
      C (x,y) = dg (cutM Sᶜ * H x y * cutM S) + dg (star (cutM Sᶜ * H x y * cutM S)) := by
  let F := BoundedContinuousFunction.mkOfCompact (⟨A,hc⟩ : C(D,Op n))
  let G := BoundedContinuousFunction.mkOfCompact (⟨B,hd⟩ : C(D,Op n))
  refine ⟨_,(crossChannel_faced U F ha).plus (crossChannel_faced U G hb),?_⟩
  intro x y
  rw [BoundedContinuousFunction.add_apply,crossChannel_apply hS F ha,crossChannel_apply hS G hb,
    h x y,dg_add,star_add,dg_add]
  exact add_add_add_comm _ _ _ _

private theorem cross_dg_cont : Continuous (dg (n := n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).smul continuous_const

private theorem cross_dg_sector (S : Finset n) (A : Op n) :
    Sector S false (dg (cutM S * A * cutM S)) := by
  have hp : cutM S * cutM S = cutM S := (cutM_idp _).isIdempotentElem.eq
  apply pair_charge
  rw [mul_assoc _ _ (cutM S),mul_assoc (cutM S * A),hp,← mul_assoc,← mul_assoc,hp]

/-- Pass from the block identity and either channel decomposition to the
exact heat exponential. The generator need not commute with its crossings. -/
theorem crossChannel_exp [Nonempty D] (hS : twist U (cutM S) = cutM Sᶜ)
    (H : D → D → Op n) (L : D → Op n) (hl : Continuous L)
    (h : ∀ x y, dg (H x y) =
      theta U (dg (cutM S * L y * cutM S)) + dg (cutM S * L x * cutM S) +
        (dg (cutM Sᶜ * H x y * cutM S) + dg (star (cutM Sᶜ * H x y * cutM S))))
    (hc : ∃ C : CSeat D n, Faced U S C ∧ ∀ x y,
      C (x,y) = dg (cutM Sᶜ * H x y * cutM S) + dg (star (cutM Sᶜ * H x y * cutM S)))
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ E : CSeat D n, E ∈ Cloud U S D ∧ ∀ x y, E (x,y) = exp (t • dg (H x y)) := by
  obtain ⟨C,hC,hEq⟩ := hc
  let M := fun x => dg (cutM S * L x * cutM S)
  have hm : Continuous M := cross_dg_cont.comp ((continuous_const.mul hl).mul continuous_const)
  let B : CBox D n := BoundedContinuousFunction.mkOfCompact (⟨M,hm⟩ : C(D,FC n))
  have hb : Hut S false B := fun x => cross_dg_sector S (L x)
  have hf : Hut S false (t • B) := by
    intro x
    change Sector S false (t • B x)
    rw [← show (t : ℂ) • B x = t • B x by ext i j; simp [Complex.real_smul]]
    exact (hb x).scale _
  refine ⟨_,attendsCone (t • B) (t • C) hf (hC.raise t ht) hS,?_⟩
  intro x y
  rw [YM.CF.Reflect.eval_exp]
  apply congrArg exp
  change theta U (t • M y) + t • M x + t • C (x,y) = _
  rw [theta_rsmul,← smul_add,← smul_add,hEq x y]
  exact congrArg (fun Z : FC n => t • Z) (h x y).symm

end
end Paper.Reflection
