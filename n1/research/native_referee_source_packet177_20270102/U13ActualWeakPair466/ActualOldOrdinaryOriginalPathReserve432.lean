import ActualOldOrdinaryOriginalStructuralShape432
import ActualOldOrdinaryEndShellMoment432
/-! Exact rate-change shape on complete physical paths. Same literal
coeff/lift/read and one full extra canonical route price. Product reserve
uses integer-lift triangle; never replaces ordered occurrences by endpoints. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
set_option maxHeartbeats 1400000
variable {I J K Read:Type}
def actualOldOrdinaryReserveLiftLength432(z:LiftVector):ℝ:=actualOrdinaryEllCoverLength432 z
structure ActualOldOrdinaryOriginalPathReserve432(a:ℝ)(A B:ActualCountableColorPath I J Read) where
  equiv:∀i j,A.Path i j≃B.Path i j
  coeff_eq:∀i j p,A.coeff i j p=B.coeff i j (equiv i j p)
  lift_eq:∀i j p,A.lift i j p=B.lift i j (equiv i j p)
  reads_eq:∀i j p,A.reads i j p=B.reads i j (equiv i j p)
  reserve:∀i j p,A.weight i j p*Real.exp (a*actualOldOrdinaryReserveLiftLength432 (A.lift i j p))≤B.weight i j (equiv i j p)
namespace ActualOldOrdinaryOriginalPathReserve432

def one [DecidableEq I](a:ℝ):ActualOldOrdinaryOriginalPathReserve432 a
    (ActualCountableColorPath.one:ActualCountableColorPath I I Read) ActualCountableColorPath.one where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ _:=rfl
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  reserve i j p:=by simp [ActualCountableColorPath.one,actualOldOrdinaryReserveLiftLength432,actualOrdinaryEllCoverLength432]

def scale {a:ℝ}{A B:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalPathReserve432 a A B)(c:ℂ):
    ActualOldOrdinaryOriginalPathReserve432 a (A.scale c) (B.scale c) where
  equiv:=h.equiv
  coeff_eq i j p:=congrArg (fun X=>c•X) (h.coeff_eq i j p)
  lift_eq:=h.lift_eq
  reads_eq:=h.reads_eq
  reserve:=h.reserve

def add {a:ℝ}{A A' B B':ActualCountableColorPath I J Read}(hA:ActualOldOrdinaryOriginalPathReserve432 a A A')(hB:ActualOldOrdinaryOriginalPathReserve432 a B B'):
    ActualOldOrdinaryOriginalPathReserve432 a (A.add B) (A'.add B') where
  equiv i j:=Equiv.sumCongr (hA.equiv i j) (hB.equiv i j)
  coeff_eq i j p:=by cases p with | inl p=>exact hA.coeff_eq i j p | inr p=>exact hB.coeff_eq i j p
  lift_eq i j p:=by cases p with | inl p=>exact hA.lift_eq i j p | inr p=>exact hB.lift_eq i j p
  reads_eq i j p:=by cases p with | inl p=>exact hA.reads_eq i j p | inr p=>exact hB.reads_eq i j p
  reserve i j p:=by cases p with | inl p=>exact hA.reserve i j p | inr p=>exact hB.reserve i j p

def mul {a:ℝ}{A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (ha:0≤a)(hA:ActualOldOrdinaryOriginalPathReserve432 a A A')(hB:ActualOldOrdinaryOriginalPathReserve432 a B B'):
    ActualOldOrdinaryOriginalPathReserve432 a (A.mul B) (A'.mul B') where
  equiv i k:=actualOldOrdinaryOriginalProductShape432 A A' B B' hA.equiv hB.equiv i k
  coeff_eq i k p:=by
    change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=A'.coeff i p.1 (hA.equiv i p.1 p.2.1)*B'.coeff p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.coeff_eq,hB.coeff_eq]
  lift_eq i k p:=by
    change A.lift i p.1 p.2.1+B.lift p.1 k p.2.2=A'.lift i p.1 (hA.equiv i p.1 p.2.1)+B'.lift p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.lift_eq,hB.lift_eq]
  reads_eq i k p:=by
    change A.reads i p.1 p.2.1++B.reads p.1 k p.2.2=A'.reads i p.1 (hA.equiv i p.1 p.2.1)++B'.reads p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.reads_eq,hB.reads_eq]
  reserve i k p:=by
    let u:=A.lift i p.1 p.2.1
    let v:=B.lift p.1 k p.2.2
    let w:=A.weight i p.1 p.2.1
    let t:=B.weight p.1 k p.2.2
    have hL:actualOldOrdinaryReserveLiftLength432 (u+v)≤actualOldOrdinaryReserveLiftLength432 u+actualOldOrdinaryReserveLiftLength432 v:=by
      unfold actualOldOrdinaryReserveLiftLength432
      exact_mod_cast actualOldOrdinaryCoverLengthAdd432 u v
    change w*t*Real.exp (a*actualOldOrdinaryReserveLiftLength432 (u+v))≤_
    calc
      _≤w*t*Real.exp (a*(actualOldOrdinaryReserveLiftLength432 u+actualOldOrdinaryReserveLiftLength432 v)):=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL ha))
          (mul_nonneg (A.weight_nonneg _ _ _) (B.weight_nonneg _ _ _))
      _=(w*Real.exp (a*actualOldOrdinaryReserveLiftLength432 u))*(t*Real.exp (a*actualOldOrdinaryReserveLiftLength432 v)):=by
        rw [mul_add,Real.exp_add];ring
      _≤_:=mul_le_mul (hA.reserve _ _ _) (hB.reserve _ _ _)
        (mul_nonneg (B.weight_nonneg _ _ _) (Real.exp_pos _).le) (A'.weight_nonneg _ _ _)

def adj {a:ℝ}{A B:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalPathReserve432 a A B):
    ActualOldOrdinaryOriginalPathReserve432 a A.adj B.adj where
  equiv i j:=h.equiv j i
  coeff_eq i j p:=congrArg (fun X=>Xᴴ) (h.coeff_eq j i p)
  lift_eq i j p:=by change -A.lift j i p= -B.lift j i (h.equiv j i p);rw [h.lift_eq]
  reads_eq i j p:=by change (A.reads j i p).reverse=(B.reads j i (h.equiv j i p)).reverse;rw [h.reads_eq]
  reserve i j p:=by
    change A.weight j i p*Real.exp (a*actualOldOrdinaryReserveLiftLength432 (-A.lift j i p))≤B.weight j i (h.equiv j i p)
    simpa only [actualOldOrdinaryReserveLiftLength432,actualOrdinaryEllCoverLength432,Pi.neg_apply,Int.natAbs_neg] using h.reserve j i p

def pow [DecidableEq I]{a:ℝ}{A B:ActualCountableColorPath I I Read}(ha:0≤a)(h:ActualOldOrdinaryOriginalPathReserve432 a A B):
    (k:ℕ)→ActualOldOrdinaryOriginalPathReserve432 a (A.pow k) (B.pow k)
  | 0=>one a
  | k+1=>mul ha h (pow ha h k)

def series {a:ℝ}{A B:ℕ→ActualCountableColorPath I J Read}(h:∀k,ActualOldOrdinaryOriginalPathReserve432 a (A k) (B k))(c:ℕ→ℂ):
    ActualOldOrdinaryOriginalPathReserve432 a (ActualCountableColorPath.series c A) (ActualCountableColorPath.series c B) where
  equiv i j:=Equiv.sigmaCongrRight (fun k=>(h k).equiv i j)
  coeff_eq i j p:=congrArg (fun X=>c p.1•X) ((h p.1).coeff_eq i j p.2)
  lift_eq i j p:=(h p.1).lift_eq i j p.2
  reads_eq i j p:=(h p.1).reads_eq i j p.2
  reserve i j p:=(h p.1).reserve i j p.2
end ActualOldOrdinaryOriginalPathReserve432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.one
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.scale
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.add
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.adj
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.pow
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalPathReserve432.series
