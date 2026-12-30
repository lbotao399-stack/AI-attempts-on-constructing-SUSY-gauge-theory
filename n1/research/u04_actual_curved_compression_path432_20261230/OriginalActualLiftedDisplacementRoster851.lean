import OriginalActualLiftedFourierMoment851
import Mathlib.Tactic

/-! Exact integer lifted displacement injection into sign/magnitude
roster. A complete physical path lift never gets collapsed to a
shortest torus endpoint before this price. -/
namespace XuGap.ActualLiftedDisplacementRoster851
open ActualLiftedFourierMoment851
open scoped BigOperators
noncomputable section

def encodeLiftCoordinate (R:ℕ)(z:{z:ℤ//z.natAbs≤R}):Bool×Fin (R+1):=
  (decide (z.val<0),⟨z.val.natAbs,Nat.lt_succ_of_le z.property⟩)

theorem encodeLiftCoordinate_inj (R:ℕ):Function.Injective (encodeLiftCoordinate R):=by
  intro x y h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg (fun p:Bool×Fin (R+1)=>p.2.val) h
  change x.val.natAbs=y.val.natAbs at h2
  apply Subtype.ext
  by_cases hx:x.val<0
  · have hy:y.val<0:=by simpa [encodeLiftCoordinate,hx] using h1.symm
    have h3 : (x.val.natAbs:ℤ)=(y.val.natAbs:ℤ):=congrArg Int.ofNat h2
    rw [Int.ofNat_natAbs_of_nonpos hx.le,Int.ofNat_natAbs_of_nonpos hy.le] at h3
    omega
  · have hy:¬ y.val<0:=by simpa [encodeLiftCoordinate,hx] using h1.symm
    have h3 : (x.val.natAbs:ℤ)=(y.val.natAbs:ℤ):=congrArg Int.ofNat h2
    rw [Int.natAbs_of_nonneg (le_of_not_gt hx),Int.natAbs_of_nonneg (le_of_not_gt hy)] at h3
    exact h3

def LiftDisplacement (R:ℕ):Type:={z:Fin 4→ℤ//∀i,(z i).natAbs≤R}

def encodeLift (R:ℕ)(z:LiftDisplacement R):Fin 4→Bool×Fin (R+1):=
  fun i=>encodeLiftCoordinate R ⟨z.val i,z.property i⟩

theorem encodeLift_inj (R:ℕ):Function.Injective (encodeLift R):=by
  intro x y h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (encodeLiftCoordinate_inj R (congrFun h i))

theorem liftMagnitude_actualCoordinate (R:ℕ)(z:LiftDisplacement R):
    liftMagnitude (encodeLift R z)=∑i,((z.val i).natAbs:ℝ):=rfl

/-- Exact complete finite lifted-displacement roster with one physical
internal/order label. Each occurrence is read once before absolute sum. -/
theorem actualLiftedRosterSum {P:Type}[Fintype P](R D:ℕ)(z:P→LiftDisplacement R)(label:P→Fin D)
    (hinj:Function.Injective (fun p:P=>(z p,label p)))(F:ℝ→ℝ)(hF:∀x,0≤F x):
    (∑p:P,F (∑i,(((z p).val i).natAbs:ℝ)))≤
      (D:ℝ)*(∑w:Fin 4→Bool×Fin (R+1),F (liftMagnitude w)):=by
  classical
  let emb:P↪((Fin 4→Bool×Fin (R+1))×Fin D):=⟨fun p=>(encodeLift R (z p),label p),
    fun p q h=>hinj (Prod.ext (encodeLift_inj R (congrArg Prod.fst h)) (congrArg (fun p:((Fin 4→Bool×Fin (R+1))×Fin D)=>p.2) h))⟩
  let G:=fun w:((Fin 4→Bool×Fin (R+1))×Fin D)=>F (liftMagnitude w.1)
  change (∑p:P,G (emb p))≤_
  rw [←Finset.sum_map]
  calc
    _≤∑w,G w:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _=>hF _)
    _=(D:ℝ)*(∑w:Fin 4→Bool×Fin (R+1),F (liftMagnitude w)):=by
      rw [Fintype.sum_prod_type]
      simp [G,Finset.mul_sum]

/-- Literal actual distinct lifted displacement rows, possibly with
several original coordinate orders and internal slot offsets per lift.
Their genuine finite label embedding accounts for these multiplicities. -/
theorem actualLiftedPathMoment {P:Type}[Fintype P](R D:ℕ)(z:P→LiftDisplacement R)(label:P→Fin D)
    (hinj:Function.Injective (fun p:P=>(z p,label p)))(a:ℝ)(ha:0<a)(ha1:a≤1):
    (∑p:P,(1+∑i,(((z p).val i).natAbs:ℝ))^2*Real.exp (-2*a*(∑i,(((z p).val i).natAbs:ℝ))))≤
      (D:ℝ)*((2*Real.exp 1/a^2)*(4/a)^4):=by
  exact (actualLiftedRosterSum R D z label hinj (fun x=>(1+x)^2*Real.exp (-2*a*x)) (fun _=>by positivity)).trans
    (mul_le_mul_of_nonneg_left (liftMomentTwo R a ha ha1) (by positivity))

end
end XuGap.ActualLiftedDisplacementRoster851
#print axioms XuGap.ActualLiftedDisplacementRoster851.encodeLiftCoordinate_inj
#print axioms XuGap.ActualLiftedDisplacementRoster851.encodeLift_inj
#print axioms XuGap.ActualLiftedDisplacementRoster851.liftMagnitude_actualCoordinate
#print axioms XuGap.ActualLiftedDisplacementRoster851.actualLiftedPathMoment

#print axioms XuGap.ActualLiftedDisplacementRoster851.actualLiftedRosterSum
