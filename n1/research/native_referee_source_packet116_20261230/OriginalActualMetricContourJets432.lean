import OriginalActualCompleteThreeListPrice948
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic

/-! Actual first/second curvature occurrences of the inverse on the
protected stationary metric contour. Preserve the independent physical
curvature labels in the complete path aggregate; do not convert a
fixed input derivative estimate into a sum over all inputs. -/
namespace OriginalActualMetricContourJets432
open OriginalActualCompletePathMatrix948 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

abbrev Curvature (n:ℕ):=Site n × {q:Fin 4×Fin 4 // q.1<q.2} × Fin 3
abbrev POp (n:ℕ):=PathMatrix (Slot n) (Slot n)

def aggregate {I m n:Type}[Fintype I](A:I→PathMatrix m n):PathMatrix m n where
  Path x y:=Σ i:I,(A i).Path x y
  finite x y:=by
    letI : ∀ i:I,Fintype ((A i).Path x y):=fun i=>(A i).finite x y
    infer_instance
  coef x y p:=(A p.1).coef x y p.2
  weight x y p:=(A p.1).weight x y p.2
  weight_nonneg x y p:=(A p.1).weight_nonneg x y p.2

theorem aggregate_absPrice {I m n:Type}[Fintype I](A:I→PathMatrix m n)(x:m)(y:n):
    absPrice (aggregate A) x y=∑ i,absPrice (A i) x y:=by
  letI : ∀ i:I,Fintype ((A i).Path x y):=fun i=>(A i).finite x y
  unfold absPrice aggregate
  rw [Fintype.sum_sigma]

theorem negativePathBoth {m n:Type}[Fintype m][Fintype n]
    (A:PathMatrix m n)(a:ℝ)(hA:PathBoth A a):PathBoth (scalePath (-1) A) a:=by
  constructor
  · intro x
    rw [absPrice_scalePath]
    simpa using hA.1 x
  · intro y
    rw [absPrice_transposePath,absPrice_scalePath]
    have hh:=hA.2 y
    rw [absPrice_transposePath] at hh
    simpa using hh

def invJet1 {n:ℕ}(R A:POp n):POp n:=
  scalePath (-1) (mulPath (mulPath R A) R)

def invJet2 {n:ℕ}(R A B H:POp n):POp n:=
  addPath
    (addPath (mulPath (mulPath (mulPath (mulPath R A) R) B) R)
             (mulPath (mulPath (mulPath (mulPath R B) R) A) R))
    (invJet1 R H)

theorem invJet1_signed {n:ℕ}(R A:POp n):
    signed (invJet1 R A)= -(signed R*signed A*signed R):=by
  unfold invJet1
  rw [signed_scalePath,signed_mulPath,signed_mulPath]
  simp

theorem invJet2_signed {n:ℕ}(R A B H:POp n):
    signed (invJet2 R A B H)=
      signed R*signed A*signed R*signed B*signed R+
      signed R*signed B*signed R*signed A*signed R-
      signed R*signed H*signed R:=by
  unfold invJet2
  simp only [signed_addPath,signed_mulPath,invJet1_signed,sub_eq_add_neg]

theorem actualInverse_first_eq {n:ℕ}(R X A:POp n)(h:signed R*signed X=1):
    signed (invJet1 R A)*signed X+signed R*signed A=0:=by
  rw [invJet1_signed,neg_mul,mul_assoc (signed R*signed A),h,mul_one,neg_add_cancel]

theorem actualInverse_second_eq {n:ℕ}(R X A B H:POp n)(h:signed R*signed X=1):
    signed (invJet2 R A B H)*signed X+
      signed (invJet1 R A)*signed B+
      signed (invJet1 R B)*signed A+signed R*signed H=0:=by
  have hr (Y:Op n):Y*signed R*signed X=Y:=by rw [mul_assoc,h,mul_one]
  rw [invJet2_signed,invJet1_signed,invJet1_signed,sub_mul,add_mul,hr,hr,hr,neg_mul,neg_mul]
  abel

theorem invJet1_bound {n:ℕ}(R A:POp n)(r a:ℝ)(hr:0≤r)(ha:0≤a)
    (hR:PathBoth R r)(hA:PathBoth A a):PathBoth (invJet1 R A) (r*a*r):=by
  unfold invJet1
  exact negativePathBoth _ _ (pathBoth_mul _ _ _ _ (mul_nonneg hr ha) hr
    (pathBoth_mul R A r a hr ha hR hA) hR)

theorem invJetOrdered_bound {n:ℕ}(R A B:POp n)(r a b:ℝ)
    (hr:0≤r)(ha:0≤a)(hb:0≤b)(hR:PathBoth R r)(hA:PathBoth A a)(hB:PathBoth B b):
    PathBoth (mulPath (mulPath (mulPath (mulPath R A) R) B) R) (r*a*r*b*r):=by
  exact pathBoth_mul _ _ _ _ (by positivity) hr
    (pathBoth_mul _ _ _ _ (by positivity) hb
      (pathBoth_mul _ _ _ _ (by positivity) hr
        (pathBoth_mul R A r a hr ha hR hA) hR) hB) hR

theorem invJet2_bound {n:ℕ}(R A B H:POp n)(r a b h:ℝ)
    (hr:0≤r)(ha:0≤a)(hb:0≤b)(hh:0≤h)
    (hR:PathBoth R r)(hA:PathBoth A a)(hB:PathBoth B b)(hH:PathBoth H h):
    PathBoth (invJet2 R A B H) (r^2*h+2*r^3*a*b):=by
  unfold invJet2
  have hprice:=pathBoth_add _ _ _ _
    (pathBoth_add _ _ _ _
      (invJetOrdered_bound R A B r a b hr ha hb hR hA hB)
      (invJetOrdered_bound R B A r b a hr hb ha hR hB hA))
    (invJet1_bound R H r h hr hh hR hH)
  convert hprice using 1; ring

/-- Aggregate the literal curvature inputs once in each derivative
factor. The product of the two aggregate labels is their actual ordered
independent pair. Both second-order placements are retained. -/
def entireMetricInverseJet1 {n:ℕ}(R:POp n)(A:Curvature n→POp n):POp n:=
  invJet1 R (aggregate A)

def entireMetricInverseJet2 {n:ℕ}(R:POp n)(A:Curvature n→POp n)
    (H:Curvature n×Curvature n→POp n):POp n:=
  invJet2 R (aggregate A) (aggregate A) (aggregate H)

theorem actualEntireInverseJet1_bound {n:ℕ}(R:POp n)(A:Curvature n→POp n)
    (r a:ℝ)(hr:0≤r)(ha:0≤a)(hR:PathBoth R r)(hA:PathBoth (aggregate A) a):
    PathBoth (entireMetricInverseJet1 R A) (r^2*a):=by
  unfold entireMetricInverseJet1
  convert invJet1_bound R (aggregate A) r a hr ha hR hA using 1; ring

theorem actualEntireInverseJet2_bound {n:ℕ}(R:POp n)(A:Curvature n→POp n)
    (H:Curvature n×Curvature n→POp n)
    (r a h:ℝ)(hr:0≤r)(ha:0≤a)(hh:0≤h)
    (hR:PathBoth R r)(hA:PathBoth (aggregate A) a)(hH:PathBoth (aggregate H) h):
    PathBoth (entireMetricInverseJet2 R A H) (r^2*h+2*r^3*a^2):=by
  unfold entireMetricInverseJet2
  convert invJet2_bound R (aggregate A) (aggregate A) (aggregate H)
    r a a h hr ha ha hh hR hA hA hH using 1; ring

end
end OriginalActualMetricContourJets432
#print axioms OriginalActualMetricContourJets432.aggregate_absPrice
#print axioms OriginalActualMetricContourJets432.negativePathBoth
#print axioms OriginalActualMetricContourJets432.invJet1_signed
#print axioms OriginalActualMetricContourJets432.invJet2_signed
#print axioms OriginalActualMetricContourJets432.actualInverse_first_eq
#print axioms OriginalActualMetricContourJets432.actualInverse_second_eq
#print axioms OriginalActualMetricContourJets432.invJet1_bound
#print axioms OriginalActualMetricContourJets432.invJetOrdered_bound
#print axioms OriginalActualMetricContourJets432.invJet2_bound
#print axioms OriginalActualMetricContourJets432.actualEntireInverseJet1_bound
#print axioms OriginalActualMetricContourJets432.actualEntireInverseJet2_bound
