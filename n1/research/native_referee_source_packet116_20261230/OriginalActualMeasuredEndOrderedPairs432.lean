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

namespace OriginalActualMeasuredEndJets432
open OriginalActualCompletePathMatrix948 OriginalActualMetricContourJets432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {nf nc:ℕ}

abbrev Fine:=Slot nf
abbrev Coarse:=Slot nc

/-- Actual complete derivative label aggregates on the physical
stationary curvature domain, not fixed-cell derivative estimates. -/
structure Jets (m n:Type) where
  zero:PathMatrix m n
  one:PathMatrix m n
  two:PathMatrix m n

def JetBoth {m n:Type}[Fintype m][Fintype n](J:Jets m n)(p:Fin 3→ℝ):Prop:=
  PathBoth J.zero (p 0) ∧ PathBoth J.one (p 1) ∧ PathBoth J.two (p 2)

def triple (A:PathMatrix (Slot nf) (Slot nf))
    (E:PathMatrix (Slot nf) (Slot nc))(B:PathMatrix (Slot nc) (Slot nc)):
    PathMatrix (Slot nf) (Slot nc):=
  mulPath (mulPath A E) B

def add3 {m n:Type}(A B C:PathMatrix m n):PathMatrix m n:=addPath (addPath A B) C

def twice {m n:Type}(A:PathMatrix m n):PathMatrix m n:=addPath A A

def measuredZero (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ):PathMatrix (Slot nf) (Slot nc):=
  scalePath k (triple A.zero E.zero B.zero)

def measuredOne (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ):PathMatrix (Slot nf) (Slot nc):=
  scalePath k (add3 (triple A.one E.zero B.zero)
    (triple A.zero E.one B.zero) (triple A.zero E.zero B.one))

def measuredTwo (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ):PathMatrix (Slot nf) (Slot nc):=
  scalePath k (addPath
    (add3 (triple A.two E.zero B.zero) (triple A.zero E.two B.zero)
      (triple A.zero E.zero B.two))
    (add3 (twice (triple A.one E.one B.zero))
      (twice (triple A.one E.zero B.one))
      (twice (triple A.zero E.one B.one))))

theorem scaledBoth {m n:Type}[Fintype m][Fintype n](A:PathMatrix m n)(a:ℝ)(k:ℂ)
    (hA:PathBoth A a):PathBoth (scalePath k A) (‖k‖*a):=by
  constructor
  · intro i
    rw [absPrice_scalePath]
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.1 i) (norm_nonneg _)
  · intro j
    rw [absPrice_transposePath,absPrice_scalePath]
    simp only [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
    have hj:=hA.2 j
    rw [absPrice_transposePath] at hj
    exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)

theorem tripleBoth (A:PathMatrix (Slot nf) (Slot nf))
    (E:PathMatrix (Slot nf) (Slot nc))(B:PathMatrix (Slot nc) (Slot nc))
    (a e b:ℝ)(ha:0≤a)(he:0≤e)(hb:0≤b)
    (hA:PathBoth A a)(hE:PathBoth E e)(hB:PathBoth B b):
    PathBoth (triple A E B) (a*e*b):=
  pathBoth_mul _ _ _ _ (mul_nonneg ha he) hb (pathBoth_mul A E a e ha he hA hE) hB

theorem add3Both {m n:Type}[Fintype m][Fintype n]
    (A B C:PathMatrix m n)(a b c:ℝ)
    (hA:PathBoth A a)(hB:PathBoth B b)(hC:PathBoth C c):
    PathBoth (add3 A B C) (a+b+c):=
  pathBoth_add _ _ _ _ (pathBoth_add _ _ _ _ hA hB) hC

theorem twiceBoth {m n:Type}[Fintype m][Fintype n]
    (A:PathMatrix m n)(a:ℝ)(hA:PathBoth A a):PathBoth (twice A) (2*a):=by
  unfold twice
  rw [two_mul]
  exact pathBoth_add A A a a hA hA

theorem actualMeasuredZero_bound (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ)(a e b:Fin 3→ℝ)
    (ha:∀i,0≤a i)(he:∀i,0≤e i)(hb:∀i,0≤b i)
    (hA:JetBoth A a)(hE:JetBoth E e)(hB:JetBoth B b):
    PathBoth (measuredZero A E B k) (‖k‖*(a 0*e 0*b 0)):=
  scaledBoth _ _ k (tripleBoth A.zero E.zero B.zero _ _ _
    (ha _) (he _) (hb _) hA.1 hE.1 hB.1)

theorem actualMeasuredOne_bound (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ)(a e b:Fin 3→ℝ)
    (ha:∀i,0≤a i)(he:∀i,0≤e i)(hb:∀i,0≤b i)
    (hA:JetBoth A a)(hE:JetBoth E e)(hB:JetBoth B b):
    PathBoth (measuredOne A E B k)
      (‖k‖*(a 1*e 0*b 0+a 0*e 1*b 0+a 0*e 0*b 1)):=
  scaledBoth _ _ k (add3Both _ _ _ _ _ _
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.2.1 hE.1 hB.1)
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.1 hE.2.1 hB.1)
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.1 hE.1 hB.2.1))

theorem actualMeasuredTwo_bound (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ)(a e b:Fin 3→ℝ)
    (ha:∀i,0≤a i)(he:∀i,0≤e i)(hb:∀i,0≤b i)
    (hA:JetBoth A a)(hE:JetBoth E e)(hB:JetBoth B b):
    PathBoth (measuredTwo A E B k)
      (‖k‖*(a 2*e 0*b 0+a 0*e 2*b 0+a 0*e 0*b 2+
        2*(a 1*e 1*b 0+a 1*e 0*b 1+a 0*e 1*b 1))):=by
  unfold measuredTwo
  have h1:=add3Both _ _ _ _ _ _
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.2.2 hE.1 hB.1)
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.1 hE.2.2 hB.1)
    (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.1 hE.1 hB.2.2)
  have h2:=add3Both _ _ _ _ _ _
    (twiceBoth _ _ (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.2.1 hE.2.1 hB.1))
    (twiceBoth _ _ (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.2.1 hE.1 hB.2.1))
    (twiceBoth _ _ (tripleBoth _ _ _ _ _ _ (ha _) (he _) (hb _) hA.1 hE.2.1 hB.2.1))
  convert scaledBoth _ _ k (pathBoth_add _ _ _ _ h1 h2) using 1
  ring

/-- The exact fixed actual curvature direction first derivative of
L^-1 A E B, with A=physical fine square root, E=actual open End,
B=actual coarse Gram inverse square root. -/
theorem measuredOne_signed (A:Jets (Slot nf) (Slot nf))(E:Jets (Slot nf) (Slot nc))
    (B:Jets (Slot nc) (Slot nc))(k:ℂ):
    signed (measuredOne A E B k)=k •
      (signed A.one*signed E.zero*signed B.zero+
       signed A.zero*signed E.one*signed B.zero+
       signed A.zero*signed E.zero*signed B.one):=by
  simp only [measuredOne,add3,triple,signed_scalePath,signed_addPath,signed_mulPath]

end
end OriginalActualMeasuredEndJets432

namespace OriginalActualMeasuredEndOrderedPairs432
open OriginalActualCompletePathMatrix948 OriginalActualMetricContourJets432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

/-- Exact reindex of the COMPLETE actual occurrence type, not just
equality of its positive row. The two derivative labels a,b and
physical intermediate slot x survive the rearrangement. -/
def aggregateProductEquiv {I J X Y Z:Type}[Fintype I][Fintype J][Fintype Y]
    (A:I→PathMatrix X Y)(B:J→PathMatrix Y Z)(x:X)(z:Z):
    (aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))).Path x z ≃
      (mulPath (aggregate A) (aggregate B)).Path x z where
  toFun p:=⟨p.2.1,⟨⟨p.1.1,p.2.2.1⟩,⟨p.1.2,p.2.2.2⟩⟩⟩
  invFun p:=⟨(p.2.1.1,p.2.2.1),⟨p.1,p.2.1.2,p.2.2.2⟩⟩
  left_inv p:=by rcases p with ⟨⟨a,b⟩,⟨y,p,q⟩⟩;rfl
  right_inv p:=by rcases p with ⟨y,⟨a,p⟩,⟨b,q⟩⟩;rfl

theorem actualAggregateProduct_coef {I J X Y Z:Type}[Fintype I][Fintype J][Fintype Y]
    (A:I→PathMatrix X Y)(B:J→PathMatrix Y Z)(x:X)(z:Z)
    (p:(aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))).Path x z):
    (aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))).coef x z p=
      (mulPath (aggregate A) (aggregate B)).coef x z (aggregateProductEquiv A B x z p):=rfl

theorem actualAggregateProduct_weight {I J X Y Z:Type}[Fintype I][Fintype J][Fintype Y]
    (A:I→PathMatrix X Y)(B:J→PathMatrix Y Z)(x:X)(z:Z)
    (p:(aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))).Path x z):
    (aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))).weight x z p=
      (mulPath (aggregate A) (aggregate B)).weight x z (aggregateProductEquiv A B x z p):=rfl

theorem actualAggregateProduct_absPrice {I J X Y Z:Type}[Fintype I][Fintype J][Fintype Y]
    (A:I→PathMatrix X Y)(B:J→PathMatrix Y Z)(x:X)(z:Z):
    absPrice (aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))) x z=
      absPrice (mulPath (aggregate A) (aggregate B)) x z:=by
  let F:=aggregate (fun ab:I×J=>mulPath (A ab.1) (B ab.2))
  let G:=mulPath (aggregate A) (aggregate B)
  letI:=F.finite x z
  letI:=G.finite x z
  change (∑ p:F.Path x z,‖F.coef x z p‖*F.weight x z p)=
    ∑ p:G.Path x z,‖G.coef x z p‖*G.weight x z p
  rw [←(aggregateProductEquiv A B x z).sum_comp
    (fun p=>‖G.coef x z p‖*G.weight x z p)]
  apply Finset.sum_congr rfl
  intro p _
  rfl

/-- The second Leibniz order really swaps the two derivative input
names BEFORE aggregation. Coefficients and path weights are unchanged
under the exact occurrence relabel, not a new summation assumption. -/
def swapDerivativeEquiv {I X Y:Type}[Fintype I]
    (A:I×I→PathMatrix X Y)(x:X)(y:Y):
    (aggregate (fun ab:I×I=>A (ab.2,ab.1))).Path x y ≃
      (aggregate A).Path x y where
  toFun p:=⟨(p.1.2,p.1.1),p.2⟩
  invFun p:=⟨(p.1.2,p.1.1),p.2⟩
  left_inv p:=by cases p; rfl
  right_inv p:=by cases p; rfl

theorem actualSwapDerivative_coef {I X Y:Type}[Fintype I]
    (A:I×I→PathMatrix X Y)(x:X)(y:Y)
    (p:(aggregate (fun ab:I×I=>A (ab.2,ab.1))).Path x y):
    (aggregate (fun ab:I×I=>A (ab.2,ab.1))).coef x y p=
      (aggregate A).coef x y (swapDerivativeEquiv A x y p):=rfl

theorem actualSwapDerivative_absPrice {I X Y:Type}[Fintype I]
    (A:I×I→PathMatrix X Y)(x:X)(y:Y):
    absPrice (aggregate (fun ab:I×I=>A (ab.2,ab.1))) x y=
      absPrice (aggregate A) x y:=by
  let F:=aggregate (fun ab:I×I=>A (ab.2,ab.1))
  let G:=aggregate A
  letI:=F.finite x y
  letI:=G.finite x y
  change (∑ p:F.Path x y,‖F.coef x y p‖*F.weight x y p)=
    ∑ p:G.Path x y,‖G.coef x y p‖*G.weight x y p
  rw [←(swapDerivativeEquiv A x y).sum_comp
    (fun p=>‖G.coef x y p‖*G.weight x y p)]
  apply Finset.sum_congr rfl
  intro p _
  rfl

/-- Physical fine/coarse measured End mixed A,E derivative placements
with two independent literal coarse curvature labels. -/
theorem actualMeasuredMixedAE_price (nf nc:ℕ)
    (A:Curvature nc→PathMatrix (Slot nf) (Slot nf))
    (E:Curvature nc→PathMatrix (Slot nf) (Slot nc))(x:Slot nf)(y:Slot nc):
    absPrice (aggregate (fun ab:Curvature nc×Curvature nc=>mulPath (A ab.1) (E ab.2))) x y+
      absPrice (aggregate (fun ab:Curvature nc×Curvature nc=>mulPath (A ab.2) (E ab.1))) x y=
      2*absPrice (mulPath (aggregate A) (aggregate E)) x y:=by
  rw [actualSwapDerivative_absPrice (fun ab:Curvature nc×Curvature nc=>mulPath (A ab.1) (E ab.2))]
  rw [actualAggregateProduct_absPrice]
  ring

end
end OriginalActualMeasuredEndOrderedPairs432
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_coef
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_weight
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_absPrice
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualSwapDerivative_coef
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualSwapDerivative_absPrice
#print axioms OriginalActualMeasuredEndOrderedPairs432.actualMeasuredMixedAE_price
