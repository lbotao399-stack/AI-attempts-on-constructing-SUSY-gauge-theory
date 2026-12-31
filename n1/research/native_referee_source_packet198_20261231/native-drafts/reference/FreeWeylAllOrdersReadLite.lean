import WeylMonomialReadsLite
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One single Weyl monomial reader across *every* derivative order.
Order is selected by the monomial bidegree, not by a finite chart or
a fitted interpolation. Each homogeneous tensor obeys independent
permutation symmetry; no factorial enters the coefficient read. -/
noncomputable section
open scoped BigOperators
open WeylMonomialReadsLite
namespace FreeWeylAllOrdersReadLite
abbrev Mon:=(Fin 2⊕Fin 2)→₀ℕ
abbrev Spin:=MvPolynomial (Fin 2⊕Fin 2) ℂ

def degL(m:Mon):ℕ:=∑ i:Fin 2,m(Sum.inl i)
def degR(m:Mon):ℕ:=∑ i:Fin 2,m(Sum.inr i)

theorem sum_counts {α:Type*}[Fintype α](x:α→Fin 2):
    ∑ b:Fin 2,counts x b=Fintype.card α:=by
  simp only[counts,Finset.sum_apply,Finsupp.single_apply]
  rw[Finset.sum_comm]
  simp

theorem bideg {α γ:Type*}[Fintype α][Fintype γ]
    (x:α→Fin 2)(y:γ→Fin 2):
    degL(biCounts x y)=Fintype.card α ∧ degR(biCounts x y)=Fintype.card γ:=by
  simp only[degL,degR,biCounts_left,biCounts_right,sum_counts,and_self]

def leftValue(q:ℕ)(J:∀ r,(Fin(r+q)→Fin 2)→(Fin r→Fin 2)→ℂ)(m:Mon):ℂ:=
  componentValue (J(degR m))m

def rightValue(q:ℕ)(J:∀ r,(Fin r→Fin 2)→(Fin(r+q)→Fin 2)→ℂ)(m:Mon):ℂ:=
  componentValue (J(degL m))m

def leftRead(q:ℕ)(J:∀ r,(Fin(r+q)→Fin 2)→(Fin r→Fin 2)→ℂ):Spin→ₗ[ℂ]ℂ:=
  (Finsupp.linearCombination ℂ (leftValue q J)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

def rightRead(q:ℕ)(J:∀ r,(Fin r→Fin 2)→(Fin(r+q)→Fin 2)→ℂ):Spin→ₗ[ℂ]ℂ:=
  (Finsupp.linearCombination ℂ (rightValue q J)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem leftValue_monomial(q:ℕ)(J:∀ r,(Fin(r+q)→Fin 2)→(Fin r→Fin 2)→ℂ)
    (hL:∀ r(σ:Equiv.Perm(Fin(r+q)))x y,J r(x∘σ)y=J r x y)
    (hR:∀ r(τ:Equiv.Perm(Fin r))x y,J r x(y∘τ)=J r x y)
    (r:ℕ)(x:Fin(r+q)→Fin 2)(y:Fin r→Fin 2):
    leftValue q J (biCounts x y)=J r x y:=by
  have e:degR(biCounts x y)=r:=by simpa using (bideg x y).2
  unfold leftValue
  rw[e]
  exact componentValue_counts (J r)(hL r)(hR r)x y

theorem rightValue_monomial(q:ℕ)(J:∀ r,(Fin r→Fin 2)→(Fin(r+q)→Fin 2)→ℂ)
    (hL:∀ r(σ:Equiv.Perm(Fin r))x y,J r(x∘σ)y=J r x y)
    (hR:∀ r(τ:Equiv.Perm(Fin(r+q)))x y,J r x(y∘τ)=J r x y)
    (r:ℕ)(x:Fin r→Fin 2)(y:Fin(r+q)→Fin 2):
    rightValue q J (biCounts x y)=J r x y:=by
  have e:degL(biCounts x y)=r:=by simpa using (bideg x y).1
  unfold rightValue
  rw[e]
  exact componentValue_counts (J r)(hL r)(hR r)x y

theorem leftRead_products(q:ℕ)(J:∀ r,(Fin(r+q)→Fin 2)→(Fin r→Fin 2)→ℂ)
    (hL:∀ r(σ:Equiv.Perm(Fin(r+q)))x y,J r(x∘σ)y=J r x y)
    (hR:∀ r(τ:Equiv.Perm(Fin r))x y,J r x(y∘τ)=J r x y)
    (r:ℕ)(x:Fin(r+q)→Fin 2)(y:Fin r→Fin 2):
    leftRead q J ((∏ i,MvPolynomial.X(Sum.inl(x i)))*(∏ j,MvPolynomial.X(Sum.inr(y j))))=J r x y:=by
  rw[show (∏ i,MvPolynomial.X(Sum.inl(x i)):Spin)=MvPolynomial.monomial(counts(Sum.inl∘x))1 from
    prod_X_monomial(Sum.inl∘x),
    show (∏ j,MvPolynomial.X(Sum.inr(y j)):Spin)=MvPolynomial.monomial(counts(Sum.inr∘y))1 from
    prod_X_monomial(Sum.inr∘y),MvPolynomial.monomial_mul,one_mul]
  change (Finsupp.linearCombination ℂ(leftValue q J))(Finsupp.single(biCounts x y)(1:ℂ))=_
  simp[leftValue_monomial q J hL hR r x y]

theorem rightRead_products(q:ℕ)(J:∀ r,(Fin r→Fin 2)→(Fin(r+q)→Fin 2)→ℂ)
    (hL:∀ r(σ:Equiv.Perm(Fin r))x y,J r(x∘σ)y=J r x y)
    (hR:∀ r(τ:Equiv.Perm(Fin(r+q)))x y,J r x(y∘τ)=J r x y)
    (r:ℕ)(x:Fin r→Fin 2)(y:Fin(r+q)→Fin 2):
    rightRead q J ((∏ i,MvPolynomial.X(Sum.inl(x i)))*(∏ j,MvPolynomial.X(Sum.inr(y j))))=J r x y:=by
  rw[show (∏ i,MvPolynomial.X(Sum.inl(x i)):Spin)=MvPolynomial.monomial(counts(Sum.inl∘x))1 from
    prod_X_monomial(Sum.inl∘x),
    show (∏ j,MvPolynomial.X(Sum.inr(y j)):Spin)=MvPolynomial.monomial(counts(Sum.inr∘y))1 from
    prod_X_monomial(Sum.inr∘y),MvPolynomial.monomial_mul,one_mul]
  change (Finsupp.linearCombination ℂ(rightValue q J))(Finsupp.single(biCounts x y)(1:ℂ))=_
  simp[rightValue_monomial q J hL hR r x y]

#print axioms FreeWeylAllOrdersReadLite.bideg
#print axioms FreeWeylAllOrdersReadLite.leftRead_products
#print axioms FreeWeylAllOrdersReadLite.rightRead_products
end FreeWeylAllOrdersReadLite
