# Recovering an order bound from the nonnegative Taylor coefficients

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We give a lemma for passing
from a profile identity at each physical weight cut to
an order bound at the origin. It is useful when a kernel
is known only as a **distribution** of its insertion
position. No pointwise value of that kernel will be
used.

## 1. Setup

Use the full polynomial jet algebra of the free curvature
and spin letters, before their linear equations, and its
quotient by those equations. Take color invariants in
each. Denote these algebras by $A,B$ and the quotient by
$\pi$. We can also restrict the inputs to a polynomial
algebra on a free homogeneous section, with a copy of
a curvature jet in each derivative order. Use the weight
$w$ including derivatives. The quotient and the
translations preserve the linear equations. Put
\[
                    T_y=e^{y\cdot\partial}\pi
\]
for the corresponding homomorphism, acting on colors
before restriction. For section inputs use the restriction
of this formula. The target completion uses output
weight. The variables $y$ are four real displacements
in a fixed ball. Work either over $\mathbb C$ or
coefficientwise in the sequence ring of
[Slot transfer §2](slot-transfer.md). A distribution
in the latter convention is tested on each fixed
smooth compact test in the ball. Multiplication
by a smooth function is defined by multiplying the
test. We use no topology on the sequence ring.

Suppose $F(y)$ is a linear map on these inputs with
distributional values in the completed output. It has
order at most $m$ with respect to $T_y$ in the sense
of the signed differences of [Invariant order (1)](invariant-order.md).
A combination of kernels on at most $m$ selected slots
with all other factors sent by $T_y$ has this property.
Assume
\[
        F(y)_{u,w}\text{ is a polynomial in }y
                       \quad\text{whenever }u\ge w,               \tag{1}
\]
where $u$ denotes output weight. There is no common
upper bound required on the degrees of these polynomials.
In applications (1) results from moving a center test
by a distance $y/M$ and reading through a cut $u$
containing the entire input. For $u<w$ such a
translation formula can involve unknown higher terms.

**Lemma.** On the punctured ball all coefficients of
$F$ are polynomials, and their unique polynomial
extensions have order at most $m$ relative to $T_y$.
In particular each of the shifts $d\ge0$ of
$F(0)_{w+d,w}$, determined solely by (1), has order
at most $m$ relative to $\pi$. This makes no assertion
about a representative of an unknown negative
coefficient at $y=0$.

## 2. Extra factors of arbitrarily large weight

Fix a word $P$ and a coefficient of weight $u<w(P)$.
Work in independent linear coordinates of the free
quotient before taking color invariants. Retain all
output letters through $u$. Take a curvature component
$F_*$ with the remaining indices fixed, an integer
$D>u+1$ and a complex null covector $p$ with a
Maxwell plane-wave polarization nonzero on $F_*$.
Choose $e$ with $p(e)\ne0$. Use the even invariant
\[
                  H=\partial_e^D F_*\cdot\partial_e^D F_* .
\]
For a section lift this same polynomial in the free
coordinates. Choose $s\ge1$. On the higher output
letters make the following graded specialization.
Keep just the curvature of derivative order $D+s$,
setting its components equal to the homogeneous
plane-wave jet of that order, on one nonisotropic
color, times a variable $z$ of weight $D+s+2$.
All other higher letters are zero. Maxwell and
Bianchi are homogeneous at each derivative order,
so this gives a homomorphism. In the resulting
coordinates
\[
             T_y H=c\,(p\cdot y)^{2s}z^2,\qquad c\ne0 .            \tag{2}
\]
Indeed neither of the two factors can contribute
at a lower order and their Taylor denominators are
both $s!$. A suitable polarization exists on either
curvature chirality: in two-spinor coordinates take
$p=\lambda\tilde\lambda$ with polarization
$\lambda_\alpha\lambda_\beta$ or
$\tilde\lambda_{\dot\alpha}\tilde\lambda_{\dot\beta}$.
One may vary $F_*$ and $e$ with $p$.

Write $B_i(y)$ for the coefficient of the chosen
low monomial times $z^{2i}$ in
$(\Delta_H^i F)(P)$ after this specialization.
In particular $B_0$ is the desired coefficient.
Expanding successive differences in the even input
$H$ gives for $n\ge m$
\[
 [\text{low monomial}\ z^{2n}]\, F(PH^n)
       =\sum_{i=0}^m {n\choose i}
                   (c(p\cdot y)^{2s})^{n-i}B_i(y).                \tag{3}
\]
This is the binomial identity for the commuting
operations of precomposing by multiplication by $H$
and multiplying the output by $T_y H$. The excess
on the left is $u-w(P)+2sn$, eventually nonnegative.
Take $m+1$ consecutive sufficiently large integers
$n$ starting at $n_0$. Multiply the equations by
$(c(p\cdot y)^{2s})^{n_0+m-n}$ and invert the
binomial matrix. It is nonsingular since the
columns evaluate a degree-graded polynomial basis
on distinct integers. Thus
\[
               (p\cdot y)^{2s(n_0+m)}B_0(y)
                      \text{ is a polynomial}.                    \tag{4}
\]
No division by a coordinate has taken place on the ball.
Choose four linearly independent complex null covectors
(for example the four matrix units). The same construction
holds for each, and the low coefficient has not changed.
Use a common positive power in (4) by increasing the
exponents if necessary.

## 3. Extension and application

Let $L_i$ denote the four linear forms and $P_i=L_i^aB_0$
the resulting polynomials. Then $L_j^a P_i=L_i^a P_j$ as
polynomials since the equality holds on all smooth tests.
The forms are independent coordinates, so comparison of
powers of $L_i$ implies $P_i$ is divisible by $L_i^a$.
The quotients agree, giving a common polynomial. The
same proof works over a complex vector space by the
finite coefficient comparisons. On the region $L_i\ne0$
one may divide the test by $L_i^a$, hence the original
coefficient agrees with the common polynomial there.
These regions cover the punctured ball. Any term
supported only at zero is immaterial for this step.

Extend each coefficient by its polynomial on the
punctured ball. The difference identities with $m+1$
blocks are polynomial identities since at every output
weight they involve only finitely many Taylor terms.
They hold on a nonempty open set, hence also at zero.
At zero $T_0=\pi$ preserves weight, so the identities
split by weight shift. On nonnegative shifts evaluation
at zero has used just (1). This proves the lemma.

Here is a useful variant. Suppose the calculation on
a single field of weight $w$ and a test $\phi$ at
output cut $u\ge w$ gives a top component
\[
    \int \phi(y) P_{u,w}(y)\,dy
       = F_{u,w}(\phi)+
             \int\phi(y) C_u\big((e^{y\cdot\partial}v)_{\le u}\big)\,dy ,
                                                                    \tag{5}
\]
where $P_{u,w}$ is a polynomial, $C_u$ is just a
linear map on the truncated free input and $v$
is the input word. The exponential in the last
term can be on the full polynomial list before
equations. No order bound on $C_u$ is assumed.
Then $F$ satisfies (1) if the same distributional
operator gives its entries in (5) at each $u$.
If $P_{u,w}(0)$ is an operator of order at most
$m'$ relative to $\pi$ for each fixed nonnegative
shift, the same holds for the family $C_{w+d}(v)$
with bound $\max(m,m')$. Indeed the last integral
is polynomial testing separately for each input
cut. Set $y=0$ after using the lemma. This
recovers a uniform order independently of the
weight, even though the higher coefficients of
$P_{u,w}$ were arbitrary.

One cannot just use a moment-zero bump in (5)
and discard the Taylor series on unselected
letters. Its nonconstant terms may multiply an
unknown distribution and survive the integration.
The additional invariant factors in (3) are what
allow specialization without that step.
