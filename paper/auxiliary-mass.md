# A mass that cancels the auxiliary one-point functions

[Step 5](main.tex#L171) · [Positive auxiliary vacuum](auxiliary.md) · [Exact finite evolution](fock.md#the-exact-finite-time-integral) · [Exact tests](check_auxiliary_mass.py)

In the [auxiliary integral](reflection.md#the-auxiliary-integral-on-the-articles-lattice)
keep the article's Wilson plaquette weight and the full evolution
scalar. Write $u$ for the evolution time and $m$ for the coefficient
of $B= X^T C X/2$ in the exponential. The physical mass remains zero.

Take an even matter period $N\ge4$, finite real $\beta$ and a smooth
[cutoff](../formal/overlay/Paper/Target.lean#L31-L39) such that the
index is divisible by four wherever the gauge weight is positive.
See the [two versions of the index bound](index-four.md).
The Wilson eigenvalues have absolute value at least
$\delta=\sqrt{19/25}$. If $128e^{-2u\delta}\le1$, then there exists

$$
 \boxed{-128e^{-2u\delta}<m\le-e^{-14u}\quad\text{with}\quad
  \langle B_+(x)\rangle_{u,m}=\langle B_-(x)\rangle_{u,m}=0
  \quad\text{at every site }x.}
$$

The brackets divide by the integrated auxiliary vacuum. The fields are
the two [subtracted bilinears](sources.md#which-bilinear-is-odd) in
the doubled variables. At $m=0$ both means are strictly positive.
The interval is independent of the period and the gauge coupling.
The selected value can depend on both. This is one finite-volume
condition. The relevant mass coefficient after blocking is a different
quantity.

## Differentiate before dividing

At fixed links let $H_W$ be the Hermitian Wilson kernel and put

$$
 D_u=\tfrac12(1+\gamma_5\tanh(uH_W)),\qquad
 D_{u,m}=D_u+m(1-D_u).
$$

By the [finite-time identity](auxiliary.md#every-coefficient-at-finite-time)
the vacuum at these links is

$$
 Z_U(m)=\det(1+e^{2uH_W})^{1/2}
        \frac{\operatorname{Pf}(C D_{u,m})}{\operatorname{Pf}C}.
$$

Let $Z(m)$ denote its integral against the Wilson weight and product
Haar measure. It is a polynomial. For $u>0$ the
[entry-channel argument](auxiliary.md#keep-just-the-entry-creations)
gives $Z(m)>0$ for every real $m$. A fixed-link polynomial need not
be positive for every negative mass.

To read each bilinear separately, assign a separate mass $m_i$ to
each spin pair $i$ at a given site, color and chirality. The
[contact rule](chiral-weights.md#the-mass-polynomial) inserts
$1+m_i(p_i-1)$, where $p_i$ is the ordered product of the two raw
gluinos. For $m_i\ne1$ factor out $1-m_i$ and add
$m_i/(1-m_i)$ to the diagonal on the two slots of $D_u$.
Let $P_i$ project on those slots. At common mass $m$, when
$D_{u,m}$ is invertible, logarithmic differentiation gives

$$
 2\frac{\partial_{m_i} Z_U}{Z_U}
 =-\frac2{1-m}
   +\frac{\operatorname{Tr}(P_iD_{u,m}^{-1})}{1-m}
 =\operatorname{Tr}(P_i A),\qquad
 A=(1-D_u)D_{u,m}^{-1}.
$$

Indeed the derivative of the square of a Pfaffian follows by
differentiating the determinant. The scalar removed at the first
step is responsible for the $-2$. The identity extends to $m=1$.
Summing over all pairs gives $2 Z_U'(m)=Z_U(m)\operatorname{Tr}A$.

For the integrated numerator, translations by two fine links move
a bilinear to any site. A displaced seam is restored by site signs
which cancel on a pair. A reflection in axis $i$ with spin matrix
$\gamma_i\gamma_5$ conjugates $H_W$ to minus the reflected kernel
and interchanges the chiralities. Thus $D_u$ is conjugated to the
reflected $D_u$. The scalar determinant is unchanged since
$\operatorname{Tr}H_W=0$. The two Pfaffian ratios have equal squares
and both equal one at $m=1$, hence agree as polynomials. The
one-point numerators agree first near $m=1$ by the trace formula
and then for every $m$ by polynomial equality. The class weight
and Haar measure are invariant under these operations. There are
$2N^4$ site and chirality labels, each containing three colors, so

$$
 \langle B_+(x)\rangle_{u,m}=\langle B_-(x)\rangle_{u,m}
   =\frac{Z'(m)}{N^4 Z(m)}.
$$

Only the signs of the derivative at two masses will require a
fixed-link inverse. No inverse is used at the selected zero.

## The sign near zero

Write $Y=D_{u,m}^{-1}$. Use the Hermitian part
$\operatorname{Re}A=(A+A^\dagger)/2$. Multiplication on both sides
gives the exact identity

$$
 \operatorname{Re}A
 =Y^\dagger\left[\frac{1-\tanh^2(uH_W)}4
       +m(1-D_u)^\dagger(1-D_u)\right]Y .
$$

The [four signed shifts](susceptibility.md#a-bound-at-every-period-from-three-on)
give $\|H_W\|\le7$. For $\rho=e^{-14u}$ the first term in brackets
is at least $\rho/(1+\rho)^2$ times the identity and
$\|1-D_u\|\le1/(1+\rho)$. For $0\le r<\rho$,

$$
 D_{u,-r}=\tfrac12\big[(1-r)1+(1+r)\gamma_5\tanh(uH_W)\big],
 \qquad
 \|D_{u,-r}v\|\ge\frac{\rho-r}{1+\rho}\|v\|.
$$

Thus $Z_U(-r)$ stays positive from $r=0$, where it is a positive
[principal minor](auxiliary.md#every-coefficient-at-finite-time).
The Hermitian part above is strictly positive. In particular
$Z'(-r)>0$. At $m=0$ one can read off a local bound.
Since $\|D_u\|\le1/(1+\rho)$, one has $Y^\dagger Y\ge(1+\rho)^2$.
Tracing the six slots of one bilinear gives

$$
 \langle B_\pm(x)\rangle_{u,0}\ge6e^{-14u}.
$$

## The opposite sign

Set $q=e^{-2u\delta}$ and take $128q\le r\le1$.
The singular values of $\gamma_5\tanh(uH_W)$ are at least
$(1-q)/(1+q)$. Using the reverse triangle inequality in the
other direction gives

$$
 \frac{r-q}{1+q}\|v\|\le \|D_{u,-r}v\|\le\|v\|.
$$

The same inequality holds as the time increases from $u$ to infinity
at fixed $r$. In this limit the **Pfaffian ratio** tends to the
massless overlap polynomial evaluated at $-r$. It is even by the
[index rule](chiral-weights.md#which-index-can-contribute) and strictly
positive at $r>0$ since its coefficients are nonnegative and sum to one.
The finite-time ratio is real by the principal minor formula and
cannot cross zero. The prefactor is positive, so $Z_U(-r)>0$.

Let $d=12N^4$. The [two-hop trace](susceptibility.md#a-bound-at-every-period-from-three-on)
for the massless overlap $D$ gives $\|1-D\|_{\rm HS}^2\ge d/98$,
where $\|M\|_{\rm HS}^2=\operatorname{Tr}(M^\dagger M)$.
The Wilson gap gives $\|D-D_u\|\le q/(1+q)$. Since
$A D_{u,-r}=1-D_u$,

$$
 \|A\|_{\rm HS}
 \ge\|1-D_u\|_{\rm HS}
 \ge\sqrt d\left(\frac1{\sqrt{98}}-\frac{q}{1+q}\right) >\frac{59}{640}\sqrt d .
$$

The first term in the square brackets of the Hermitian-part formula
is at most $q$ times the identity. Expand the norm of
$Y=1+(1+r)A$. Then

$$
\begin{aligned}
 \operatorname{Re}\operatorname{Tr}A
 &\le q\|Y\|_{\rm HS}^2-r\|A\|_{\rm HS}^2,\\
 (1-2q(1+r))\operatorname{Re}\operatorname{Tr}A
 &\le qd-\big(r-q(1+r)^2\big)\|A\|_{\rm HS}^2\\
 &<qd\left(1-124\left(\frac{59}{640}\right)^2\right)<0 .
\end{aligned}
$$

Here $1-2q(1+r)\ge31/32$ and
$124\cdot59^2-640^2=22044$. Consequently $Z'(-r)<0$.
Continuity of $Z'$ proves the claimed interval. In particular the
minimum of $Z$ on $[-1,0]$ occurs inside that interval. No
uniqueness of the mass is needed.

[The matrix check](check_auxiliary_mass.py) differentiates thirty
pair coefficients in two small paired systems. It also tests the
index restriction. On eight slots take two reference pairs and
the four paired eigenvalues $q^{-3},q,q,q$ of $e^{2uH_W}$, in
that order, with $q=1/256$. The trace of $H_W$ is zero, but the
index is two. The vacuum at $m=-1/2$ is
$(q^{-3}-1/2)(q-1/2)(1-q/2)^2<0$. This is a matrix example,
without an assertion that it comes from admissible gauge links.

If $a$ is the lattice spacing and $e^{-2u\delta}/a\to0$, this
choice satisfies $|m|/a\to0$ before blocking. Controlling the
mass after the interacting steps and the gauge-dependent factor
in $Z_U$ are still [required in Step 5](reflection.md#inputs-still-needed-in-step-5).
