# Strict Majorana normalization beyond the pointwise Pfaffian range

**23 November 2026.** This note extends the finite-volume Wilson--Majorana
reflection result in the [previous proof, pinned at commit 7dd2f9a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123/wilson_majorana_reflection.md).
It proves a positive normalization on dyadic open time slabs for
$0\leq\kappa\leq1/6$, with an explicit lower bound for
$\kappa<1/6$. It does
not prove an interacting critical mass, a continuum limit, or supersymmetry
restoration. The gauge group remains $SU(2)$, and there is exactly one
adjoint Majorana field.

## 1. Statement and conventions

Keep a finite periodic spatial lattice, with $V_s$ spatial sites and
$3V_s$ positively oriented spatial bonds. Temporal ends are open:
hoppings and plaquettes leaving the slab are omitted. Every link has
normalized Haar measure.

The plaquette weight $W$ is continuous and nonnegative, is positive on
a neighborhood of the identity, and has an absolutely uniformly
convergent character expansion with nonnegative coefficients. The
ordinary Wilson weight and the smooth admissible autocorrelation weight
of the previous reflection proof both satisfy these assumptions.

The coefficient of the trivial representation is exactly

$$
 a_0=\int_{SU(2)} W(U)\,\mathrm dU>0.
$$

Let $Z_n$ be the gauge-and-one-Majorana partition function on $n$
open time slices with this same spatial lattice and these same bare
parameters. Let $Z_{g,1}$ be the pure-gauge partition function on one
time slice; it includes the spatial plaquettes only.

On even slabs use precisely the reflection-compatible Berezin
orientation of the previous note. For an odd standalone slab the
orientation can be chosen arbitrarily and then kept fixed. In particular,
the proof below uses $\lvert Z_1\rvert$, never an unproved positive sign
for a canonically ordered one-slice Pfaffian.

**Theorem.** For every integer $j\geq1$, on $N_t=2^j$ time slices,

$$
\boxed{
 Z_{N_t}\geq
 a_0^{\,3V_s(N_t-1)}
 (Z_{g,1})^{N_t}
 (1-6\kappa)^{\,6V_sN_t}
 \ >\ 0,
 \qquad 0\leq\kappa<\frac16.
}
$$

At the endpoint $\kappa=1/6$, the normalization is also strictly
positive by Section 4, although the displayed explicit bound vanishes.
The unnormalized joint link-reflection inequality, already valid for
all $\kappa\geq0$, therefore becomes a normalized inequality throughout
$0\leq\kappa\leq1/6$ on the stated dyadic slabs:

$$
 \langle\Theta(F)F\rangle\geq0
$$

for every gauge-invariant polynomial $F$ supported in the positive
half. This is a statement about the joint gauge-and-Majorana functional.
It does not require a nonnegative Pfaffian on each gauge background.

## 2. An exact doubling inequality

Split a slab of length $2L$ across its middle link plane. Open temporal
boundary conditions allow every temporal link to be set to the identity
by a recursive site gauge transformation. Normalized Haar invariance,
and determinant one of every adjoint site transformation, make the
removed temporal-link integrals exactly one. There is no temporal
holonomy and no remaining delta-function constraint coupling the two
halves.

After this change of variables, the two halves have independent product
Haar measures. Their internal fermion actions and plaquette factors are
exactly those of standalone open $L$-slice slabs. No seam plaquette or
seam hopping is counted in either half.

The positive half-density is the product of its internal gauge weights
and its Majorana exponential. Denote it by $B$, as in the previous
proof; the opposite half-density is $\Theta(B)$. Each of the
$3V_s$ seam plaquettes consists of one spatial bond in each boundary
slice. Its character expansion has the form

$$
 W(U_-^{-1}U_+)
 =
 a_0+
 \sum_{\substack{\text{nontrivial irreducible}\\\text{representations}}}
 (\text{nonnegative coefficient})
 \sum_{a,b}
 \overline{D_{ab}(U_-)}D_{ab}(U_+).
$$

Here $D_{ab}$ is a matrix entry of the indicated unitary
representation. Each summand is a reflected square. The constant
$a_0$ is the trivial-character contribution, without an extra
representation-dimension factor.

The seam Majorana exponential is also a finite sum of reflected
squares. Indeed the previous direct one-Majorana calculation gives

$$
 -S_{\mathrm{cross}}
 =\kappa\chi_-^T C(1-\gamma_0)\chi_+
 =\sum_a\Theta(F_a)F_a,\qquad
 F=\sqrt{\frac{\kappa}{2}}(1-\gamma_0)\chi_+.
$$

Every $\Theta(F_a)F_a$ is even and has square zero. Thus the
exponential is a product of factors
$1+\Theta(F_a)F_a$, including the constant term $1$. No Dirac
determinant or square-root argument enters.

Expand the crossing factors in this reflected-square decomposition and
perform the Haar and Berezin integrations. Every resulting term is
nonnegative by the bare cone inequality. Retain only the trivial
representation in every seam gauge factor and the degree-zero term
in every seam fermion factor. This gives

$$
\boxed{
 Z_{2L}\geq a_0^{3V_s}\lvert Z_L\rvert^2.
}
$$

This comparison is made **after integration**, term by term in a
nonnegative sum. It is not a pointwise comparison of Grassmann
integrands, and it does not discard signed Pfaffian contributions.
Absolute uniform convergence of the character expansion and the finite
Grassmann algebra justify the expansion and its integration.

For completeness, a half slab has $12LV_s$ Grassmann generators.
Reflection has determinant one in each four-spin block, and reversal
of all $12LV_s$ generators has sign
$(-1)^{(12LV_s)(12LV_s-1)/2}=1$. The bare integral of
$\Theta(B)B$ therefore equals the squared modulus of the complete
half-slab integral, including its gauge integral. Any choice of
half-slab Berezin orientation disappears in this modulus.

## 3. A strictly nonzero one-slice base

On one time slice the temporal hoppings are absent. Its Wilson matrix is

$$
 D_3=1-\kappa\sum_{i=1}^3
 \bigl((1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger\bigr),
$$

where $T_i$ is the unitary spatial covariant shift in the real adjoint
representation. Consequently

$$
 \frac{D_3+D_3^\dagger}{2}
 =1-\kappa\sum_{i=1}^3(T_i+T_i^\dagger)
 \geq(1-6\kappa)1.
$$

For $\kappa<1/6$ this is strictly positive on every background, so
all $12V_s$ singular values of $D_3$ are at least $1-6\kappa$.
Gamma-five Hermiticity makes its determinant real. Interpolating
continuously from zero hopping, without encountering a zero,
keeps that determinant positive. Since
$\operatorname{Pf}(CD_3)^2=\det D_3$, the Pfaffian is real and
has its fixed zero-hopping sign on every background. In particular,

$$
 \lvert\operatorname{Pf}(CD_3)\rvert
 \geq(1-6\kappa)^{6V_s}.
$$

The sign is independent of the background, so the nonnegative gauge
weight cannot produce a cancellation in the one-slice integral:

$$
\boxed{
 \lvert Z_1\rvert\geq Z_{g,1}(1-6\kappa)^{6V_s}>0.
}
$$

The positivity of $Z_{g,1}$ follows from the open set of links close
to the identity. The familiar spatial bound $1-6\kappa$ also occurs
in Lüscher's Wilson--Dirac transfer construction. Here it is used only
for the one-slice Majorana base, and the direct cone doubling argument
supplies the rest.

The one-slice orientation matters: in the explicit spin basis used by
the accompanying certificates, $\operatorname{Pf}(C)=-1$.
For the single spatial site used there the one-slice canonical
Pfaffian is negative, while the even-slab zero-hopping Pfaffian is
positive. The absolute values above account for this exactly.

## 4. Strictness at the endpoint

At $\kappa=1/6$, the one-slice Hermitian part is exactly

$$
 \frac{D_3+D_3^\dagger}{2}
 =
 \frac16\sum_{i=1}^3(1-T_i)^\dagger(1-T_i)
 \geq0.
$$

The limit from $\kappa<1/6$ shows that the Pfaffian on every
background has its fixed zero-hopping sign or is zero. It remains to
exhibit a positive-gauge-weight open set where it is nonzero.

Write $N_1,N_2,N_3$ for the three positive integer spatial periods.
Choose constant spatial links

$$
 U_1=\exp(\mathrm i\epsilon\sigma_1),\qquad
 U_2=\exp(\mathrm i\epsilon\sigma_2),\qquad U_3=1,
 \qquad
 0<\epsilon<\frac{\pi}{\max(N_1,N_2)},
$$

where $\sigma_1,\sigma_2$ are the first two Pauli matrices. Take
$\epsilon$ sufficiently small that every spatial commutator
plaquette is in the open set where $W>0$. This is possible because
all these plaquettes approach the identity as $\epsilon$ decreases
to zero.

A field in the kernel of the displayed Hermitian part must satisfy
$T_i\chi=\chi$ in each direction. Transport around the first
periodic cycle then forces its color value into the fixed axis of
$\operatorname{Ad}(U_1^{N_1})$; transport around the second cycle
forces it into the distinct fixed axis of
$\operatorname{Ad}(U_2^{N_2})$. Both adjoint rotations are
nonidentity because
$0<N_i\epsilon<\pi$ for $i=1,2$. Their fixed axes intersect
only at zero. This applies to every spin value, so the kernel is zero.

The finite-dimensional Hermitian part is therefore strictly positive
on this background. Its positivity, nonzero Pfaffian, and positivity
of every gauge plaquette weight persist on an open neighborhood.
That neighborhood has positive Haar measure. Since Pfaffian signs
cannot cancel anywhere at this endpoint,

$$
 \lvert Z_1\rvert>0\qquad\text{at }\kappa=\frac16.
$$

The doubling inequality consequently gives $Z_{2^j}>0$ at
$\kappa=1/6$ for every $j\geq1$.

## 5. Iteration and limits of the result

Repeated doubling gives

$$
 Z_{2^j}\geq
 a_0^{\,3V_s(1+2+\cdots+2^{j-1})}
 \lvert Z_1\rvert^{2^j}
 =
 a_0^{\,3V_s(2^j-1)}
 \lvert Z_1\rvert^{2^j}.
$$

Substituting the one-slice bound proves the theorem. Finiteness follows
from compactness of the link space and the finite Pfaffian polynomial.

The dyadic restriction is substantive: the argument as given does not
prove strictness for every non-dyadic even slab in the entire interval.
It provides an infinite sequence of finite regulators beyond
$\kappa=1/8$. The lower bound depends on volume and is not a uniform
continuum compactness estimate.

No interacting critical trajectory has been located or shown to remain
inside this interval. No positive one-step transfer operator,
supersymmetric Ward identity, thermodynamic limit, nontrivial continuum
limit, or mass gap follows merely from this finite-volume theorem.

## 6. Exact checks and a signed-background example

The accompanying verify_dyadic_majorana_normalization.py uses rational
arithmetic, including rational $SU(2)$-adjoint link rotations. It
checks the one-slice lower bounds and the reflected-pair inequality on
noncommuting spatial backgrounds at $\kappa=1/7$ and $83/500$.
It also checks the Pfaffian algorithm against exact determinants. At
the endpoint, the single-site links specified by
$(20,1,0,0),(20,0,1,0),(1,0,0,0)$ give exactly

$$
 \frac{D_3+D_3^\dagger}{2}
 =1_{\mathrm{spin}}\otimes
 \operatorname{diag}\left(\frac2{1203},\frac2{1203},\frac4{1203}\right),
 \qquad
 \operatorname{Pf}(CD_3)=-\frac{256}{18849725007129}\ne0.
$$

A non-reflected two-slice background has a strictly negative Pfaffian
at $\kappa=83/500<1/6$. The three links on each time slice are
specified by the following real quaternion representatives. The tuple
$(w,x,y,z)$ means the $SU(2)$ matrix
$(w1-\mathrm i(x\sigma_1+y\sigma_2+z\sigma_3))/
\sqrt{w^2+x^2+y^2+z^2}$.
Its adjoint rotation is rational; the certificate therefore needs no
square-root or floating-point evaluation:

| Time slice | First spatial link | Second spatial link | Third spatial link |
|---|---|---|---|
| 0 | $(20,2,0,-1)$ | $(20,-1,-3,1)$ | $(20,-2,0,-1)$ |
| 1 | $(20,0,-1,1)$ | $(20,0,1,3)$ | $(20,1,1,0)$ |

With identity temporal links and one periodic spatial site, the exact
twenty-four by twenty-four Majorana matrix has

$$
 \operatorname{Pf}(CD_W)=
 -\frac{220971956323202198937139040911795322960363162791}
 {743251481933334731580455638468265533447265625000000000000}
 <0.
$$

This is an ordinary Wilson-weight background; no claim is made that
it lies in the support of every admissible weight. It proves that the
larger interval cannot generally be justified by pointwise Pfaffian
positivity. The full gauge integral is strictly positive by the theorem.
The finite certificates check concrete instances; the all-volume
statement is proved by Sections 2--5, not inferred from those instances.

## Primary sources

1. K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*,
   Annals of Physics **110** (1978), 440--471.
   https://doi.org/10.1016/0003-4916(78)90039-8
   The positive-cone lattice-fermion method is the relevant prior framework.
2. Y. Kikukawa and K. Usui, *Reflection Positivity of Free Overlap
   Fermions*, Physical Review D **82** (2010), 114503, Sections III--IV.
   https://arxiv.org/pdf/1005.3751
   This source describes the reflected-square algebra and the Majorana
   reflection convention; its free-overlap result is not being applied
   to an interacting Wilson or overlap kernel.
3. M. Lüscher, *Construction of a selfadjoint, strictly positive transfer
   matrix for Euclidean lattice gauge theories*, Communications in
   Mathematical Physics **54** (1977), 283--292, equation (13) and the
   paragraph following it.
   https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf
   The source proves $B\geq1-6|\kappa|$ for the spatial Wilson matrix.
   Its Dirac transfer theorem is not substituted for this one-Majorana
   proof.
