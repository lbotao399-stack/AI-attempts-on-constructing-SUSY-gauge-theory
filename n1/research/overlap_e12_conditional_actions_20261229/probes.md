# Recovering a change of clover scale with actual extra measurements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

Use [Replacement §§1–3](replacement.md) throughout. Fix the
degree, period and all data bounds. The comparison is made
at the original cutoff. In particular the fine Haar law is
the one from Frames for the **whole** product.

## 1. The covariance at the fine links

For real six-run row data put all six planes in one real
pre-Hilbert space by the symmetric form
$A_N=\kappa\,\delta_{pp'} K_N$ of Replacement §3.
We prove positivity at each fine Haar realization. Fix a
fine site, plane and transverse coordinates of the lower
corner on axes $3,1,4$. Every cell in this group containing
the site starts on the same line parallel to axis 2.
Its straight initial run reaches the second coordinate of
the site. Apply the inverse adjoint of this run to its
color **test** to express that test at the common point
on the line. Inner products now give exactly the connectors
in $K_N$, since the shared ends cancel. Use the prescribed
common lifts, or lift the corners back from the site by
their nonnegative offsets less than $n/32$ with the endpoint
included when needed. The same group is used on both
sides. Sum the squared norms over sites, planes and
transverse groups, multiplying by $\kappa$. This gives
$A_N$ on the diagonal. Polarization proves the assertion.
Complex data use the bilinear extension, with real and
imaginary parts included separately for all positivity
arguments.

For sides $h\le k$ with $k/h=3^j$, one aligned smaller
cell meets at most one larger cell. At most $3^j$ smaller
ones contribute to a given larger cell because of the three
equal transverse coordinates. The scalar absolute entry per
overlap, without the two root weights, is at most
$h^4/(h^2 k^2)=3^{-2j}$ for unit profiles. Cauchy–Schwarz
on the participating roots gives
$3^{-3j/2}\|c_h\|_2\|c'_k\|_2$. Here and below include
fixed component constants if needed. Sum over smaller
sides at fixed $j$ by Cauchy–Schwarz and then over both
directions. This bounds the **sum of absolute weights** by
$$
     C_* = 1+2\sum_{j\ge1}3^{-3j/2}                                \tag{1}
$$
per component, uniformly in the links, support and number
of widths. It applies to the four-run direction as well.
Thus a list of $m$ normalized real clovers has Gram matrix
$A$ with $0\le A\le MI$ for a deterministic $M>0$, for
example one plus the sum of the diagonal caps. We allow
zero rows and exact repetitions.

## 2. Measuring products of hidden entries

Fix a finite list of clover rows $z_i$. The entries $A_{ij}$
need not be functions of the observed graph. We claim that
multiplication of the comparison for a word by any fixed
polynomial in these entries is implemented, up to vanishing
error, by a finite sum of **ordinary products of allowed
rows** against that word. Constants in this claim can depend
on that polynomial. There is no alteration of the word or
of its test.

For a monomial use one extra pair of clovers for each factor
$A_{ij}$. In pair number $r$ take $z_i,z_j$ with both profiles
multiplied at each fine site $v$ by the same deterministic
sign $\chi_r(v)$. For the old clovers use $\chi_0=1$.
Each signed row is allowed by
[Shrinking §1](../overlap_adjoint_20261205/overlap_shrinking_compensation_dec29.md).
The wanted contraction is exact since $\chi_r^2=1$. When the
two labels come from different groups their inner sum over
an overlapping cell contains $\chi_r\chi_s$. Choose signs
first by giving every $r>0,v$ an independent uniform sign
for the purpose of the following finite averaging only.
For $r\ne s$ and deterministic unit coefficients $w(v)$
bounded in modulus by one,
$$
 \mathbb E_\chi\left|
   \sum_{v\in I_h\cap I_k} w(v)\chi_r(v)\chi_s(v)\right|^2
      =\sum_{v\in I_h\cap I_k}|w(v)|^2\le h^4
                 \qquad(h\le k).                                  \tag{2}
$$
The mean of the absolute value is at most $h^2$.
Take absolute values after that site sum. Each connector
is independent of the site **in this pair of cells** and
has norm one. Consequently (1) bounds the expected sum of
the absolute cross weights by $C_* H_N^{-2}$ times the
fixed data bounds. Sum over every unwanted pair and choose
a deterministic assignment no worse than the sum of the
averages. It works simultaneously for every link assignment
and every test, with no auxiliary signs in the physical law.
[SignedProfiles.lean](SignedProfiles.lean) proves the
orthogonality on the full sign cube by a one-site flip,
both for two new groups and against the unchanged group.
[RootAverages.lean](RootAverages.lean) gives the finite
second and first moment calculation and selection.

Now expand the augmented Wick product. In each wrong
pairing there is a cross edge costing $O(H_N^{-2})$.
All clover entries have the uniform bound (1). The
remaining tree entries have bounded moments of each fixed
order as in
[Table (1)](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
and [Sewing §4](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
Equivalently use the product Haar column argument in
[Roots §2](roots.md). Hölder gives $O(H_N^{-2})$ for
the whole integrated error in coefficient variation,
including joint Borel tests. On this fixed enlarged
list apply the unvaried comparison of Replacement §3.
Its error is $O_{t,d}(y^{-1/60})$. Thus a hidden covariance
polynomial is a test by the original measurement products
to these errors. Multiple copies have introduced neither
an independent gauge draw nor an independent fermion.

For fixed positive widths one may instead include the
finitely many connector products in the observed grid.
Their coefficients use the same physical quadratures. This
version needs no auxiliary changing sign profiles on the
fixed-width test space. Use truncation for fixed completed
rows as in [Descent](descent.md).

## 3. A polynomial probe for changing the variance

Work at fixed fine links in $\tau_N$ with $z=(z_1,\ldots,z_m)$
as above. Write $z$ too for the resulting real Gaussian
coordinates, which exist by §1 and are used only to compute
the clover Wick moments. Let $c$ be nonzero and real, and
$B$ any real symmetric matrix for the moment. For degree
at most $b$ use
$$
 W_{B,c}(z)=\sum_{r=0}^{\lfloor b/2\rfloor}
       \frac{(c^2-1)^r}{2^r r!}
       \sum_{i_1,j_1,\ldots,i_r,j_r}
       \left(\prod_{l=1}^r B_{i_l j_l}\right)
       :z_{i_1}z_{j_1}\cdots z_{i_r}z_{j_r}:_A .                   \tag{3}
$$
The final polynomial is the coefficient obtained by the
indicated derivatives at $u=0$ of
$\exp(u^T z-u^TAu/2)$. Equivalently expand disjoint
internal pairs with factor $-A_{ij}$ on each pair and
the ordinary product on the other positions. This
definition handles repeated indices.

On any word of at most $b$ clovers $z'_l$, possibly from
outside the chosen list, insertion of (3) changes their
covariance from $A'$ to
$$
          A'+(c^2-1)K B K^T,\qquad K_{li}=A_N(z'_l,z_i).           \tag{4}
$$
Indeed multiply the generating exponential by
$\exp(t^T z')$ before the Gaussian expectation. The
result is $\exp(t^TA't/2+t^TKu)$. After the $u$ derivatives
and weighted sum, the second factor becomes the exponential
of $(c^2-1)t^TKBK^Tt/2$ through degree $b$ in $t$.
This proves (4) with exactly the factor in (3). All
statements are polynomial identities in finitely many
source coefficients. No Gaussian density is divided out.
Odd and gauge factors in the word are spectators because
the clover has no passive edge into those factors. They
can still depend on the very same gauge links.

## 4. Conditioning without a spectral lower bound

Take $n_0\ge1$ independent of the lattice size. Use
$$
 B=B_{n_0}(A)=\frac1M\sum_{r=0}^{n_0-1}(I-A/M)^r .                 \tag{5}
$$
Thus (3) is a finite polynomial in the entries of $A$ and
actual clover letters. Expand it as such and implement all
coefficients by §2, counting the ordinary letters of (3)
among the old clovers. The degree is fixed before the
cutoff limit. The cost of that implementation need not
be bounded as $n_0$ grows.

At each eigenvalue $\lambda=M x$, $0\le x\le1$, the
captured fraction is $1-(1-x)^{n_0}\in[0,1]$. The
uncaptured eigenvalue is $M x(1-x)^{n_0}\le M/(n_0+1)$.
Indeed the first $n_0+1$ geometric terms are each at
least $(1-x)^{n_0}$ and their sum times $x$ is at most
one. Hence
$$
        0\le A-ABA\le\frac{M}{n_0+1}I.                             \tag{6}
$$
[GramFilter.lean](GramFilter.lean) checks the scalar estimates.
They include $\lambda=0$. For clovers on the chosen list,
(4) therefore differs from their scaled covariance $c^2 A$
entrywise by at most $|c^2-1| M/(n_0+1)$.

For **any other list** write $A=Z^T Z$, $K=F^T Z$ and
$A'=F^T F$ for the same Gram realization of §1. Then
$0\le Z B Z^T\le I$ since its nonzero eigenvalues are
the captured fractions. For example use orthonormal
eigenvectors of $A$ at its strictly positive eigenvalues
and their normalized images under $Z$. This gives
$$
       \min(1,c^2)A'\ \le\ A'+(c^2-1)K B K^T\
                       \le\ \max(1,c^2)A'.                        \tag{7}
$$
The bound is independent of $m,M,n_0$ and every rank.
It is needed for infinite series of measurements. Bounds
on the expanded polynomial coefficients of (3) would
not give this uniformity.

By (1) and telescoping each finite pairing, the difference
on the chosen list between (3) and the actual rescaled
Wick evaluation is at most $C_{b,c}M/(n_0+1)$ times the
other absolute entries. The constants include fixed
component and row bounds. On any list (7) instead gives
a uniform bound by the product of the original row norms
times a constant depending on degree and $c$. Integrate
against the original shared Haar law by Hölder and apply
the physical marginal bound as in Replacement §3. All
these estimates are before the bounded joint observation.
They hold for the full coefficient variation, without
conditioning the physical vacuum by a positive density.

## 5. A second proof of uniformity on arbitrary other rows

Here is a real Hilbert space proof at even filter orders,
including the singular case. It uses just the normalizing
budget $M\ge\sum_i\|Z_i\|^2$ for the Gram columns.
Put $z_i=Z_i/\sqrt M$ in this paragraph, $Lx=(\langle z_i,x\rangle)_i$
and $T=I-L^* L$. The triangle and Cauchy–Schwarz inequalities
give $\|L^* u\|^2\le\|u\|^2\sum_i\|z_i\|^2\le\|u\|^2$.
Self-adjointness and expansion of the square give
$$
  e(x)=\|x\|^2-\langle T x,x\rangle=\|Lx\|^2,\qquad
  \|Tx\|^2+e(x)\le\|x\|^2 .
$$
In particular $T$ is positive. For $v=x-Tx$,
$e(x)-e(Tx)=\|v\|^2+\langle Tv,v\rangle\ge0$.
Thus $(n+1)e(T^n x)\le\|x\|^2$ by summing through
the $n$th term. Taking $x=T^n z_i$ and using just the
$i$th coordinate in this estimate gives
$\|T^n z_i\|^2\le 1/(n+1)$, also when this vector is zero.
Consequently
$$
 |\langle z_i,T^{2n}z_j\rangle|\le 1/(n+1),
 \qquad 0\le\langle x,T^{2n}x\rangle\le\|x\|^2 .
$$
The last estimate holds on the entire ambient space,
even for rows outside the chosen list. With $Z$ having
columns $Z_i$, the identity
$L^*(I-LL^*)^r=T^r L^*$ gives by summation
$Z B_{2n}(A)Z^T=I-T^{2n}$. This proves (7) and the
entrywise error bound $M/(n+1)$, sufficient for the
same passage to the limit.
[CaptureStep.lean](CaptureStep.lean) and
[CaptureTail.lean](CaptureTail.lean) formalize the frame
step, energy argument and both uniform bounds for powers.
