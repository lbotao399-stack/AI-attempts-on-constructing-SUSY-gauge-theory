# What passes through a block average?

[November §118.3, pp. 951–955](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=951) · [Running band](running-band.md) · [Repair law](repair-law.md) · [Step 6](../formal/overlay/Paper/Step06.lean)

The integral of an ordered word is preserved in both constructions.
There is a difference before taking that integral. The November
substitution averages over shared random choices. The draft substitutes
the values of a deterministic map of fields.

## The one-link kernel

On p. 951 the fine gauge field is $V$, the coarse field is $U$, and
$\xi$ records all chosen frames and predictors. For a **fixed** choice,
the conditional density for positive bond $e$ is

$$
z_\beta^{-1}\exp[-\alpha\beta w(U_e Q_e(V,\xi)^{-1})],
\qquad
z_\beta=\int \exp[-\alpha\beta w(g)]\,dg .
$$

The price $w$ is bounded on the compact group. Thus $0<z_\beta<\infty$.
Right translation in each Haar integral gives one. Multiplication over
bonds and summation with the joint probability $p(\xi\mid V)$ give
$\int k_\beta(V,U)\,dU=1$ in (118.11). Adjacent bonds share the
outcome at their common endpoint as specified in
[§7.1, pp. 37–38](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=37).
Multiplying their separately averaged marginals would lose this dependence.

## Inverting the stencil in (118.12)

For odd $L$, let $w_L$ be the law on $\mathbb Z^4$ of the sum of four
independent uniform centered cell offsets. Its Fourier transform is
$h_L^4$, using the [cell transform](running-band.md). The central
column of $b$ in the cell basis has entries

$$
b_{r0}(p)=L^{3/2}
\sum_{\substack{k\in\mathbb Z^4\\\text{block displacements}}}
w_L(Lk-r)e^{\mathrm i p\cdot k}.
$$

Substituting the finite Fourier series for $h_L^4$ in the sum
$L^{-5/2}\sum_{\substack{\ell\in(\mathbb Z/L)^4\\\text{aliases}}}e^{\mathrm i q_\ell\cdot r}h_L(q_\ell)^4$, with
$q_\ell=(p+2\pi\ell)/L$, retains only offsets $m$ with $r+m=Lk$.
The sum over $\ell$ then contributes $L^4$, giving the stated factor.
Since $|m_\mu|\le2(L-1)$ and $|r_\mu|\le(L-1)/2$, we have $|k_\mu|\le2$.

For the central entry there is an exact lower bound. In one dimension
two offsets sum to $j$ in $L-|j|$ ways for $|j|<L$. For four offsets,
the numbers of ways to sum to zero and to $L$ are respectively

$$
\begin{aligned}
L^2+2\sum_{\substack{1\le j<L\\\text{pair sums}}}(L-j)^2
&=\frac{L(2L^2+1)}{3},\\
\sum_{\substack{1\le j<L\\\text{pair sums}}}j(L-j)
&=\frac{L(L^2-1)}{6}.
\end{aligned}
$$

The count at $-L$ is the same, and no other multiple occurs. The four
coordinates are independent. Dividing their counts by $L^4$ per
coordinate gives

$$
b_{00}(p)=L^{-5/2}
\prod_{\substack{\mu\\\text{axes}}}
\frac{2L^2+1+(L^2-1)\cos p_\mu}{3L^2}
\ge L^{-5/2}\left(\frac{L^2+2}{3L^2}\right)^4
$$

on the real torus. Even on $|\operatorname{Im}p_\mu|\le\log 2$ each
factor in the product has real part at least $1/4$ since
$\cosh(\log 2)=5/4$. Let $e_0$ be the central coordinate vector.
All other columns are unchanged. Direct multiplication verifies

$$
b^{-1}=1-\frac{(b e_0-e_0)e_0^T}{b_{00}} .
$$

The Fourier coefficients of $b^{-1}$ at displacement $k$ are bounded
in norm by $C_L 2^{-|k|_1}$ by shifting one contour per coordinate.
Here and below $C_L$ may depend on this fixed blocking ratio.

## The transported inverse

The entries of $B$ use sign and transport between the **two frames**
of p. 952, even on an unchanged column. Transport the inverse Fourier
series back between those frames as in the source, obtaining $C$.
In $BC$, for a fixed lifted displacement, replace each two-path
transport by one common direct path. The intermediate endpoint cancels,
the seam sign is common, and the free convolution is the identity.
The residual can be bounded before periodization.

For example a path from cell offset to root with displacement $j$
uses at most $2L|j|_1+4L$ gauge links. For displacements $j,k$ in the
two factors, including a direct path costs at most
$4L(|j|_1+|k|_1+4)$ links in total, allowing offsets at either end.
Sorting by axis and canceling opposite steps costs no more than the
square of this length in plaquette swaps. Let $\eta$ bound the
represented plaquette distances. The resulting row and column sums
are bounded by $\eta$ times a finite constant depending on $L$,
since $|j|_1\le8$ and

$$
\sum_{\substack{k\in\mathbb Z^4\\\text{inverse displacements}}}
(12+|k|_1)^2 2^{-|k|_1}<\infty .
$$

The cell multiplicities are finite for fixed $L$. When this bound is
below one, $C\sum_{\substack{n\ge0\\\text{Neumann series}}}(1-BC)^n$
is a right inverse. Both spaces have the same finite dimension.
This proves the inverse bound conditional on the stated admissibility
of the clipped field $V_f$. In its forest frame, if each represented
link is within $\delta$ of the replicated link, the represented
plaquette error is at most $4\delta$ plus the replicated plaquette
bound, by telescoping unitary factors. An $L$-link comparison costs at
most $L\delta$. The threshold must cover these errors.

## Checking the bra in Lemma 118.5

For a one-particle map $T$, $\Gamma(T)$ acts on a wedge by applying
$T$ to each slot. The projections $P_+,P_-$ in this calculation refer
to **coordinate spin**. The relabeling $\pi$ sends fine coordinates to
cell coordinates. Write $I$ for inclusion at zero offset and $J$ for
inclusion of Fock spaces with the discarded plus modes occupied.
Retained creation operators act on that fixed wedge in the order of
the word. With the paper's phase $\sigma$, $|\sigma|=1$,

$$
\Omega_{\rm cell}=\Gamma(\pi)\Omega_{+,s+1}=\sigma J\Omega_{+,s},
\quad
R=B^{-1}P_++B^*P_-,
\quad
\Delta_f=\det(R|_{P_+}).
$$

Here $*$ is the Hermitian adjoint. The plus and minus spaces are
separately preserved. Hence no other coordinate wedge can contribute
to the coefficient of the filled plus state under $\Gamma(R)$.
That coefficient is multiplied by $\Delta_f$. The same argument for
the normalized $\mathcal N(D)$ in (118.13) gives multiplier one,
where $D=(P_+-1/2)\otimes Q$ uses the Hermitian wavefunction matrix
$Q$. For any fine ket $v$, antilinearity in the first slot gives

$$
\begin{aligned}
\langle\Omega_{+,s},C_f v\rangle
&=(\sigma\Delta_f)^{-1}
\langle\bar\sigma\Omega_{\rm cell},\Gamma(R)\Gamma(\pi)v\rangle\\
&=(\sigma\Delta_f)^{-1}\sigma\Delta_f
\langle\Omega_{\rm cell},\Gamma(\pi)v\rangle
=\langle\Omega_{+,s+1},v\rangle .
\end{aligned}
$$

In particular, using $\bar\sigma$ in the prefactor instead of $\sigma$
would leave $\sigma^2$.

## The operators in (118.14)

For creation $a^\dagger(z)$ by exterior multiplication and removal
$a(z)$ by its adjoint, evaluation on simple wedges gives

$$
a^\dagger(z)\Gamma(T)=\Gamma(T)a^\dagger(T^{-1}z),\qquad
a(z)\Gamma(T)=\Gamma(T)a(T^*z).
$$

The second identity uses
$\langle z,Tv\rangle=\langle T^*z,v\rangle$ in each removed slot.
A retained operator preserves the discarded occupation pattern, so
it passes through $J^*$ with argument $Iz$. Both sides vanish on
the other patterns. Since $D=D^*$, passage through $\mathcal N(D)$
gives $e^D$ for creation and $e^{-D}$ for removal. On the indicated
spin spaces $R^{-1}P_+=BP_+$ and $R^*P_-=BP_-$. Thus

$$
\begin{aligned}
a^\dagger(z) C_f &= C_f a^\dagger(\pi^{-1}BIe^D z)
&& (P_+ z=z),\\
a(z) C_f &= C_f a(\pi^{-1}BIe^{-D}z)
&& (P_- z=z).
\end{aligned}
$$

The two substituted subspaces are orthogonal. The mixed
anticommutator therefore stays zero, and the two same-kind
anticommutators vanish identically. Thus commuting words of degrees
$r$ and $t$ gives the sign $(-1)^{rt}$ as in Lemma 118.1 on p. 942,
even at common sites. A further sign $(-1)^j$ is needed to express
a word with $j$ lower letters in the microscopic convention that
represents each such letter by $-a(v)$. It is canceled by the same
sign in the observable coefficient. This checks the exterior algebra
used in Definition 118.3. It does not establish a unitary change of
all creation and removal modes. Applying the equalities in sequence
retains the order of every word.

## Integrated numerators in Proposition 118.6

Let $x,y$ carry the coarse and fine links and their tags as in (118.15),
with integration measures $\lambda_s,\lambda_{s+1}$. Let $\mathcal F$
be the finite set of forest records. For each branch let $F_f^\sharp$
denote the substituted operator. Inserting (118.15) into (118.10)
before normalization gives

$$
\begin{aligned}
&\int\langle\Omega_{+,s},F(x)H_s(x)\rangle\,d\lambda_s(x)\\
&=\iint\frac{k_\beta(V,U)}{|\mathcal F|}
 \sum_{\substack{f\in\mathcal F\\\text{forest records}}}
 \langle\Omega_{+,s}, F(x) C_f(x,y)H_{s+1}(y)\rangle\,
 d\lambda_{s+1}(y)\,d\lambda_s(x)\\
&=\int\langle\Omega_{+,s+1},
 (T_s F)(V,V_*) H_{s+1}(y)\rangle\,d\lambda_{s+1}(y).
\end{aligned}
$$

For the exchange of integrals, if the singular values of $B$ lie
in $[m,M]$ with $m>0$, then $|\Delta_f|\ge M^{-d_+}$ for $d_+$
plus modes. The full Fock norm of $\Gamma(R)$ is bounded by
$\max(1,m^{-1},M)^{d_{\rm fine}}$ for $d_{\rm fine}$ one-particle
modes. The normalized wavefunction factor is bounded at fixed finite
$D$. Together with bounded measurable insertions and gauge kernel,
these constants give an integrable majorant times $\|H_{s+1}(y)\|$
for any integrable incoming ket. This is a finite-volume argument.
It gives no uniform bound on the Fock norm in the volume.

Putting $F=1$ uses the normalization of the gauge kernel and of the
tag and forest laws. Thus $T_s1=1$ and $Z_s=Z_{s+1}$, with or without
zeros of individual overlaps. Only if this integrated number is nonzero
can one divide and obtain (118.17). Repetition transfers an ordered
product as **one** insertion, using the same sampled variables in all
its factors.

## When products factor in Lemma 118.7

Definition 118.3 measures support in gauge sites, including both
endpoints of every input link. The inverse of $B$ enters the map on
kets but disappears from (118.14). An insertion therefore uses only
the finite columns above. The antiperiodic sign changes coefficients
without enlarging support.

Here is a direct distance check in the maximum norm. An input matter
root on the embedded gauge lattice can move by $2L|k|_1\le16L$
to the center of the output cell. The offset in gauge units is at most
$L-1$ per axis. The coordinate paths remain between their endpoints.
Every forest attachment lies entirely in a cell of radius at most $L$
about its root. The replicated coarse links join roots of the blocks
met along the path. Including incident edges, $22L$ covers the
resulting fine neighborhood and 22 covers its coarse projection.
For the source's $a=8$ bounding $|k|_1$, both are within its chosen
margins $L(20+8a)$ and $r=17+8a=81$ respectively.

Use the [repaired-link law](repair-law.md) at fixed input. Its
dependence enlargement is at most $\lambda=2b+c$. The conditional
predictor of §7.1 at smoothing index four uses patches of side
$(2\cdot4+6)L$ rounded up to an odd integer, plus the adjacent bond
and its endpoint patch. These windows are within the additional
$70L$ in the manuscript. Consequently

$$
b_{\rm step}=20+8a+\lambda+70=154+\lambda
$$

suffices in the bound $L b_{\rm step}$ on the fine support. Parity
is preserved because every substituted letter has degree one.

Suppose the two input sets have periodic distance greater than
$2(r+\lambda)$. Before averaging, each branch is multiplicative.
The disjoint forest blocks use independent records since the
parent and height tests are entirely internal to each block. At fixed
coarse links the two repaired restrictions use independent instructions
and frames by (118.4). Their conditional means depend on disjoint sets of
coarse links together with the endpoints. At fixed fine pair the tags
and one-link noises generating these sets are independent by §7.1.
At each stage, for a matrix product in the prescribed order, factor the
expectation of each pair of entries and then contract their common
index. This proves the stated separated-product identity. It uses the
repair and predictor laws **before** multiplying by the interacting
weight. It supplies no factorization of interacting correlations.

For shared choices, even scalar branches give a counterexample to
unrestricted factorization. If the same uniform sign occurs in both
insertions, their product has mean one and the product of the means
is zero.

## The deterministic map of the draft

In [`Theory.lean`](../formal/overlay/Paper/Theory.lean) the pullback
of a coarse observable $F$ is $\operatorname{subst}(Q(U))F(H(U))$,
with $Q=$ `blockGluino` and $H=$ `blockGauge`. At fixed $U$ this is
an algebra homomorphism by
[`subst`](../formal/overlay/Paper/Grassmann.lean).
It preserves one and every ordered product, at every separation.
Composition preserves both identities by induction. Only after this
substitution is the fine integral taken. Pushforward of the measure and
conditional integration give exactly the value of the pulled word for
bounded measurable observables. The
[physical variable and the contact-adjusted variable](sources.md#what-the-block-variable-measures)
need different insertions.

There is no random forest, repaired second argument or occupied-line
phase in this identity. It does not identify the deterministic map
with (118.15). In particular it supplies no estimate that transfers
the November bounds on the resulting interactions to this map.
