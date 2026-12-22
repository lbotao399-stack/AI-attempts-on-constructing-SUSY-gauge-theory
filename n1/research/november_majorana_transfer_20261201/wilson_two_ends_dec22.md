# Two marked ends of a growing signed Wilson interval

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target and input](wilson_growing_pair_target_dec22.md).

## 1. Estimate with a charged interior

Use the [thermal periods (1)–(2)](../joint65_20261211/wilson_all_periods_dec12.md)
at blob **8440d56b7047d69a404e39a63de49972ff562650**. Keep
$N^4$, $\beta=4/g^2$, $\beta/\log N$ in a compact positive
interval and $m\in J\Subset(-1,\infty)$ real, with periodic
gauge links and spatial spin, antiperiodic time spin, the negative
Majorana exponent and the original charge divisor. Brackets
mean the complete signed integral in $Z_1$ units. Use
$B=vF$ for magnetic times canonical Fock multiplication,
$K$ for the kinetic convolution, $L=K^{1/2}$, $G=B^{1/2}L$,
$T=G^\dagger G$ on Gauss invariants and
$\tau=Z_1^{1/N}$, $\rho=T^N/Z_1$ there.

Consider a contracted interval with neutral exterior. Its first
and last groups of slices have bounded widths. Each allows a
bounded number of the following factors in any positions:

* entries of $\sqrt\beta(U_f-1)$ on oriented elementary
  spatial or temporal faces and their conjugates,
* ordinary Wilson gluino rows of bounded coefficients on sites,
* unscaled spatial fundamental or adjoint paths of total length
  at most $C_0\beta^{1/100}$, with boundedly many marked constant
  matrices, and boundedly many temporal link entries in bounded
  representations.

Keep the original order and all coincidences. Include both slices
of a crossing face in its group. The boundary slots towards the
interior are a bounded number of adjoints. On the intervening
$h\le C_0\beta^{1/24000}$ slices allow changing lists of
boundedly many adjoints on each cut and equivariant spatial
maps of pointwise operator norm at most one. This includes
products of spatial rotations with arbitrary path lengths.
One can pay for finitely many additional bounded maps by
multiplying by the product of their bounds. Closures, forks
and permutations carry their actual norms. Assume a bounded
number of closures and forks when their norms exceed one.
All maps at a marked end are equivariant in total with the
open cut indices. Within either end require even total doubled
spin per cut with odd sites paired at bounded spatial distances,
as holds for a bounded number of elementary leaves and adjoints.
Then
$$
                     \boxed{|\langle O\rangle|\le C.}                \tag{1}
$$
The constant is uniform in all positions, times and paths at
the indicated fixed bounds. A single bounded-width group with
neutral exterior also obeys (1). The claim estimates the signed
expectation, with no modulus inside the functional.

## 2. Longer spatial paths on a fixed number of slices

We give the extension of [pointwise contacts §§2–3](../joint65_20261211/wilson_pointwise_contacts_dec12.md),
blob **331a0442da9136c7ff1f396ff487ad2bb89d8a99**, to one
neutral interval of bounded width as in §1. In a temporal gauge
on this interval retain the holonomy outside. The projections
on internal cuts are the joint static projections and can be
suppressed between intertwining tensors. The transfer on $s$
marked slices has the form
$$
                       L C_1 K C_2 \cdots K C_s L .
$$
Here each $C_i$ contains the spatial density and the single
ordered coherent integral with all rows on this slice. Keep
the temporal seam signs. For crossing leaves the sum over
terms includes the constant subtraction.

In [mixed moments (2),(7)–(10)](../joint65_20261211/wilson_mixed_moments_dec12.md)
at **aba50ca419663d79fbac18cbc42ea8bcfc620948**, count
**separately** the supplied unscaled paths, of length $H$
in total, and all generated walks, of total length $h'$.
The scalar coefficient bound is $C e^{-\eta h'}$ at
generated length $h'$ for some $\eta>0$. The number of
derivatives $d=D/\sqrt\beta$ with generator $-{\rm i}\sigma_i/2$
on a spatial bond, scaled spatial faces, canonical operators
and inserted fixed matrices is bounded at each stage.
Here $\sigma_i$ are the Pauli matrices. An ordered hit on
a supplied path is a sum of at most $H$ terms, each costing
$C/\sqrt\beta$ as an operator multiplication. Keep the
unhit stretches as full matrices. Thus all the estimates
for the single final slice in mixed moments hold with the
same uniformity since $(1+H)/\sqrt\beta$ is bounded.
Conjugation by $B$ introduces only the incident magnetic
terms, canonical pairs and geometric walks there. In
particular the walk ratio $3/(4+m)$ stays below one
uniformly. The crude polynomial bound and exponential
walk truncation in pointwise contacts (4) also hold.
Indeed the differentiated bonds alone require kinetic
screening there, and long matrix products have norm at
most one before marked factors. The static comparisons on
the finitely many cuts use [critical products (1)](wilson_critical_products_dec21.md)
at **a71f928510b93ca042d71b72a31e3ead6c82b118**, also after
appending the fixed derivative adjoints.

The additional step needed here is the replacement
in [kinetic transport (1)–(7)](../joint65_20261211/wilson_kinetic_transport_dec12.md)
at **638320f46db1e1318213e67d8cd290322bcb3a58**.
A direct count of all shifts on a long supplied path in the
low electric band would grow exponentially in $H$.
We prove the required replacement without that loss.

### 2.1. The low band

Truncate the generated walks at $h'\le D_0\log\beta$
by the preceding crude estimate. For a differential word $X$
as above take the union of its active spatial bonds. Denote
by $b_e$ the total fundamental degree on bond $e$ (an adjoint
step counts twice), with
$$
 D_* = 1+\sum_{e\ {\rm active\ bonds}} b_e
              \le C(1+H+h')\le C'\beta^{1/100}.
$$
Derivatives preserve the doubled spins $l_e$. In a block of
$X$ the changes satisfy $|l'_e-l_e|\le b_e$, where primes
refer to the output. Only bonds of positive degree can change.
On the output band $\max l'_e\le\sqrt\beta\log\beta$ both
sides lie below $3\sqrt\beta\log\beta$ for large $\beta$.
The norm of this part of $X$ costs at most $C\beta^{b}$
for fixed $b$, using the crude bounds on scaled factors and
the possible intermediate labels. This bound uses no sum over
all shift tuples. Move all derivatives to the right and
restrict the input labels by the stated band before taking
the norm.

For a single bond, multiplying blocks by a scalar function of
$l'_e,l_e$ bounded by $M$ costs at most $(2b_e+1)M$ on such
banded operators. Indeed keep one shift $l'_e-l_e$ at a
time. Its blocks have orthogonal inputs and outputs for
different $l_e$, with all other indices inside the blocks.
Sum over the shifts. For a function of several bonds given
as a product, compose these operations.

Write $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$ for a
kinetic eigenvalue. The one-bond operation $\mathcal D_e$
with multiplier $\lambda_{l_e}/\lambda_{l'_e}-1$
has norm at most
$C(2b_e+1)b_e(1+\log\beta)/\sqrt\beta$ on the low band
by the adjacent Bessel ratios of kinetic transport §3.
The same holds for the operation with multiplier
$(\lambda_{l'_e}/\lambda_{l_e})^{1/2}-1$.
Their respective sums of norm bounds are at most
$$
             C D_*^2(1+\log\beta)/\sqrt\beta
                                  \le C'\beta^{-2/5}.              \tag{2}
$$
In the product $\prod_e(1+\mathcal D_e)$ discard terms with
more than $q$ distinct marked bonds. Their total operation
norm is at most $e^{C'\beta^{-2/5}}(C'\beta^{-2/5})^{q+1}$.
The full product of square-root operations with their
identities added has bounded norm.

In each retained factor replace its multiplier by the **single
bond** polynomial (7) of kinetic transport less one, at order
$r$. It depends on
$t=(l_e+1)^2/\beta$ and $t'=(l'_e+1)^2/\beta$. The bound on
$|t'-t|$ is $C b_e(1+\log\beta)/\sqrt\beta\le C'\beta^{-2/5}$.
The relative Bessel expansion (6) there has the same remainder
here since it only requires the displayed bounds on the two
labels. Truncating the exponential after $2r+1$ gives error
at most $C_r\beta^{-4(r+1)/5}$. The quotient of the other
two truncated Bessel series costs error at most
$C_r\beta^{-r-1}(1+\log\beta)^{C_r}$ by the same one-variable
Taylor bound. Summing operation errors costs at most an
additional $C D_*$ from the one-shift count. The products
remain bounded by (2) and this sum. Choose $q,r$ sufficiently
large after $b$ and the desired accuracy $A$. Write
$\mathcal P(X)$ for this finite sum of differential expressions.
With $a\in[N/4,N]$, we obtain on this band the bound $C_A\beta^{-A}$
in operator norm before the thermal factor for the error in
$$
 \left\|\rho^{a/N}\big(L^{-1} X L-
              L\mathcal P(X)L^{-1}\big)\right\|_{N/a}
                                      \le C_A\beta^{-A}.             \tag{3}
$$
Indeed the error multiplier is the quotient error just
estimated times the product of the square-root ratios.
The norm with subscript is the Schatten norm. Extend $\rho$
by zero off the physical space.

### 2.2. Higher labels and the surviving terms

For $u=\max l'_e>\sqrt\beta\log\beta$, let $Q_u$ project
onto this output shell. The thermal factor obeys
$$
    \|\rho^{a/N}Q_u\|_{N/a}
       \le C(1+D_*)\exp[-c u\log(1+u/\beta)]
$$
by kinetic transport (9) and the all-period estimate.
One may take the maximum on the positive-degree bonds only,
including also the bounded list of differentiated bonds.
On this shell $X$ and $\mathcal P(X)$ have operator norm
at most a fixed polynomial in $\beta,1+u/\sqrt\beta$.
For the latter use the finite number of marked bonds,
the polynomial count of their choices, and apply the input
and output Casimirs with labels at most $u+D_*$. For each
of the two square-root ratios in (3), on $u\le\beta$ use
the shift operation for the ratio **less one**, with the
identity treated separately. The product of operation norm
bounds is at most
$$
 \exp\!\left(C D_*^2 (u+D_*+1)/\beta\right).
$$
In fact the one-bond ratio differs from one by at most
$\exp(C b_e(u+D_*+1)/\beta)-1$ by telescoping adjacent
ratios. Use $1+k(e^x-1)\le e^{kx}$ for $k=2b_e+1$,
$x\ge0$. Since $D_*^2/u$ tends uniformly to zero, the
thermal bound absorbs this cost with at least half its
exponent left. For $u>\beta$ the one-shift count on the
ratio itself gives instead
$\exp(C D_*(1+\log(1+u/\beta)))$, again absorbed.
Summing over $u$ against the remaining exponential gives
(3) to arbitrary inverse power. These bounds give absolute
convergence after applying the thermal factor. The inverse
identities can first be used on finite harmonic sums as
in kinetic transport §3.

It remains to check the **size of the retained differential
expression**. The single-bond polynomial less one vanishes
at $t'=t$ identically. Factor out $t'-t$. Its other
coefficients are bounded at fixed order, and by kinetic
transport (3) the extracted difference acts on $X$ by
the commutator with
$$
               -4\sum_{i\ {\rm orthonormal\ directions}}d_{e,i}^2 .
$$
The Casimir commutes with every left and right derivative
including those on this bond. Thus each marked bond must
have at least one hit on a multiplication belonging to $X$.
Casimirs on the other bonds commute with this one. All
other powers give only a bounded number of derivatives
and bounded coefficients per choice.

More precisely, fix an ordered pattern of hits in the
Leibniz expansion. A marked bond hitting a scaled spatial
face has a bounded list of choices. Such a hit and any
further hits on the same entry have bounded cost. A marked
bond hitting an unscaled path can be chosen by pointing
to its first hit occurrence in the word. This already fixes
the bond. For $j$ hits on unscaled steps there are at most
$C(1+H+h')^j$ choices including these first hits, and each
cost has the factor $\beta^{-j/2}$. The bound is uniform
after a polynomial in $1+h'$ is absorbed into the geometric
walk estimate. Derivatives passing through to the next
slice use their original bond labels. No factor counting
untouched bonds remains.

For a temporal face across the current transition, keep its
entries in temporal gauge as
$\sqrt\beta\sum_\alpha p_\alpha(U) q_\alpha(V)$ where
$\alpha$ indexes the bounded list of color and subtraction
terms, and $\sum_\alpha p_\alpha(U)q_\alpha(U)=0$.
This is [pointwise contacts (5)](../joint65_20261211/wilson_pointwise_contacts_dec12.md).
Use common bond lists, $q,r$, and walk cutoffs for all these
terms. Adding a bond with zero change gives zero for its
marked operation. The expression $\mathcal P(Xp_\alpha)$
is composed with $q_\alpha$ at the common argument.
In the ordered expansion a leaf with neither entry hit
cancels on summing its own index. Every surviving leaf
uses at least one derivative and costs
$\sqrt\beta\,\beta^{-k/2}\le1$ for $k\ge1$ hits. The bond
is already specified by that leaf when it supplies a
required commutator hit. This reasoning applies independently
to repeated leaves on the same bond. One can take commutators
first, writing them on the individual multiplications, so
the other hit assignments are independent of an untouched
leaf index.

Consequently the retained class closes at each fixed step
with the separate length bounds above. In pointwise contacts
(6), use $L B X K=T L\mathcal P(X)+T E L$ with $E$ the error
in parentheses in (3). The next slice and the right part
of the original word cost only fixed polynomial factors
by the crude Schatten bounds. Take $A$ larger than those
powers, including all suspended $\sqrt\beta$ factors.
For the next step one may enlarge the orders after the
new fixed derivative count is known. There is a preceding
neutral power of at least $N/4$ at every step since the
original interval has bounded width. At the last slice
apply mixed moments (7),(10) as above. This proves the
bounded-width case of (1).

## 3. Joining the two ends

Normalize each slice by $\tau$. For a first group $A$ of
$s$ slices, viewed from the neutral space on the left to
the charged cut on the right in written product order,
the preceding bounded-width result gives
$$
                   \|\rho^{(N-2s)/(2N)}A\|_2\le C.                 \tag{4}
$$
The square is the thermal trace with $A A^\dagger$
and $N-2s$ unchanged slices. Across the joined cut the
two kinetic halves give $K$ with the common tensor
Gauss projection. This is exactly the temporal integral
with those extra adjoint matrices. In particular the
joined word has bounded width, with the reversed
adjoints of the original marks and the original color
contractions. One can apply §2 directly to the coherent
matrices since their adjoints reverse the order,
interchange creators with annihilators and preserve $B$.
Every crossing subtraction in the reflected end still
vanishes at equal arguments. There is no projection of an
isolated open color onto the neutral sector.

Also $\|A\|_{N/s}\le C\beta^{b}$ for fixed $b$. Use the
two $G$ halves per slice, the relative row bounds and
critical products (1) for the fixed list of cuts. Take
the crude bound $2\sqrt\beta$ on each scaled face and keep
all supplied spatial path matrices intact. One can expand
the temporal entries on these finitely many cuts and bound
the adjacent fundamental pairs with their bounded separations.
For $0\le z\le1$ interpolation gives
$$
 \left\|\rho^{(1-z)(N-2s)/(2N)}A\right\|_{p}
      \le C\beta^{b z},\qquad
              \frac1p=(1-z)/2+zs/N .                               \tag{5}
$$
Use the analytic power on the strip and the unitary
imaginary powers on the neutral side, first with finite
spectral cutoffs. At the other end $B'$ of width $s'$
apply this to its adjoint.

For $h$ intervening slices their product has $N/h$ norm
at most $\exp(C h\beta^{-1/24000})$. Indeed each normalized
half has $2N$ norm at most $\exp(C\beta^{-1/24000})$ by
[Gauss power (1)](wilson_gauss_power_dec20.md),
blob **c6b7cd28072cdfa676f8c0b23a666e70e5482375**, on the
joint invariant space of that cut. A spatial unitary on
the passing slots commutes through $B^{1/2}$ on full spaces
and gives a contraction between the invariant spaces.
Changing the list by intertwiners uses their actual norms.
Rectangular products use Schatten Hölder, as in critical
products (1)–(2). At $h=0$ use just the common cut.

Choose $z=h/(N-2s)$ in (5), and $z'=h/(N-2s')$ at the
other end. Together the two exterior powers use
$(N-s-s'-h)/N$ of $\rho$. Both reciprocal exponents in
(5) are $(N-h)/(2N)$. Thus Hölder uses exactly one trace,
and $\beta^{b z+b'z'}$ stays bounded. This proves (1),
without any hypothesis on the ratio of two spin structures.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
