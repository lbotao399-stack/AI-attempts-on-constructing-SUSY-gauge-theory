# Unsubtracted powers of the Wilson measurement

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the common inputs of
[Wilson field](wilson-field.md) and [Sector harmonics](sector-harmonics.md).
Use separated or coincident sites, with all supports on the original
torus. We replace **all** the insertions in the weighted measurement
at once, without differentiating another insertion or adding an
incident term to it. This needs an estimate at the marginal scalar
degree even after the field identification.

## 1. Statement

Use $V=L^4$, $d=2k$ and the negative orientation throughout.
Independently at each position take one of the centered marks
$H_i=M,L,B^{u_i,v_i}$ of Wilson field §1 without its factor $z$.
Use bounded current coefficients, put $h_i=1$ on the first two
choices and $h_i=u_i-v_i$ on the third. Write
\[
 \mu_H(T)=\frac{z^d}{V^d}\sum_{\mathbf y} T(a\mathbf y)\,
                    \omega(H_{1,y_1}\cdots H_{d,y_d}) .             \tag{1}
\]
Here the word can equally be evaluated as a raw product **on
$\nu=-2d$**, including repeated sites. Indeed the total centered
charge is $-2d$. Every deletion in converting to or from centered
letters leaves too few slots in that sector. This uses the degree
of the particular polynomials in (1). No projection to an exact
kernel dimension is needed. For a direct finite check on the
index restriction in the current construction see
[LatticeLinks.four](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/362f73605a3668a521aca6f4b5b6bd174dfc614e/n1/research/overlap_lattice_links_20270101/LatticeLinks/Support.lean).

For the single harmonic and the Fejér products of Sector harmonics,
including their products with any fixed Fourier polynomial in
positions relative to the box, one has
\[
 \boxed{\quad
    \mu_H(T)=\xi_{\rm uv}^k\Big(\prod_i h_i\Big)
           \int T\,d{\rm unif}^{\otimes d}+o(1) .
       \quad}                                                       \tag{2}
\]
Use the ordered limits and the same uniformity in the first
harmonic as there. In particular for $B^{1,0}$ in every position
this gives $\xi_{\rm uv}^k$ with no additional factors. The
measure with these insertions is signed. There is no inference
of positivity or of weak convergence on continuous tests from
convergence on Fourier polynomials.

There is also a connected statement without a weight. For
each even $d\ge4$ the smeared joint cumulant differs from the
corresponding all-mass cumulant times $\prod_i h_i$ by a quantity
tending to zero at fixed sufficiently large period. Here take
arbitrary fixed smooth profiles. All moments of sublists in
the cumulant are in the original vacuum convention, with
their own selected index. In particular the raw fourth
cumulant of the calibrated Wilson measurement alone, with
the same compact profile $f$ in all four positions and no
division by volume, tends to
\[
                      -2\xi_{\rm uv}^2\left(\int f\right)^4         \tag{3}
\]
by [Marginal mass (2)](marginal-mass.md) and Bare calibration.
The statement does not cover the unweighted second moment.

## 2. The size of a single mark at intermediate scales

In this proof use the original fixed block ratio $D$. Write
$x_s=x+s\ell$ for the running scale parameter, $p_s=x_s^{o(1)}$
for positive majorants as in Marginal mass, and $b_s^*$ for
the normalization of [Contact limit §1](contact-limit.md).
Include $z$ on each mark. At the bare level the costs per root
are at most $p_N b_N^*$. For $B$ both the clover and the trace
derivative vanish at flat links. On good arguments each costs
$C t_N$ including the scaled derivatives as in
[Force split §3](force-split.md). For the trace derivative
subtract the trace of the transported generator, which is
zero. Thus the extra factor in the cost is at most
$C\mathsf b t_N^2=x_N^{o(1)}$. On failure assign the first
incident flag, which pays the entire $\mathsf b$. This
works at any fixed multiplicity by retaining all incidences
at that flag. The bare bound for $L,M$ is already available.

Transport a singleton, splitting the two constant readings as
in [Contact field §3](contact-field.md), and subtract the
combination of the two **fine** masses that gives the same
two readings at level zero. This defines coefficients $c_N$
on $S=(S_-,S_+)$ in the fixed-ratio scheme. Existence and
bounded inverse transport in units $b_s^*$ follow from
[Running witness (2)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
on every interval. The scalar conversion $zh_N^2/b_N^*$
is bounded above and below on this tail. Initially
$|c_N|\le C_L p_N$. After subtraction the linear arrays obey
\[
      \|G_s(H-S c_N)\|\le C_L b_s^* p_N\theta^{N-s},
                     \qquad 0<\theta<1 .                           \tag{4}
\]
Here $H$ in a field difference includes its $z$ and smearing.
Indeed the reading-free parts contract by $\theta$ in these
units after the first output. Their errors in the readings
at $s$ have the same bound, increasing the constant by a
fixed inverse power of $\theta$ for the first output. From
zero reading at level zero solve upwards with the uniformly
bounded inverse products. At $s$ this costs at most a
constant times $\sum_{i<s} p_N\theta^{N-1-i}$, proving (4).
Use the resolution of Marginal mass §1 throughout. The only
test gain used in the complement is the same $D^{-9/10}$
on a short lift, and the long supports use the same spare
cover. There is no need to control a product of one-step
inverse norms.

For fixed $s$, (4) tends to zero. It also has a uniform
bound $C_L b_s^* p_s$ with a possibly increased majorant.
Indeed $\theta^{N-s}p_N\le C_\epsilon x_s^\epsilon$
for every $\epsilon>0$ by linear growth of $x_s$. For
the two separated probes of Wilson field (2) the pair
recursion of the next section applied just to this
residual and one physical mass gives a vanishing result.
That instance needs only the bound for the **residual**
and the ordinary mass, before knowing boundedness of $c_N$.
The two-probe inverse and (2),(6) there now give
$c_N=h_i e_-+o_L(1)$. The coefficients here need not be
identical to those of the increasing schedule before
taking limits. Thus each actual mark has the rooted bound
$p_s a_s/x_s$, and each difference from its stated
multiple of the negative mass has the same bound with
decay at every fixed level.

## 3. Passing a residual through the bare exponential

Take any fixed list of the linear inputs just bounded, with
at least one distinguished input tending to zero at each
fixed level. Include both signs among the other mass inputs
if necessary. Use the exponential with independent square-zero
tags in the **centered** variables. There are no initial
nonlinear terms in its logarithm. The coefficient of all
tags after integration is the ordered moment, and that of
the logarithm of the normalized answer is the joint cumulant.
These statements also hold for a residual with two mass
directions, now using the whole law.

On a subset of size $j\ge2$ the new scalar and the
nonscalar array are bounded per root by
\[
                        p_s (a_s/x_s)^j .                           \tag{5}
\]
If it contains the distinguished tag these costs tend to
zero for each fixed $s$. To see both assertions apply the
proper-subset forcing in Marginal mass (6), extended to
fixed $j$ as in Force split §3. There is a single part
carrying the tag in each contributing partition. The
majorant for the downward linear iteration divided by
$(a_s/x_s)^j$ is
$\sum_{n\ge0}(C D^{1-j})^n p_{s+n}$ with $C/D<1$.
At fixed $s$ truncate this sum, use the induction on
the finitely many forcing terms, then remove the
truncation. This proves the convergence assertion. The
terminal normalized integral after removing the entire
accumulated scalar exponent has bounded coefficients at
fixed period by the terminal estimate of Marginal mass
§1. Its tagged coefficients tend to zero, by multilinearity
and the fixed-level conclusion. The same holds for its
logarithm since the constant is one.

All odd scalar degrees vanish by charge. For $j\ge4$ the
summed scalar costs are bounded at fixed period by
$C_L p_s a_s^{j-4}x_s^{-j}$ per level. This is summable
even at $j=4$. Dominated convergence gives the claimed
cumulant comparison by telescoping the labels, as the
removed scalar of degree two does not enter the logarithm
at these degrees.

For a pair include one factor $1-\cos(p\cdot(x-y))$ or
a convex average as in Force split §3. On the supported
arguments subtract the common value of the phase at one
site. The squared difference supplies $C_L(1+n)^2 b_s^C a_s^2$
in the test norm, cancelling $a_s^{-2}$ from summing
the roots in (5). The resulting bound
$C_L p_s x_s^{-2}$ is summable, with the same convergence
for a tagged pair. A smooth product of disjoint tests
permits this argument with the squared differences of
the cutoff functions used in Wilson field §1. This
is the pair case needed in §2 before bounding $c_N$.

Finally restore the scalar exponential. For each partition
keep the factors on the emitted pairs unexpanded until
after expanding the other Fourier factors into separate
test functions. The pairs are disjoint in labels and the
bounds just proved apply on all of them simultaneously.
Every term is bounded and the term containing the
distinguished input tends to zero. This proves the
comparison of (1) with the pure mass moment times
$\prod_i h_i$ at fixed sufficiently large period. Uniformity
over the frequencies at that period needs only a finite
maximum. Take the ordered period limit using Sector
harmonics (1),(5)–(6). This proves (2).

For $k=1$, taking the ordered measurement at **both**
sites therefore yields the secondary lifting coefficient
as minus the weighted limit in (1), under the physical
hypotheses of Sector harmonics §4. No factorization of the
two varied densities has been used. An iterated derivative
of a density would have additional hit terms.

[Checks](test_np_wilson_moments.py) verify the effect of
pair subtraction on the raw fourth cumulant, the simultaneous
pair zeros, and the fixed-ratio estimate with a moving
microscopic cost.
