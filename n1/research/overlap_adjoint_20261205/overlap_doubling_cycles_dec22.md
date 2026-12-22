# Doubling the thermal kernels and preserving the distribution of a sampled interval

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

Use [the exterior estimates](overlap_doubling_ends_dec22.md),
[the tree](overlap_doubling_tree_dec22.md) and
[the residual integral (1)](overlap_doubling_integral_dec22.md)
at **0e49ee88ea73a6ae07f6a5af00612bc67fffd68e**.
Take $q$ a power of two with $\beta\le q\le\beta^3$,
$k=\lfloor N/q\rfloor$, $t\ge C_0(k+1)(1+\log N)$ and $m=e^{-t}$.
Keep the full level including the extra slice test of tree §3.
Use $z_n(v)=\log\widehat Z_{n,v}$, with the common gauge shift
$-6\beta n A$ in the log, spatial periods $N$ and temporal period
$n$. Write $\mathcal G$ for the sum of the cut observations $g$
of exterior estimates (3) around any given cycle of $q$ leaves.
The variables at a leaf consist of all its internal links and
the two endpoint split variables, in chronological order.

## 1. An estimate for rounding lengths

At zero mass, for even $n'$ with $|n'-N|\le q$ we use
$$
 z_{n'}(0)\le\frac{n'}{N}z_N(0)
                    + C A(\beta^{-1/15}\ell+q/N).                  \tag{1}
$$
Here is a proof. For $n=a+b$ even, $N/2\le n\le3N/2$,
$a,b\in[n/3,2n/3]$ integers, we have
$$
 z_n(0)\le\tfrac12[z_{2a}(0)+z_{2b}(0)]+C A\beta^{-1/15}\ell.
$$
In [frequency mixture §2](overlap_frequency_mixture_dec20.md)
at mass zero use the tests (4) on these two intervals with
the short depth $\lceil\beta^{2/15}\rceil$. We justify using
lengths exceeding $n/2$ here. For any $j\le2n/3$, $j\ge2$,
the translated trace estimate of
[offsets §2](overlap_frequency_offsets_dec20.md) applies unchanged:
if $j>n/2$ use one copy and the complement of length $n-j\ge2$.
One copy is at least $n/(4j)$, as needed for the averaged
determinant bound there. The subsequent nested estimate uses
lengths at most $j$. All other estimates of offsets (1)
use just translation. To extend the weighted estimate of
[frequency pressure (1)–(5)](overlap_frequency_pressure_dec20.md),
fix $N,\beta$ and a positive mass first. Take the additional
supremum of the expected weighted trace divided by $A$ over
intervals through $2n/3$ at these large periods, finite from
the mass bound. The pressure and open-integral bounds of (1)
there are already absolute. Thus the exponential estimate (2)
there on partitions with these longer intervals cancels the
same extensive pressure. The complementary partition in §3
has at most two pieces. Before and after removing the ends,
all lengths are at most $2n/3$. This gives the same bound
$C A(1+H')$ for the expected join loss with $H'$ the enlarged
supremum. Frequency trim §§1–3 use only these bounds, the
length of the two end pieces and the slice estimate. Summing
as in (5) there gives $H'\le C\sqrt{1+H'}$. Pass to zero by
Fatou, also for the nonnegative join loss. Thus the tests
retain at least half of the original integral for fixed
large level.

The two intervals satisfy comparison of ends (3) of
[the short comparison](overlap_frequency_ends_dec20.md):
in its proof the two separate comparisons are with ends
of the same short length regardless of the two middle lengths.
The upper bound of [relative determinant (2)](overlap_frequency_relative_dec20.md)
therefore applies by (1) of the single join and the same
common-boundary trace proof. At fixed common splits the two
tested one-interval masses are those of frequency mixture §3
at lengths $a,b$. Multiply them, then use Cauchy–Schwarz
in the splits. The square integral of each is at most
$\exp(C A\beta^{-1/15}\ell)$ times the corresponding unrestricted
partition function at doubled length, by the lower bound of
relative determinant (2) on **equal** copies. This proves
the last displayed midpoint bound.

Apply it to $n=N+u$ with $a=N/2,b=N/2+u$ while $|u|\le N/4$.
Subtract $n z_N(0)/N$ and iterate on the displacement $2u$.
For $u=0$ there is nothing to prove. Otherwise the summed errors
have geometric factor at most two, and the final residual is
bounded by $C A$ by frequency pressure (1) with coefficient
at most $4|u|/N$. This proves (1).

## 2. The nonnegative kernels

Call the ordered pair of a leaf length and its **exact** integer
level its type $s=(a,l)$, $a=k,k+1$. On any ordered list
$\mathbf s$ of $q$ types use the finite measure $\mu_{\mathbf s}$
whose factors at consecutive leaves are
$$
 {\bf1}_{s}(X)\,\widehat w_X\sqrt{p_{XX,0}}\,
         F_\xi(X_{\rm left})F_\eta(X_{\rm right})\,dX .
$$
Here $\widehat w_X$ is the shifted internal gauge product,
$dX$ the product Haar on internal links, and the two factors
are the single-end factors of
[the exact split (2)](overlap_frequency_mixture_dec20.md).
Each successive pair shares its intervening variable, integrated
once with that split's measure. In the equal list write $s^q$.
For any bounded measurable real function $f$ of a leaf invariant
under reversal, put $\mathcal F=\sum_{i\ {\rm leaves}} f(X_i)$,
including both endpoint variables in this notation.

On $q$ leaves of type $s$ alone, perform the consecutive
binary joins of tree §1 up to two halves of $q/2$ leaves each.
Require (1) there at every such join, and finally close the two
halves without further restriction. Write $M_s$ for the finite
measure on this event and these types given by the **unnormalized**
original zero-mass density at time length $qa$ with the same gauge
shift and splits, multiplied by $\exp(-\mathcal G)$. We claim
$$
 \boxed{\displaystyle
 \log\int e^{\mathcal F}d\mu_{\mathbf s}
 \ \le\ \frac1q\sum_{i\ {\rm leaves}}
                \log\int e^{\mathcal F}dM_{s_i}
               + C H_1\ell\sum_{i\ {\rm leaves}} l_i.}             \tag{2}
$$
In particular there is no prescribed equality of any two
interiors in the right integrals.

For a single type let $K$ be the integral kernel from $\xi$
to $\eta$ given by its leaf factor with $e^f$ included, after
integrating $X$. It is real symmetric and nonnegative as a
function, by reversal and the tilt. It is Hilbert–Schmidt
since the two Gaussian factors give an integrable square bound
at infinity and the remaining factors are bounded. The product
trace over the list gives the left integral. Schatten Hölder
bounds this trace by the product of the norms of order $q$,
and $\|K\|_q^q=\operatorname{Tr}K^q$ for even $q$. These product
traces equal the cyclic integrals by composition of kernels
and the Hilbert–Schmidt trace pairing.

Double the kernel by joining the two intervals at a common end
with factor $\mathbf1_{\mathcal E} J e^{-g}$ of the residual
integral. Call the result $B$. Reversing the right interval puts
the two children in like orientation. The internal restrictions,
weight and tilt before joining are reversal invariant, and the
new ratio and $g$ are symmetric, so $B$ is again a symmetric
nonnegative kernel. It is bounded by a finite constant times
the kernel of $K^2$ at these fixed cutoffs by residual integral
(1). For **every** nonnegative $u$ in the split $L^2$,
$$
             \langle u,Bu\rangle\ge e^{-C l H_1\ell}
                                          \langle u,K^2u\rangle .
$$
Indeed fix the intermediate split and absorb $u$ at the outside
of each copy. Normalize the common resulting distribution,
apply (1) of the residual integral to two independent samples,
and integrate the intermediate split. A zero mass at this
normalization gives zero on both sides. The tree estimate
ensures that the same argument applies at each successive
doubling. The exterior auxiliaries need not match for this step.

If $p\ge4$ is the current even power of two, test this inequality
against $K^{p-2}$ by integrating the nonnegative columns of
$K^{(p-2)/2}$, using its symmetry. Then
$$
 e^{-C l H_1\ell}\|K\|_p^p
 \le\operatorname{Tr}(B K^{p-2})
 \le \|B\|_{p/2}\|K\|_p^{p-2}.
$$
This uses no positivity of $K$ as a quadratic form. Raise the
resulting bound to power $p/2$ and iterate until power two.
There apply the final closure in residual integral (1) at both
shared variables to the two identical conditional distributions.
The sum of the factors $p/2$ and the final unit is at most $q$.
The square roots of the self weights telescope by single join
(2), and the last ratio gives precisely the whole-circle $p_0$.
Every cut contributes its own $e^{-g}$ once. Thus
$\|K\|_q^q\le e^{C q l H_1\ell}\int e^{\mathcal F} dM_s$,
which proves (2). This use of the scalar lower integral avoids
a pointwise lower bound at possible zeros.

## 3. Matching the averaged single-interval law

Use the original length $N$ with $q$ prescribed consecutive
lengths $k,k+1$ adding to $N$. Let $\pi$ be the lifted thermal law
at $m$ restricted to $\sum l_i\le C_6 q$ and normalized, for a
fixed $C_6$ large enough to retain probability at least $1/2$
by the end tests. Write $p_{\mathbf s}$ for its probabilities
of the type lists, $\pi_{\mathbf s}$ for the conditional laws,
and $w_s$ for the distribution of the type at a uniformly chosen
position. Thus $\sum_s w_s l\le C_6$ and
$\sum_s w_s qa=N$. In sums on types and lists only positive
probabilities are retained. For a probability $\rho$ and finite
measure $\mu$ use $D(\rho\Vert\mu)=\int\log(d\rho/d\mu)\,d\rho$
and value $+\infty$ without absolute continuity. Put
$\mu=\sum_{\mathbf s}\mu_{\mathbf s}$ on the disjoint lists.
Then
$$
 \begin{aligned}
 D(\pi\Vert\mu)&\le\mathbb E_\pi\mathcal G-z_N(m)+C q H_0,\\
 \mathbb E_\pi\mathcal F-\sum_{s\ {\rm types}}w_s
                       \log\int e^{\mathcal F}dM_s
                  &\le D(\pi\Vert\mu)+C q H_1\ell .                 \tag{3}
 \end{aligned}
$$
For the first inequality use (7) of the exterior estimates at
$m$, then pay the doubled mass ratios in (1) there. These are
the entire density changes besides the normalization. For the
second use the Gibbs inequality with $\mu_{\mathbf s}$ on each
conditional probability, then (2). The entropy of the list
distribution is $O(q)$ by comparison with independent positive
integer levels of probabilities $2^{-l}$ and the fixed lengths.
The number of lists on this restriction is finite. Every retained
$M_s$ has positive mass by (2) with zero tilt.

There exist probabilities $\sigma_s\ll M_s$ such that the
mixture $\sigma$ with weights $w_s$ has the same law as $\pi$
for a uniformly sampled leaf **modulo reversal**, and
$$
       \sum_{s\ {\rm types}}w_s D(\sigma_s\Vert M_s)
                      \le D(\pi\Vert\mu)+C q H_1\ell.               \tag{4}
$$
Here is the duality step. Use a finite measurable partition of
the leaf space modulo reversal and the vector of its occupancy
counts in a cycle. The set of possible count vectors is finite.
For each $s$ push $M_s$ onto this set. Minimize the weighted
sum of entropies of probabilities on the supported vectors at
prescribed weighted mean counts. As a function of these mean
counts the minimum is convex and lower semicontinuous, taking
$+\infty$ off its compact feasible set. This follows by minimization
on a product of finite simplexes. Its convex conjugate at cell
values $f$ is $\sum_s w_s\log\int e^{\mathcal F}dM_s$ by independent
finite Gibbs maximization. Finite-dimensional biconjugation
and (3) now give a feasible minimizer at the $\pi$ counts
with value bounded as in (4). Lift it with the original conditional
measures on each count vector. This costs exactly the same entropy.

Exhaust by finite partitions generating the single-leaf Borel
sets modulo reversal, which can be represented by ordering the
two orientations using a Borel injection into the real line.
On the finite collection of cycle spaces take increasing finite
generating partitions including all earlier occupancy events.
Extract a subsequence converging on these finite algebras.
The resulting densities against each normalized $M_s$ form a
martingale. Their entropies are bounded by (4) after adding
$\sum_s w_s\log M_s(1)$, using positive weights and nonnegativity
for each normalized term. Hence they are uniformly integrable,
and their limits have the required probabilities and means.
Conditional Jensen and Fatou preserve (4), as in
[the two-copy argument §1](overlap_common_sources_dec22.md).
No absolute continuity of a prescribed pair of equal intervals
is required.

## 4. The remaining entropy on a circle

Reinsert the original zero-mass law in (4). The Gibbs inequality
on its support gives
$$
 \begin{aligned}
 z_N(m)-\sum_{s\ {\rm types}} w_s z_{qa}(0)
       &\le\mathbb E_\pi\mathcal G-\mathbb E_\sigma\mathcal G
                                                  +C q H_1\ell,\\
 z_N(m)-z_N(0)&\le\mathbb E_\pi\mathcal G-\mathbb E_\sigma\mathcal G
                                                  +C' q H_1\ell .   \tag{5}
 \end{aligned}
$$
Indeed $D(\sigma_s\Vert M_s)$ is its entropy relative to the
normalized zero-mass law minus $z_{qa}(0)$ plus its mean
$\mathcal G$. In the second line use the exact weighted identity
$\sum_s w_s qa=N$ and (1), since $q\ge\beta$ and
$\beta^{-1/15}\ell+q/N=O(q H_1\ell/A)$.
There is no normalization at another mass in the denominator.

We will use also the conditional product structure of the
**unjoined** measures. A bar denotes normalization. Then
$$
 \boxed{\displaystyle
 \sum_{\mathbf s\ {\rm lists}}p_{\mathbf s}
           D(\pi_{\mathbf s}\Vert\bar\mu_{\mathbf s})
       +\sum_{s\ {\rm types}} w_s
           D(\sigma_s\Vert\bar\mu_{s^q})\le C q H .}                \tag{6}
$$
For $\pi$ the first sum is $D(\pi\Vert\mu)$ plus the list
entropy and $\sum p_{\mathbf s}\log\mu_{\mathbf s}(1)$.
Apply (2) at zero tilt, then
$\log M_s(1)\le z_{qa}(0)+C q l H$ by exterior estimates (4).
Use (1), (3), $z_N(m)\ge z_N(0)$ and $\sum_s w_s l\le C_6$.
For $\sigma$ use
$dM_s/d\mu_{s^q}\le e^{C q l H_0}$ by exterior estimates (7)
on the original leaves at zero and the definition of $M_s$.
Its log has finite negative part under $\sigma_s$: equivalently
use the entropy inequality for a bounded-above density change
by truncating the log below, or the variational characterization
of entropy. Thus the second sum is bounded by the left side
of (4) plus $C q H_0+\sum w_s\log\mu_{s^q}(1)$. Use (2) again
with the constant list and the same bounds. This proves (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
