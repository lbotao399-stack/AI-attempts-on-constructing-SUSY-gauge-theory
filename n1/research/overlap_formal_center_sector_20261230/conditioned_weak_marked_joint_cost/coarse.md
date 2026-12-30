# Interior and annular estimates for the remaining Green matrix

Use WR = conditioned_weak_response_concentration at
b70d138cc8388abcc1c2ef87309e2c3b9f4bdf36. Retain the
first-node law, fixed protected removals, full majority kernel,
one clipped Majorana weight and all masks of WR/README.
On its remaining centers and cuts we estimate the **given**
matrix
$$
       K_0=F_0^{1/2} K F_0^{1/2},\qquad
       K=\left(|\mathcal J|^{-1}\sum_{s\in\mathcal J}K_s^{-1}\right)^{-1}
$$
of WR/coarse (S8), including the indicated site multiplier $F_0$.
We use quaternion dimensions and real quaternion traces (half
complex traces). The requested complex trace differs by a factor two.
Write $R=\lfloor\beta\rfloor$, $V=N^4$ and $C_l$ for the opposite
chirality coordinates in $B_l(z)$. A cutoff in the output of $D$
acts on both chiralities. The fixed sign, flux, equal even sides,
four AP seams and trajectory with $\beta\asymp\log N$ are unchanged.

An order-one bound on the **whole** trace follows at every
center and cut passing a set of local spectral tests below.
They operate on much shorter scales than those defining $K$.
For example take disjoint annuli between $\beta^2$ and
$N^{1/2}$. For each annulus compare its interior Dirichlet
singular values to $\beta^{-1/4}$ times the reciprocal radius,
using the full output. It suffices that the number below this
threshold be bounded on $C\sqrt\beta\log\beta$ of the
$\asymp\beta$ scales. There is a sharper version with weights,
and an integrated result with a test on conditional probabilities
given the previously observed links. We have no estimate that
there are enough such radii on the full marked law.

## Finite matrices at smaller radii

Write $\mathcal H_R$ for the opposite input space on $B_R(z)$,
$n=\dim_{\mathbb H}\mathcal H_R=3|B_R|=O(R^4)$, and regard
core matrices as extended by zero when acting on larger boxes.
Use radii with ratio eight
$$
 l_i=8^{i-1}\lceil\beta^2\rceil,\qquad 1\le i\le d,\qquad
 d=\max\{i: l_i\le N^{1/2}\}.
$$
Then $d\asymp\beta$. Use the disjoint rings
$A_i=B_{4l_i}(z)\setminus B_{l_i}(z)$, with coordinate
projections $P_i$. Put $\zeta_i=1$ on $B_{2l_i}$, decreasing
linearly to zero at radius $3l_i$. At every radius use the
**same** sign polynomial $D_{\rm loc}$ truncated so the range
is $O(\log N)$ and the error in operator norm and in each
individual right link derivative is $\le N^{-40}$. This
follows from A/marked_locality §§1–2 at main
2132234d97c878a75827fbc268fe8642d228f42d, with A =
n1/research/overlap_adjoint_20261205, exactly as for the
polynomials in WR/coarse. The range is eventually $<l_1/4$.
Use the actual Wilson stencil and signs, with the same
chirality multiplier and half factors. No gap on a subbox
is used for truncation.

Write $T_i^{\rm loc}$ for $D_{\rm loc}$ on opposite inputs
in $B_{4l_i}$ with unrestricted output. If using the response
test take **the same** majority vector $u$ of WR/coarse (S8),
with $\varphi_s=\zeta_s^{\rm WR}u/\|\zeta_s^{\rm WR}u\|$
in its notation. Stack the maps
$$
 U_i^{\rm loc}=
 \big(a_{z,e}\operatorname{proj}_{u\mathbb H}
              (\partial_{ej}D_{\rm loc})\big)_{e,j}
                   \big|_{C_{4l_i}}
$$
over the WR ball links and their three Lie directions.
Alternatively put $U_i^{\rm loc}=0$. Define the positive form
$$
    L_i=l_i^2 (T_i^{\rm loc})^\dagger T_i^{\rm loc}
           +N^{1/20}(U_i^{\rm loc})^\dagger U_i^{\rm loc}.        \tag{E1}
$$
For the Gram term only the entries of $u$ through
$R+O(\log N)$ are required, since both ends of any differentiated
path lie there. The orientation of the output line is that of
the **unscaled unit** $u$. Renormalizing the restriction to
those sites could increase the cost. Apart from the supplied
weights and this optional vector, the form uses only the links
through $B_{5l_i}$. In particular dropping the second summand
gives a local test without any majority information in the form.

Fix numbers $0\le\gamma_i\le1$ and
$\beta^{-1}\le\delta_i\le1$. Zero $\gamma_i$ skips a scale.
Choose any orthogonal projection $Q$ on the core.
On the $i$th local domain use
$$
 B_i=F_0^{1/2}Q F_0^{1/2}+\sum_{j<i}\gamma_j P_j,
 \qquad
 e_i=\operatorname{Tr}_{\mathbb H}
                  (B_i-\delta_i^{-2}L_i)_+ .                     \tag{E2}
$$
Only the core and previously used rings enter $B_i$.
This is a contraction by disjointness, even if $Q$ does not
commute with $F_0$. As a simpler upper bound, by min–max,
$$
 e_i \le \#_{\mathbb H}
     \{j:\sigma_j(T_i^{\rm loc})<\delta_i/l_i\}.                  \tag{E3}
$$
Indeed $B_i-\delta_i^{-2}L_i\le
I-\delta_i^{-2}l_i^2 (T_i^{\rm loc})^\dagger T_i^{\rm loc}$.
One may also replace $B_i$ in (E2) by an upper bound such
as $C_R+\sum_{j<i}P_j$ on the right side of the trace estimate
below. The positive trace measures excess in a form inequality.
An individual local singular vector need not be an eigenvector
of the core multiplier.

## A deterministic bound with a summable error

There is a constant $c_*>0$ independent of the tested scales
and fields. With
$$
 p_i=\frac{c_*\gamma_i\delta_i^2}{1+c_*\gamma_i\delta_i^2},
 \qquad r_i=\prod_{j<i}(1-p_j),
$$
we have for **every** such choice
$$
 \boxed{\quad
 \operatorname{Tr}_{\mathbb H}(QK_0)
   \le n r_{d+1}+\sum_{i=1}^d r_i p_i e_i
                       + O(N^{-1/20+o(1)}).
 \quad}                                                           \tag{E4}
$$
Here $r_{d+1}+\sum_i r_i p_i=1$. One may optimize at the
realized center and cut. For example the cost for the entire
trace is bounded by adding $\operatorname{codim}Q$ since
$K_0\le I$. Commutation with the final cut is unnecessary for
$\operatorname{Tr}(Q K_0\mathbf1_{(R^{-4},1]}(K_0))\le
\operatorname{Tr}(Q K_0)$ by positivity. In particular any
bounded number of common core directions can be set aside
before testing (E2).

### Proof of the estimate

Fix $s\in\mathcal J$, so $s\ge N^{49/50}$.
In WR/coarse notation $A_s=I+s^2 T_s^\dagger T_s+
N^{1/10}U_s^\dagger U_s$ and
$K_s=C_R A_s^{-1} C_R|_{\mathcal H_R}$. Let $P$ project
onto the range of $A_s^{-1/2}C_R F_0^{1/2}Q$ and take
$X=A_s^{-1/2}P$ with its input restricted to this range.
Then $X$ is a contraction of rank at most $n$ and
$$
 \begin{split}
  &\operatorname{Tr}_{\mathbb H}
            Q F_0^{1/2}K_s F_0^{1/2}
      =\operatorname{Tr}_{\mathbb H} X^\dagger B_1 X,\\
  &\|T_s X\|_2\le \sqrt n/s,\qquad
      \|U_s X\|_2\le \sqrt n\,N^{-1/20}.
 \end{split}                                                       \tag{E5}
$$
Here $\|\cdot\|_2$ denotes Hilbert–Schmidt norm in the same
quaternion units. The first identity follows from the range of
$P$ and cyclicity of the real trace. The two bounds follow from
$X^\dagger A_s X=I$ on its restricted domain. This choice
prevents errors proportional to the whole outer-box volume.

Put $T_i'=\operatorname{Tr}_{\mathbb H} X^\dagger B_i X$,
using zero extension on the outer input domain. Use the same
formula with every ring included for $B_{d+1}$, so
$T'_{d+1}\le n$ and
$$
              T'_{i+1}-T'_i=\gamma_i\|P_i X\|_2^2 .
$$
Take $Y_i=\zeta_i X$. Its range is in the local test domain.
Since $B_i$ is supported where $\zeta_i=1$ and $Y_i$ is a
contraction,
$$
 T'_i\le e_i+\delta_i^{-2}
                  \operatorname{Tr}_{\mathbb H}(Y_i^\dagger L_i Y_i).
                                                                    \tag{E6}
$$
This uses the variational inequality
$\operatorname{Tr}(Z^\dagger A Z)\le\operatorname{Tr} A_+$
for any contraction $Z$ and self-adjoint $A$.

The last trace in (E6) costs at most
$$
                 C\|P_i X\|_2^2+C n N^{-1/20}.                     \tag{E7}
$$
For the first summand of (E1), use the commutator identity
$$
 D_{\rm loc}\zeta_i X
   =\zeta_i D_s X+\zeta_i(D_{\rm loc}-D_s)X
                          +[D_{\rm loc},\zeta_i]P_i X .
$$
Here $D_s$ is the WR sign polynomial on the full torus.
The commutator vanishes on inputs outside the ring by the
finite range. Its norm is at most $C/l_i$, by the Lipschitz
cutoff and the uniformly summable site blocks multiplied by
distance, as in WR/coarse. The operator error is $O(N^{-40})$.
Thus the squared norm after multiplying by $l_i$ costs at
most $C\|P_i X\|_2^2+C n[(l_i/s)^2+l_i^2 N^{-80}]$.

For the second summand of (E1), every derivative path for the
shorter polynomial has both ends where $\zeta_i$ and the WR
cutoff $\zeta_s^{\rm WR}$ are one. Thus for each derivative
the inner product of its output against $u$ equals the inner
product against $\varphi_s$ times $\|\zeta_s^{\rm WR}u\|\le1$.
The derivative-input cutoff can also be dropped exactly.
Comparing with the WR derivative in operator norm, summing the
squared errors on $O(R^4)$ directions and using (E5) gives
$$
 \|U_i^{\rm loc}Y_i\|_2
       \le\sqrt n\,(N^{-1/20}+C R^2 N^{-40}).
$$
Together these estimates prove (E7). There is no differentiation
of a moving spectral projection or of the weights.

For $\gamma_i>0$ use (E7) and the ring increment in (E6) and
solve for $T'_i$. With $c_*$ the reciprocal of a sufficiently
large bound on the commutator cost this gives
$$
 T'_i\le (1-p_i)T'_{i+1}+p_i e_i
                    + C p_i \delta_i^{-2}n N^{-1/20}.
$$
For $\gamma_i=0$ the traces are equal. Iterate, using
$\sum_i r_i p_i\le1$ and $\delta_i^{-2}n=O(\beta^6)$.
This gives (E4) for $K_s$ in place of $K$ with the same
right side. It also gives (E4) for the harmonic matrix
itself, since
$K\le |\mathcal J|^{-1}\sum_{s\in\mathcal J}K_s$
in positive order, for instance by the variational formula
for the inverse. This last use may sacrifice cancellations
among the different Green matrices.

## How many radii are needed?

For a fixed bound $H\ge1$ choose any collection of radii with
$e_i\le H$ when $\gamma_i=1$ on the collection and zero
elsewhere. One can use a criterion independent of these
choices by always counting all previous rings in the upper
test, or using (E3). If
$$
                  \sum_{\rm chosen}\delta_i^2\ge C_1\log\beta ,
                                                                    \tag{E8}
$$
then (E4) gives $\operatorname{Tr}_{\mathbb H}QK_0\le H+o(1)$.
Indeed $r_{d+1}\le\exp(-c\sum_{\rm chosen}\delta_i^2)$
and $C_1$ can ensure $n r_{d+1}=O(\beta^{-2})$. The radii
can begin or end anywhere in the list. For example one can
use only $O(\log\beta)$ suitably spaced radii in a fixed
polynomial range in $\beta$ at a fixed positive $\delta$,
with a sufficiently large exponent for that range.
Alternatively take $\delta_i=\beta^{-1/4}$ at all scales.
Only $C_1\sqrt\beta\log\beta$ successes among $\asymp\beta$
radii are needed. Even at the threshold
$\delta_i=C_2\sqrt{(\log\beta)/\beta}$ a fixed positive
fraction suffices with $C_2$ chosen large enough. The large
and small constants here can depend on that fraction.
Thus a large cost needs very small interior singular values
at many radii. It is not enough to show a soft space at one
radius.

### Thinner rings

For a parameter $\beta^{-1/2}\le a\le1$ use instead
$$
 \begin{split}
 l_1&=\lceil\beta^2\rceil,\quad
 w_i=\lceil a l_i\rceil,\quad l_{i+1}=l_i+8w_i,\quad
 d=\max\{i:l_i\le N^{1/2}\},\\
 A_i&=B_{l_i+4w_i}(z)\setminus B_{l_i}(z).
 \end{split}
$$
Here $a$ is only a relative width, unrelated to lattice spacing
or any design exponent. Then $d\asymp\beta/a$ since the
log radius increments are comparable to $a$. Take local inputs
through $l_i+4w_i$ instead of $4l_i$. Use a cutoff one through
$l_i+w_i$, tapering to zero by $l_i+3w_i$. The tests without
supplied weights use only links through $l_i+5w_i$ since
$w_i\ge\beta^{3/2}$. Keep the factor $l_i^2$ in (E1). The
commutator bound becomes $C/w_i$, giving $C a^{-2}$ instead
of $C$ in front of $\|P_i X\|_2^2$ in (E7). Thus (E4) holds
with $c_*a^2$ in place of $c_*$ throughout $p_i$, and (E8)
with $\sum a^2\delta_i^2$ on the left. No loss in the last
error term of (E4) occurs.

## A comparison using actual conditional probabilities

For an example with a precise rate choose the thin rings with
$a=\delta_i=\beta^{-1/4}$ and $Q=I$. Then $d\asymp\beta^{5/4}$.
Let $k=\lceil C_1\beta\log\beta\rceil$. Any $k$ successes
at level $H$ give (E8). Use the local count $d_i^*$ of (E3),
or for a smaller test independent of supplied data use the
positive trace of (E2) with $F_0$ replaced by $C_R$, all
previous rings included, and no response term. Both upper
bound the actual $e_i$ for every choice of the previous
$\gamma_j$. Both use only the prescribed links, including the
original spin signs, and can be computed by finite matrices
on balls. Write $g_i(H)=\mathbf1_{\{d_i^*\le H\}}$.

For a **prescribed** center $z$ take conditional probabilities
under the original, unmarked $P_{\mathcal A}$ at the given
height. This includes the hard determinant and the entire
fixed retained indicator. At $i=1$ take a trivial past and
subsequently reveal the links with both ends through radius
$l_{i-1}+6w_{i-1}$ of this center. Denote this past by
$\mathcal F_{i-1}$, continuing through the last radius.
The tests $g_i$ are $\mathcal F_i$-measurable. Define
$$
 \pi_i(H)=P_{\mathcal A}\{g_i(H)=1\mid\mathcal F_{i-1}\},
 \qquad \Lambda_z(H)=\sum_{i=1}^d \pi_i(H).                       \tag{E9}
$$
These numbers are ratios of integrals with exactly the same
past on each side, evaluated along the observed field. A null
past can be assigned any version. This is a predictive test
of the success of the *next* local matrix. It is not a product
assumption on the annuli. Even if the matrix uses only local
links, its probability need not follow from local plaquettes
alone.

Let $\mathbb P_{\rm mark}$ be $E_m\sum_z\tau_Y(z)$ on fields
and centers as in WR. Then
$$
 \mathbb P_{\rm mark}\left\{\Lambda_z(H)\ge4k,\
                     \sum_{i=1}^d g_i(H)<k\right\}
          \le 2V e^{-k}.                                         \tag{E10}
$$
Indeed under $P_{\mathcal A}$ at fixed $z$, with $c=1-e^{-1}$,
$$
 E\!\left[e^{c\pi_i(H)-g_i(H)}\mid\mathcal F_{i-1}\right]
      =e^{c\pi_i(H)}(1-c\pi_i(H))\le1 .
$$
Multiply along the filtration and use Markov since
$4c-1>1$. To transfer to the actual marked law, use the
uniform upper bound two for the first matched field density
against its own retained marginal by KC/local (L16) at 48d02c84725342207a30d78d77b8f49d644c28cc, after
averaging the design and the other field. Sum over all $V$
centers bounding $\tau_Y(z)\le1$. This proves (E10) without
using that predictor under the wrong conditioning. The factor
$V$ is absorbed because $k/\log N\to\infty$.
No assumption of translation invariance for the protected
event is made.

Consequently the part of the actual joint test on
$\{\Lambda_z(H)\ge4k\}$ costs at most $H+o(1)$ in quaternion
units, uniformly through the $x$ integral. This proves a
bound even when the *average* conditional success probability
is as small as a sufficiently large fixed multiple of
$\beta^{-1/4}\log\beta$. The assertion is localized to those
histories. More generally set
$$
 H_{\rm pred}=\min\big(\{n\}\cup
       \{2^j:0\le j\le\lceil\log_2 n\rceil,\
                               \Lambda_z(2^j)\ge4k\}\big).
$$
Apply (E10) at these $O(\log\beta)$ thresholds and pay $n$
on the exceptional set. On WR's excluded sets put the
tested trace zero. We obtain
$$
 E_m\sum_z\tau_Y(z)\int_0^1
   \operatorname{Tr}_{\mathbb H}
       [K_0\mathbf1_{(R^{-4},1]}(K_0)]\,dx
       \le E_m\sum_z\tau_Y(z)H_{\rm pred}+o(1).                    \tag{E11}
$$
Indeed if the minimum is $n$, the site cap suffices. Otherwise
choose the successful radii at its threshold in (E8).
This procedure uses the actual marked distribution on the
right, despite using unmarked predictive integrals. The estimates
are unaffected by further suppressing the left side on any
measurable subset of cuts, designs or fields. For thresholds
depending on the design one cannot simply reuse the proof of
(E10) without paying for that dependence.

A bounded right side of (E11) is a sufficient input. It would
require conditional control of continued near-singularity,
for example excluding a long succession of histories where
fresh rings have very small chance to pass the finite test.
We do not derive this from pressure, the presence of individual
low modes, or a supposition that separate links are refreshed
independently. No conclusion on the full joint trace, the
remaining signed exterior average or the physical row estimate
is inferred without that missing control.

## Allowing many interior singular modes

There is a spatial version of (E8) that need not bound the
rank of any whole local band. Let
$$
 D_i^0=\mathbf1_{[0,2\delta_i^2]}(L_i),\qquad
 h_i=\operatorname{Tr}_{\mathbb H}(F_0^{1/2}QF_0^{1/2}D_i^0),
 \qquad
 a_{ij}=\operatorname{Tr}_{\mathbb H}(P_j D_i^0)\quad(j<i).
$$
Then
$$
                e_i\le 2h_i+2\sum_{j<i}\gamma_j a_{ij}.           \tag{E12}
$$
Indeed write $D=D_i^0$. By the squared triangle inequality
$B_i\le2 D B_i D+2(I-D)$ since $0\le B_i\le I$.
Also $\delta_i^{-2} L_i\ge2(I-D)$. Take the positive trace
after subtracting, using its variational monotonicity.
This proof does not replace a compression by a spectral
projection of the compression.

For instance use the fixed ratio eight and a fixed
$0<\delta\le1$. If a positive fraction of the radii satisfy
$$
 h_i\le H,\qquad
       \sum_{j<i}a_{ij}\le c_2\beta/\log\beta,                     \tag{E13}
$$
then the projected cost in (E4) is at most $2H+2+o(1)$ for
sufficiently small fixed $c_2>0$ depending on the fraction
and $\delta$. Choose $\gamma_i=(\log\beta)/(c_2\beta)$
on those radii and zero elsewhere. By (E12) the weighted
cost is at most $2H+2$ and $\sum\gamma_i\delta_i^2$ exceeds
the requirement in (E8) after shrinking $c_2$. More generally
(E8) uses $\sum\gamma_i\delta_i^2$ by the same product estimate.
For the second condition of (E13) it suffices that the local
band itself have rank at most $c_2\beta/\log\beta$ by disjointness.
Its total rank can also be larger if it has little mass in the
earlier rings. This criterion concerns transmission of mass to
the **same** core and previous annuli. Large occupancy at
an individual remote location need not block it. Neither
(E13) nor its frequency under the actual marked law is assumed.

## Sampling the origin before revealing the rings

The marked experiment permits a stronger criterion **if the
mark is included in the predictor itself**. Use (E1)–(E8)
with the original ratio eight, so $d\asymp\beta$, and take
$\delta_i=\delta\in(0,1]$ fixed. Take the upper test $g_i(H)$
as above (the full rank or positive-trace test without supplied
data). Include the sampled origin in the initial information,
reveal the links through $5l_i$ at step $i$, and now use
$$
 \pi_i^\bullet(H)=\mathbb P_\bullet(g_i(H)=1\mid z,\mathcal F_{i-1}),
 \qquad \Lambda^\bullet(H)=\sum_{i=1}^d\pi_i^\bullet(H).            \tag{E14}
$$
Here $\mathbb P_\bullet$ is the law of [contact](contact.md),
so at a given origin each conditional probability is a ratio
of integrals with common density
$\tau_Y(z)b_m(Y)w(Y)\mathbf1_\mathcal A\,d\mu_B$ on the
unrevealed links. The predictor can depend strongly on both
the determinant and the full majority kernel. In this form
there is no volume loss. The preceding exponential calculation
applies directly to this filtration under $\mathbb P_\bullet$,
giving
$$
 \mathbb P_\bullet\{\Lambda^\bullet(H)\ge4k,\ \sum_i g_i(H)<k\}
                    \le e^{-k}.                                   \tag{E15}
$$
Take $k=\lceil C\log\beta\rceil$ with $C\ge8$ sufficiently large
for (E8) at this $\delta$. Thus the cost on those high-prediction
histories is bounded by $H+o(1)$ in quaternion units, even
when the average marked prediction is only a large constant
times $(\log\beta)/\beta$. The dyadic minimum version of
(E11) also holds with this replacement, since
$n(1+\log n)e^{-k}=o(1)$. This is a different predictor from
(E9). The smaller threshold relies on knowing the kernel bias.
