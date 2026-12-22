# Cancelling the boundary fluctuation in the full overlap source ratio

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

Use the [common test set (1)–(8)](overlap_common_coordinates_dec22.md)
at **e49c89e5932b0bc50949be6ce78ba9afe921b57a**,
[residual integral (1)](overlap_common_rows_dec22.md)
at **3a45a79ddc935e9130af0f47d33a8788a4e03ba6** with
[the finite-rank identities §2](overlap_common_inverse_dec22.md)
at **2e057f8e709e89239f82185152422663beffb168**, and
[the two couplings (1)](overlap_common_fluctuations_dec22.md)
at **6c87b6480adc7bd4fd08cbde5be4a767fbc5a04b**.
All inputs in the estimates are at large $N=32\cdot3^i$,
$A=N^3$, $V=N^4$, $\beta/\log N$ in a compact positive
interval. Write
$$
     \kappa=1/100000,\qquad \ell=1+\log\beta,\qquad
                     a=A\beta^{-1-\kappa}\ell .
$$
Keep periodic links and spatial spin, antiperiodic time and the
full [smooth gauge weight](gauge_weight.md) times product Haar
$d\mu_\beta$. Use one adjoint Majorana,
$p_m=|\det D_m|^{1/2}$ for $D_m=m+(1-m)D$ with the original
November half overlap $D$. Put $Z_m=\int p_m\,d\mu_\beta$.
For all $t\ge C_0 N(1+\log N)$ with sufficiently large $C_0$,
$$
             \boxed{\displaystyle
             0\le\log(Z_{e^{-t}}/Z_0)\le C a .}                     \tag{1}
$$
In particular the right side is $o(A/\beta)$. At the two
masses the quadratic log contribution from one boundary has
only been bounded individually by $C A\ell^2/\beta$.

## 1. A coupling with prescribed marginals

Here we give the probability argument used below. Let $\lambda$
be the law of a shared variable $\xi$ and $\nu_\xi$ a probability
on a common half space. Write $Q$ for the probability sampling
$\xi$ then two independent copies under $\nu_\xi$. The variables
are in standard Borel spaces. Suppose a symmetric measurable
$0\le B\le e^d$ satisfies, at almost every $\xi$ and for any
probability $\nu'$ absolutely continuous against $\nu_\xi$,
$$
                 \iint B\,d\nu'\,d\nu'\ \ge\ e^{-d} .
$$
There is a law $\sigma$ with **both** shared-variable and half
marginals $\lambda(d\xi)\nu_\xi(dx)$ and
$$
 \boxed{\displaystyle
 D_{\rm KL}(\sigma\Vert Q)-\mathbb E_\sigma\log B\le d,\qquad
             D_{\rm KL}(\sigma\Vert Q)\le 2d .}                     \tag{2}
$$
The law lives on $B>0$. The marginal on the second copy uses
the same shared variable.

To see this let $M=BQ$, a finite measure. A common finite
partition of $(\xi,x)$ gives marginal probabilities $p_i$.
Drop null cells. For the induced pair masses $M_{ij}$ one has
$M_{ii}\ge e^{-d}p_i^2$ by applying the hypothesis to the
restricted law at each $\xi$, then Jensen. More generally
for positive $b_i$,
$$
       \sum_{i,j\ {\rm cells}}b_i M_{ij} b_j
                     \ge e^{-d}\left(\sum_{i\ {\rm cells}}p_i b_i\right)^2
$$
by reweighting with the cell value at each $\xi$ before Jensen.
Minimize the left side at $b_i=e^{u_i}$ minus
$2\sum_{i\ {\rm cells}}p_i u_i$. The positive diagonal makes
this coercive by the sum of the separate lower bounds
$M_{ii}e^{2u_i}-2p_i u_i$. By symmetry the gradient equation
gives row and column sums $p_i$ for $e^{u_i+u_j}M_{ij}$.
Multiplying $M$ by these exponential factors on the cell pairs
therefore gives a probability. Its integral of the log density
relative to $M$ is $2\sum_{i\ {\rm cells}}p_i u_i\le d$,
since its total is one and by the last displayed inequality
and Jensen.

Exhaust by increasing finite partitions generating the Borel
sets. For clarity on the limit, take a subsequence with
converging cell-pair probabilities on every fixed partition.
They are consistent and vanish on $M$-null cells. Their
densities on these finite algebras form a nonnegative
martingale against $M$ normalized to a probability. For the
density relative to $M$, its integral against $M$ is one and
the integral of $x\log x$ is at most $d$ by conditional Jensen
and passage to the finite limits. Thus the densities are
uniformly integrable and give a limiting density against $M$
by martingale convergence. Fatou on $x\log x+1/e$ preserves
the bound. The cell marginals give the exact marginals by
generation. Since $M\le e^d Q$, the resulting entropy relative
to $Q$ is at most $2d$. Subtract the two integrable log densities
to get (2). This proves the assertion even if $B$ has zeros
on a set of positive product measure.

## 2. The same two half measures at the original denominator

Set $m=e^{-t}$ as in (1) with $C_0$ satisfying the coordinate
tests. At a fixed time diameter use
[the exact gauge split (2)–(3)](overlap_frequency_mixture_dec20.md).
Restrict both halves to the coordinate tests. At fixed $\xi$
let $\mu_\xi$ be the finite measure of one such half with
the split factor, internal shifted gauge weight and
$\sqrt{p_{XX,m}}$ against its Haar measure. In the notation
of (1) of the residual integral, put
$$
  S=\int K_m(X,Y)\,d\mu_\xi(X)d\mu_\xi(Y)d\xi,\qquad
  \pi=S^{-1}K_m\,d\mu_\xi(X)d\mu_\xi(Y)d\xi .
$$
Thus $e^{-6\beta V} Z_m/2\le S\le e^{-6\beta V}Z_m$ and $\pi$
is exactly the conditioned law of the fluctuation estimate.
All powers of the shifted gauge scalar are the same below.
Let $\lambda$ be its $\xi$ marginal and $\nu_\xi$ either
conditional half marginal. Define $Q$ as in §1. We have
$$
                  D_{\rm KL}(\pi\Vert Q)\le C A\ell^3/\beta .       \tag{3}
$$
Indeed condition on $\xi$ with positive paired mass. Before
inserting $K_m$ use the product of the normalized restrictions
of $\mu_\xi$. The upper bound in regular inverse (1) and
$|G_m|\le C A\ell^2/\beta$ give $K_m\le e^{C A\ell^2/\beta}$.
The lower integral of the residual and the same bound on $G_m$
give a lower bound $e^{-C A\ell^2/\beta-Ca}$ for the conditional
normalizer. Thus the entropy relative to this product is at most
$C A\ell^2/\beta+C a$, bounding mutual information by the
chain rule. This gives (3) without any pointwise lower bound.

Apply (2) with $B=K_0 e^{-G_0}$, $d=C a$ using the residual
integral at zero. This gives $\sigma$ with the same half
marginals as $\pi$, satisfying the hypothesis of the two
couplings estimate. In particular
$$
 \mathbb E_\pi G_m-\mathbb E_\sigma G_0
                   \le C[1+\sqrt{H H_0}+ A\beta^{-1-0.003}]
                   \le C a .                                       \tag{4}
$$
The last absorption uses
$H=A\ell^2/\beta$, $H_0=A\beta^{-1-1/3000}$.
This is where the local quadratic term cancels.

For each $\xi$ with positive mass write $s_\xi$ for the
conditional normalization $\int K_m d\mu_\xi d\mu_\xi$.
For the conditional couplings $\pi_\xi,\sigma_\xi$ put
$I_\xi(\rho)=D_{\rm KL}(\rho_\xi\Vert\nu_\xi\otimes\nu_\xi)$.
Then
$$
 \begin{aligned}
 \log s_\xi
    &=\mathbb E_{\pi_\xi}\log K_m-I_\xi(\pi)
                       -2\int\log(d\nu_\xi/d\mu_\xi)\,d\nu_\xi,\\
 \log\int K_0\,d\mu_\xi d\mu_\xi
    &\ge\mathbb E_{\sigma_\xi}\log K_0-I_\xi(\sigma)
                       -2\int\log(d\nu_\xi/d\mu_\xi)\,d\nu_\xi .
 \end{aligned}                                                       \tag{5}
$$
The first follows from the actual density and the second by
Jensen using the trial coupling only on its positive support.
For almost every such $\xi$ all terms are finite. Indeed the
conditional density at $m$ relative to the normalized product
was bounded above, $x\log x$ is bounded below, and (2) gives
both integrabilities for the new coupling because $G_0$ is
bounded. The two marginal integrals cancel **before** integration
over $\xi$.

By (3) of the coordinates each of the two doubled factors
at zero loses at most $e^{1/2}$ relative to mass $m$. Therefore
$$
 \begin{aligned}
 \frac{e^{-6\beta V} Z_0}{S}
     &\ge e^{-1}\int
         \frac{\int K_0\,d\mu_\xi d\mu_\xi}{s_\xi}\,d\lambda(\xi),\\
 \log\frac{Z_m}{Z_0}
     &\le \log 2+1+\mathbb E_\pi G_m-\mathbb E_\sigma G_0+
         C H_0 +D_{\rm KL}(\sigma\Vert Q)-\mathbb E_\sigma\log B
       \le C a .
 \end{aligned}                                                       \tag{6}
$$
Use Jensen on the first line, (5), $I_\xi(\pi)\ge0$,
regular inverse (1), (2) and (4). The physical ratio on the
left of (1) is nonnegative in the log by the overlap circle.
All estimates use the unrestricted denominator, including the
part outside the test set in the first line of (6).

A further consequence on the **conditioned** physical law is
$$
 \boxed{\displaystyle
 I_\pi(X:Y\mid\xi)+\mathbb E_\pi
          \left[(-\log K_m+G_m)_+\right]\le C a .}                 \tag{7}
$$
Indeed repeat (2) using $B=K_m e^{-G_m}$ instead. In (5)
use $K_m$ also in the second line, so the two left sides
are equal. Keep $I_\xi(\pi)$, and use the version of (4)
with $G_m$ in both places, valid since $|G_m-G_0|\le C$.
This bounds $I_\pi+\mathbb E_\pi(-\log K_m+G_m)$ by $C a$.
The negative part of this log difference is at most $C H_0$
by regular inverse (1). This deduction required both marginals
to be fixed and allowed an arbitrary reference sample for the
linearization, independently given $\xi$.

## 3. Undivided finite-rank sources at zero mass

For any two maps $Y_1,Y_2$ from $r$ complex slots to the fine
field space of operator norm at most a fixed $B_0\ge1$, take
$D'=D+Y_1Y_2^\dagger$, $p'=|\det D'|^{1/2}$. For $0\le r\le12V$,
$$
 \boxed{\displaystyle
 \log\frac{\int\sup_{Y_1,Y_2}p'\,d\mu_\beta}{Z_0}
                   \le C_{B_0}[a+rN(1+\log N)] .}                 \tag{8}
$$
For the ordered singular list of $D$ in decreasing order, the
$j+r$ slot of $D'$ is at most the $j$ slot of $D$. The first
$r$ slots are bounded by $1+B_0^2$. Every singular value of
$D_m$ dominates its massless counterpart and is at least $m$ by
$D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D$.
Thus the pointwise supremum is bounded by
$(1+B_0^2)^{r/2} e^{rt/2}p_m$ without excluding any configuration
with $p_0=0$. Take the smallest $t$ in (1). This also bounds
the integral of the supremum over original mixed unit-row words
up to even degree $r$ by
[mixed words (5)](overlap_sewing_words_dec20.md), since the
half product deleting the lowest $r$ complex slots is realized
by raising them to one with a rank-$r$ update of norm at most
one. Gauge spectators can be any functions bounded by one.

In particular take the **fixed** transported coisometry $Q_b$,
$b=N/32$, $c_b=(1-b^{-1})/2$, $r=12\cdot32^4$ and
$Y_1=Y_2=(bc_b)^{-1/2}Q_b^T$. Then the original top word
$T_b=c_b^{r/2}p'$ satisfies
$$
 \boxed{\displaystyle
       -\frac r2\log 2\le
       \log\frac{\int T_b\,d\mu_\beta}{Z_0}
                   \le C_r N^3\beta^{-1-1/100000}(1+\log\beta).}    \tag{9}
$$
Use [terminal spectral probability](terminal_spectral_probability.md)
for the lower bound. The rank term in (8) is $o(a)$ here.
At fixed terminal resolution the
[complete ordered coefficient bound](terminal_normalization_equivalence.md)
therefore gives the same upper log cost up to a rank-dependent
constant, retaining all blocking contacts. The upper bound in
(9) divided by the [earlier cost (7)](overlap_length_sources_dec22.md)
is at most $C\beta^{-1/100000}\ell^{-2}$.

## 4. A singular logarithm test without an iterated-log divisor

In the [unrestricted empirical test (4)](overlap_volume_sources_dec22.md)
use zero tilt, any fixed
$0\le q<\tfrac43(1+\kappa)$, and
$$
 \Phi(x)=x^{4/3}(1+\log(1+x))^q,\qquad
 u_N=A(1+\log N)^{-3q/4},\qquad rN(1+\log N)=o(u_N).
$$
For invertible $D'$ let $H_\Phi(D')$ be the sum of
$\Phi(|\log\sigma_j(D')|)$ over its complex singular slots
divided by $V$, and let $h_\Phi(0)$ be the corresponding integral
over the twelve free Brillouin-zone slots as there. At a zero
assign the entire weighted test zero. For fixed $\epsilon>0$,
$$
  \frac1{Z_0}\int\sup_{Y_1,Y_2}
     \left[p'\,\mathbf1_{\{|H_\Phi(D')-h_\Phi(0)|>\epsilon\}}\right]
            d\mu_\beta\le e^{-c_\epsilon u_N} .                     \tag{10}
$$
In particular this includes $q=4/3$ with no further logarithm.

Here are the changes to the cited proof. For $s\ge1$ retain
the bound $C[a+V(1+\log s)/s]$ on $\log(Z_{e^{-s}}/Z_0)$.
Above the threshold of (1) this follows from (1) alone. Below
it $V(1+\log s)/s\ge c A$, so
[inverse coupling (6)](overlap_length_sources_dec22.md)
suffices there. Floor the singular values at $e^{-s}$ on
dyadic $s$ through the first one above the threshold. For
$x_j=\log^+(1/\sigma_j(D'))$ interlacing gives
$$
   p'\exp\!\left(\tfrac12
          \sum_{j\ {\rm complex\ slots}}(x_j-s)_+\right)
             \le (1+B_0^2)^{r/2} e^{rs/2}p_{e^{-s}} .
$$
This holds simultaneously before taking the supremum. With
$M=a+rN(1+\log N)+z$, $z\ge0$, Markov at these tests costs
at most $e^{-z}Z_0$ in integrated exceptional supremum by
absorbing the log number of tests in $a$. Outside that
exception the surplus sum is at most
$C_{B_0}[M+V(1+\log s)/s]$ for all $s\ge1$, by using the
preceding dyadic point and the stronger $C a$ on the last
test. Also $\max_j x_j\le C_{B_0} M$ as the last test
height is $o(a)$. Now $a/u_N\to0$,
$\limsup\Phi(c u_N)/V\le C_q c^{4/3}$ for each fixed $0<c\le1$,
and $x\Phi'(x)/\Phi(x)\to4/3$. The tail integration of
volume sources §3 thus applies unchanged with $z=c u_N$.
The truncated bounded-variation estimate pays only $C r/V$
at fixed truncation, and the original face bound there gives
the same free center. This proves (10). The lower bound in
(9) gives the probability version for that updated matrix
under the actual fixed-grid top law.

The new log bound (9) still diverges. Neither a uniform positive
probability for a fixed terminal gap nor a cutoff-independent
upper bound in (9) has been proved. The all-scale normalization,
coupled trajectory and interacting continuum conclusions remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
