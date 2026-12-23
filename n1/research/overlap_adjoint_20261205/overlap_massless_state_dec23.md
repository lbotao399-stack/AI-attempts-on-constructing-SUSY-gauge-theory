# Local convergence in variation at fixed cutoff, including the massless sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01, D02, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the action and signs](overlap_massless_boxes_dec23.md).
Fix $\beta\ge0$ and send $N=32\cdot3^i$ to infinity. This
step does not take a continuum limit. Use the infinite lattice
and internal-link marginals of [equilibrium (1)–(4)](overlap_cut_law_dec19.md),
blob **673a87cdc5f0acf3d6919deb5ce97a9fb0b0163c**.
Write $h$ for its negative specific relative entropy,
$g_\beta$ for the expected sum of the original six log gauge
weights at the origin, $f_m$ for the diagonal log Majorana
term, and $P(m,\beta)$ for the limiting log partition per site.

## 1. Equality of the three limits

Allow any convergent sequence $m_N\to m$ in $[0,1]$.
For $\eta_N=\mathbb P_{m_N}$ use the periodic gauge lifts
$\nu_N$. These are translation invariant, restoring the seam
in the finite determinant by site signs. Let $\nu$ be **any**
weak subsequential limit on the compact product space. Then
on that subsequence
$$
 \boxed{\begin{aligned}
 -V^{-1}D_N^{\rm tor}(\eta_N)&\longrightarrow h(\nu),\\
 V^{-1}\mathbb E_{\eta_N}\log w_N&\longrightarrow g_\beta(\nu),\\
 V^{-1}\mathbb E_{\eta_N}\log p_{m_N}&\longrightarrow f_m(\nu),\\
             h(\nu)+g_\beta(\nu)+f_m(\nu)&=P(m,\beta).
 \end{aligned}}                                                       \tag{1}
$$
Here $D_N^{\rm tor}$ is relative entropy on all torus links
to product probability Haar, $w_N$ the full product of the
unshifted gauge factors. The three limits are finite.

Indeed [vacuum (4)](overlap_cut_vacuum_dec19.md) gives uniform
pressure convergence in mass. The limit is continuous by
finite-cutoff continuity and uniform convergence. Equivalently
at zero use [the frequency bound (1)](overlap_frequency_mass_dec20.md)
after taking $N$ to infinity. The sum of the three quantities
on the left is exactly $V^{-1}\log Z_{m_N}$. By equilibrium (3)
their upper limits are at most the three corresponding terms
on the right. For the fermion term take $u>m$ fixed up to
one, use $p_{m_N}\le p_u$ eventually and the massive local
approximation in (3), then decrease $u$ to $m$. At $m=1$
use $u=1$. The sum of the upper bounds is at most
$P(m,\beta)$ by equilibrium (2). Since each term is bounded
above and the sum has a finite limit, equality holds in
each bound and proves (1).

There is a second application at $m=0$. Take $\eta_N$ to
be the probability normalized by the complete terminal top
at one fixed origin and fixed terminal rank, or by the
supremum of the full terminal readings including contacts
of equilibrium §3. In these two cases use the **averaged**
periodic lift $\nu_N$, over all $V$ translations. Replace
$p_{m_N}$ on the third left side of (1) by the respective
nonnegative weight. The upper bound
$C_r u^{-r/2}p_u$ of equilibrium (4) at fixed rank $r$
adds a vanishing per-site cost for fixed $u>0$. Vacuum (5)
gives the same limit of the sum. The proof of (1) applies.
One may also condition any of the laws on an event with
negative log probability $o(V)$ and average the lifts.
Only the per-site log probability enters the sum. The
gauged top at the original distinguished location need
not have the translation-averaged local limit.

## 2. No residual entropy in a fixed marginal

Write $D_L(\rho)$ for the relative entropy to product Haar
of the internal links of a cube of side $L$ in a law $\rho$.
For every fixed $L\ge4$,
$$
 \boxed{\displaystyle D_L(\nu_N)\longrightarrow D_L(\nu),
       \qquad \|\nu_N|_L-\nu|_L\|_1\longrightarrow0.}               \tag{2}
$$
The norm here is the integral of the absolute density
difference. This also proves variation convergence on any
fixed finite link set, by taking a cube around it. Neither
claim requires a uniform lower bound on a Dirac singular value.

First, by averaging translates on the torus, convexity,
and tiling with disjoint cubes of any fixed side $R$,
$$
  \lfloor N/R\rfloor^4 D_R(\nu_N)\le D_N^{\rm tor}(\eta_N).
$$
Hence $\limsup_N D_R(\nu_N)/R^4\le-h(\nu)$ by (1), and
$D_R(\nu)/R^4\to-h(\nu)$ as $R\to\infty$ by equilibrium (1).
For $R=lL$, with $l$ a positive integer, let the reference
on the $R$-cube use the product of the $l^4$ internal
$L$-cube marginals of $\rho$, with independent Haar on
**all leftover links**. Write $J_R(\rho)$ for the divergence
of the full internal $R$-cube marginal to this reference.
At each of our measures the finite entropies give exactly
$$
                 D_R(\rho)=l^4D_L(\rho)+J_R(\rho).
$$
Indeed subtract the logs of the marginal densities,
integrating each on its own marginal. The reference varies
weakly continuously with $\rho$ by continuity of finite
products. Joint lower semicontinuity of relative entropy
follows from the continuous-test supremum of equilibrium §1,
so $\liminf_N J_R(\nu_N)\ge J_R(\nu)$. Therefore
$$
 0\le\limsup_N\frac{D_L(\nu_N)-D_L(\nu)}{L^4}
     \le-h(\nu)-D_R(\nu)/R^4 .
$$
The lower bound follows from lower semicontinuity of $D_L$.
Send $l$ to infinity.

For the last assertion of (2) let $P_N,P$ be the two
$L$-cube marginals and $Q_N=(P_N+P)/2$. Subtract the
relative entropy of the mixture to product Haar from the
mean of the two entropies. The difference is
$$
 \tfrac12 D_{\rm KL}(P_N\Vert Q_N)
 +\tfrac12 D_{\rm KL}(P\Vert Q_N)
                        \ge\tfrac18\|P_N-P\|_1^2 .
$$
The right side tends to zero since $Q_N$ converges weakly
to $P$ and the two original entropies converge to the
entropy of $P$. This proves (2). In particular no uniform
continuity assumption on bounded gauge spectators is needed.

## 3. Local spectral tails in the massless limit

For any maximizer at $m=0$ let $\mu$ be the expected spectral
measure of $|D|$ at the origin traced over its twelve slots.
The total mass is twelve. The circle identity and the variational
inequality give for $t\ge1$
$$
 \begin{aligned}
 \tfrac14\int\log(1+e^{-2t}(x^{-2}-1))\,d\mu(x)
 &= f_{e^{-t}}(\nu)-f_0(\nu)\\
 &\le P(e^{-t},\beta)-P(0,\beta)
                 \le C(1+\log t)/t .
 \end{aligned}
$$
The last step is [frequency sources (3)](overlap_frequency_sources_dec20.md),
obtained from boxes (2) at fixed $t,\beta$ by taking $N$ to infinity. Finiteness of $f_0$ excludes an atom at zero.
On $0<x\le e^{-2t}$ the integrand without $1/4$ is at least
$\log(1/x)$. Hence
$$
 \boxed{\displaystyle
    2t\,\mu([0,e^{-2t}])
     \le\int_{[0,e^{-2t}]}\log(1/x)\,d\mu(x)
     \le C(1+\log t)/t .}                                           \tag{3}
$$
For example, for $1\le q<2$ this gives a finite $q$-th
moment of $|\log x|$ by integration of
$C(1+\log t)t^{q-3}$ for $t\ge1$. Zero local trace of the
kernel at each site implies the full kernel is almost surely
zero by positivity and countability, as in equilibrium §4.
No gap follows.

For the unconditioned sea with $m_N\to0$, the finite positive
measures obtained by multiplying the local gauge law by
$-\tfrac14\operatorname{tr}_0\log(D_{m_N}^\dagger D_{m_N})$
also converge in variation on each fixed link set to the
corresponding infinite-lattice measure at zero. Define the
finite density arbitrarily on its vacuum-null singular set.
First replace the mass inside the logarithm by fixed $u>0$.
The traces are uniformly approximable by bounded continuous
finite-link expressions by the massive approximation in
[the volume-first proof §1](overlap_thermal_boxes_state_dec23.md)
or the norm-convergent log series. Thus (2) applies even
with an extra bounded measurable test on the specified links.
The loss before the replacement is nonnegative for all
large $N$ by the circle identity. Its expectation tends
to $f_u(\nu)-f_0(\nu)$ by translation, (1) and that same
approximation. The infinite loss is exactly this difference.
Send $u$ to zero. This argument uses the normalized sea
rather than a shifted action in the expectation.

The fixed-cutoff conclusion is subsequential. It neither
constructs an infinite-volume determinant ratio at zero mass
nor proves uniqueness of the Gibbs state.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
