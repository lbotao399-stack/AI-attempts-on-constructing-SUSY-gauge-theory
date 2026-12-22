# Overlap pressure below inverse beta squared at a physical mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

Use [intervals (1)–(6)](overlap_scale_intervals_dec22.md) and
[tree (1)–(7)](overlap_scale_tree_dec22.md) at
**80358a07b8c7eb2491ddda1e3fa2403e6fcefe3d**. Keep the original
positive Majorana vacuum $Z_m=\int|\det D_m|^{1/2}d\mu_\beta$,
$D_m=m+(1-m)D$ with the November adjoint overlap, full smooth
gauge product, periodic gauge and spatial spin, antiperiodic time,
$N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\beta/\log N$ in a fixed
compact positive interval. Write $\ell=1+\log\beta$,
$\kappa=1/100000$, $d=\lceil\beta^{3/4}\rceil$. For all sufficiently
large $N$ we prove
$$
 \boxed{\begin{aligned}
 t&\ge C_1 d\ell,\qquad m=e^{-t},\\
 0\le\log\frac{Z_m}{Z_0}
    &\le C V\ell\beta^{-1-\kappa}
                  \left(\frac\beta N+\frac{\ell+\log(1+t)}t\right).
 \end{aligned}}                                                      \tag{1}
$$
In particular, uniformly for every fixed $\delta>0$ and
$0\le m\le N^{-\delta}$,
$$
     \boxed{\displaystyle
      0\le\frac1V\log\frac{Z_m}{Z_0}
                 \le C_\delta\ell^2\beta^{-2-\kappa}
                        =o(\beta^{-2}).}                              \tag{2}
$$
This includes $m=1/N$. The right side of (2) is per fine site.

## 1. Joining the homogeneous trees

First fix a power of two $q$ satisfying intervals (5), with
$k=\lfloor N/q\rfloor$. We prove
$$
               0\le\log(Z_m/Z_0)\le C q H_1\ell,\qquad
                    H_1=A\beta^{-1-\kappa}.                         \tag{3}
$$
Use the [nonnegative kernels and tilted measures of cycles §§2–3](overlap_doubling_cycles_dec22.md)
on the input main. In detail, use the exact split
[mixture (2)](overlap_frequency_mixture_dec20.md) on all cuts,
and shift each gauge weight by $e^{-\beta}$. A type $s=(a,l)$
specifies the length $a=k,k+1$ and the exact integer level of
the two-ended test. Each leaf $X$ has weight
$$
 \mathbf1_s(X)\,\widehat w_X\sqrt{p_{XX,0}}\,
               F_\xi(X_{\rm left}) F_\eta(X_{\rm right})\,dX ,
$$
with the shifted internal gauge weight, endpoint factors at
splits $\xi,\eta$ and internal Haar. For a list $\mathbf s$
of $q$ types the cyclic product with each split integrated once
is $\mu_{\mathbf s}$. Write $\mathcal G$ for the sum of the
original $g$ on all cuts and $\mathcal F$ for the sum of any
bounded real reversal-invariant function $f$ over the leaves,
including both split variables in its argument.

On $q$ equal types $s$ use the homogeneous tree restrictions
(1) of the new tree proof through the two halves and leave the
last closure unrestricted. Let $M_s$ be the shifted zero-mass
thermal measure at period $qa$ with these types, restrictions
and the factor $e^{-\mathcal G}$, without normalization. Then
$$
 \log\int e^{\mathcal F}d\mu_{\mathbf s}
   \le\frac1q\sum_{i\ {\rm leaves}}\log\int e^{\mathcal F}dM_{s_i}
                     +C H_1\ell\sum_{i\ {\rm leaves}}l_i .           \tag{4}
$$
Indeed for one type let $K_n$ be the split kernel after joining
$n$ leaves, with $e^f$ on each leaf and
$\mathbf1_{\mathcal E_u} J e^{-g}$ for each join of children
of size $u$. The Gaussian bounds of cycles §2 apply to $K_1$.
All $K_n$ are symmetric nonnegative Hilbert–Schmidt kernels,
since reversal permutes the same tests and tree (2) bounds
$K_{2n}$ pointwise by $e^{C l B_n} K_n^2$ at each fixed cutoff.
For each nonnegative square-integrable function $w$, absorb
$w$ on the outside of each copy at a fixed common middle split.
Tree (2) for independent identical conditional samples gives
$$
       \langle w,K_{2n}w\rangle\ge
                      e^{-C l B_n}\langle w,K_n^2w\rangle .
$$
At power $p=q/n\ge4$ test on the nonnegative columns of
$K_n^{(p-2)/2}$, integrate, and use Schatten Hölder to obtain
$$
     e^{-C l B_n}\|K_n\|_p^p
         \le\operatorname{Tr}(K_{2n} K_n^{p-2})
         \le\|K_{2n}\|_{p/2}\|K_n\|_p^{p-2}.
$$
Thus the log cost for this height is $C l B_n q/(2n)$.
At $n=q/2$ use tree (2) at both shared variables to close
with the same cost formula. The sum over heights is at most
$C q l H_1\ell$ by tree (2), with no extra $\log q$.
The single-join ratios telescope to the original zero-mass
integrand. This bounds $\|K_1\|_q^q$ by
$e^{C q l H_1\ell}\int e^{\mathcal F}dM_s$. Schatten Hölder on
the original mixed list proves (4). All comparisons of integrals
can be made before taking logs if a type has zero weight.

## 2. The original period and the common local term

Here are the checks allowing the use of cycles §§3–4 and
[the directed cut comparison (2)–(5)](overlap_doubling_sources_dec22.md)
with the new range of $q$.

First $q/N\le1/(24d)$, so both even periods $qa$ obey
$|qa-N|\le q<N/4$. For $z_j(0)=\log\widehat Z_{j,0}$ the
midpoint iteration of cycles §1 gives
$$
 z_{qa}(0)\le(qa/N)z_N(0)+C A(\beta^{-1/15}\ell+q/N).
$$
That argument uses the two comparable lengths $N/2,N/2+u$
until $|u|>N/4$, with the last pressure error times a factor
at most $4|qa-N|/N$. It has no other restriction on $q$.
The error is $O(q H_1\ell)$ since $q\ge\beta$ and
$\beta^{1+\kappa}/N\to0$.

Use the prescribed mixed lengths adding to $N$. Let $\pi$
be the lifted mass-$m$ law on this circle conditioned on
$\sum_i l_i\le C_6 q$ with probability at least $1/2$ by the
single-leaf estimate in intervals §3. Let $w_s$ be its probabilities
of type at a uniform leaf and $p_{\mathbf s}$ its list probabilities.
The entropy of the list is at most $Cq$ by the product reference
with weights $2^{-l}/2$ for each length. Use (4) for every bounded
tilt, and [the original whole-circle estimate (7)](overlap_doubling_ends_dec22.md)
on the **individual** leaves, both at $m$ and at zero.
This estimate uses the common end tests (6) of that proof and
the operator norm of the direct sum and permutation in
[single join (1)](overlap_doubling_join_dec22.md). The errors
sum as $C H_0\sum l_i$, $H_0=A\beta^{-1-1/3000}$, independently
of $q$. In particular, at zero
$dM_s/d\mu_{s^q}\le\exp(C q l H_0)$ even with the changed
restrictions. At $m$ the extra leaf log ratios cost $C q H_0$
under $\pi$ by the level test.

These are the hypotheses in the occupancy-count duality and
entropy comparison of cycles (3)–(6). That proof uses a finite
collection of types at each fixed cutoff and takes the partition
limit there. Thus there are probabilities $\sigma_s\ll M_s$ whose
mixture $\sigma$ with weights $w_s$ matches the uniform leaf of
$\pi$ modulo reversal. With bars for normalization and $D(\cdot\Vert\cdot)$
for relative entropy, its two conclusions give
$$
 \begin{aligned}
 z_N(m)-z_N(0)&\le \mathbb E_\pi\mathcal G-\mathbb E_\sigma\mathcal G
                                              +C q H_1\ell,\\
 \sum_{\mathbf s\ {\rm lists}} p_{\mathbf s}
   D(\pi_{\mathbf s}\Vert\bar\mu_{\mathbf s})
       +\sum_{s\ {\rm types}} w_s D(\sigma_s\Vert\bar\mu_{s^q})
        &\le C q H,\qquad H=A\ell^2/\beta .
 \end{aligned}                                                       \tag{5}
$$
Here $\pi_{\mathbf s}$ is conditional on the list. The first
line uses $\sum_s w_s qa=N$ exactly. The second also uses
$|g|\le C l H$ for two ends at level $l$ and
$z_N(m)\ge z_N(0)$ by slotwise monotonicity.

For a uniform directed crossing the second line yields the
conditional mutual information bound $C H$ in directed cut (2):
use the two disjoint neighbor pairings, the two orders, and
divide by $2q$. Conditioning on its incident leaf type and both
of that leaf's split variables is unchanged. The inner strip length
$R_0=\lceil\beta^{0.05}\rceil$ satisfies $R_0=o(k)$.
Thus the packing at a **specified** length in directed cut (3)
still has at least $c N/R_0$ copies, since a start excludes
at most $C R_0$ others including the two translates by that length.
There are only two possible lengths. No other splits are retained
in that conditional pure-gauge estimate. The entropy of the
single level and the binary event stays bounded by their first
moment bound. The expected strip entropy therefore stays at most
$C A\ell^3/\beta$. The common single-leaf law modulo reversal
and the two equiprobable directions give the same oriented
marginals. All local tests in directed cut (4)–(5) are unchanged
and their expected levels are bounded by a fixed constant.
That argument now gives
$$
 |\mathbb E_\pi\mathcal G-\mathbb E_\sigma\mathcal G|
         \le C q(\sqrt{H H_0}+A\beta^{-1-0.003})
         \le C q H_1\ell .
$$
Apply (5) and cancel the common shift. This proves (3).

## 3. Selecting the number of cuts

For $t\ge C_1d\ell$ take the least power of two at least
$$
       \max\left\{\beta,\ C_2 N\frac{\ell+\log(1+t)}t\right\}.
$$
Choose $C_2$ first large compared to the constant in intervals
(5). The displayed quotient decreases and at the lower endpoint
is at most $C/(C_1 d)$ for all sufficiently large $N$. Thus
with $C_1$ sufficiently large, $k\ge24d$ even after rounding.
Since $N/q\ge24d$, also $k+1\le2N/q\le t$ and
$C_0(k+1)(\ell+\log(k+1))\le t$. This proves (1) by (3).
For $t=\delta\log N$ one has $d\ell/t\to0$ and
$\ell+\log(1+t)\le C_\delta\ell$. Monotonicity proves (2),
including the zero endpoint. The bound still permits a divergent
total logarithm. It is not a uniform bound for the terminal word.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
