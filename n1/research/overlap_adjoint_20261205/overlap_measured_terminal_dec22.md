# A local resolvent bound on the unrestricted thermal terminal kernel

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **3999cbbf7c2e255828b6650988f9ef320b6b4492**.

## 1. Original top law with no preliminary tests

Use [measured tree (1)–(6)](overlap_measured_tree_dec22.md)
at **58a08d22bebb0af3dd18873fc3ffa49988eac0c0** and
[the original terminal calculation §§1–3](overlap_aligned_terminal_dec22.md)
at **47c936c03ec7c095e84f5fb7b655ac9b95b169ca**.
Keep $N=32b$, $b=3^i$, $\beta/\log N$ in a compact positive
interval, periodic links and spatial spin, antiperiodic time,
the November massless adjoint half overlap $D$ and one Majorana.
The gauge measure is the original smooth $d\mu_\beta=w\,dU$.
For the full fixed-grid terminal coisometry $Q=Q_b$ of rank
$r=12\cdot32^4$, $c_b=(1-b^{-1})/2$ and $t=(bc_b)^{-1}$ put
$$
 A=D+tQ^TQ,\quad T_b=c_b^{r/2}|\det A|^{1/2},\quad
 Z_T=\int T_b\,d\mu_\beta,\qquad
 d\mathbb P_{\rm top}=T_b\,d\mu_\beta/Z_T.
$$
On $T_b>0$ use $M=A^{-1}$, the actual terminal
$D_b=c_b^{-1}(1-tQ M Q^T)$ and the **field-dependent** floor
$$
                  \mu_*=\frac1{16(1+\|M\|)} .
$$
For any $\mu>0$ take the positive resolvent
$\mathcal R_\mu=(D^\dagger D+\mu^2)^{-1}$. At this floor
give every edge of the fine transport tree length
$$
 \left(1+\beta+\operatorname{Tr}(B_e^2\mathcal R_\mu)
          +\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}
                                                        \right)^{-1}
$$
using [the same endpoints and face margins (1)](overlap_measured_metric_dec22.md).
Use the tree distance $\omega_\mu$ and local two-site sum
$Y_\mu$ of measured tree (1). Let $B_\mu(s)$ be the maximum
number of sites in a closed tree ball of radius $s$ in this
metric. The Schatten $2j$ norm of $M$ is denoted by $\|M\|_{2j}$.

For every $\epsilon,B>0$ and fixed positive integer $j$,
except with probability at most $C_{\epsilon,B,j}N^{-B}$
under $\mathbb P_{\rm top}$, the following hold:
$$
 \boxed{\begin{aligned}
 \|1-c_bD_b\|^2
      &\le N^{-2+\epsilon}Y_{\mu_*}(N^\epsilon),\\
 \|1-c_bD_b\|^{2j}
      &\le N^{-4-2j+\epsilon} B_{\mu_*}(N^\epsilon)\|M\|_{2j}^{2j}.
 \end{aligned}}                                                     \tag{1}
$$
These are tail bounds **relative to the displayed random quantities**.
Neither a positive lower bound on the probability that the right
sides are small nor an expectation bound for $\|M\|_{2j}^{2j}$
is asserted. In particular there is no interchange of a
high inverse moment with the weighted Majorana integral.

## 2. A higher power without differentiating a sharp spectral projection

First take a deterministic $N^{-8}\le\mu\le1$ and the joint
event $8\mu\|M\|\le1$. As in measured tree (2), for any
$\eta>0$ outside an exception of top probability at most
$C_{\eta,B,j}N^{-B}$ on this event we have
$$
       \|Q\mathcal R_\mu^{j/2}\|_{\rm HS}^2
          \le N^\eta b^{-4} B_\mu(N^\eta)
                          \operatorname{Tr}\mathcal R_\mu^j .       \tag{2}
$$
We supply the change in its proof. With $K=\Gamma D+\mathrm i\mu$
use the row times $K^{-j}$, whose norm is the one in (2)
by normality. Keep the joint sample law, the tree partition
with $\eta$ in place of $\epsilon$, the same motions and
cutoff (5) there. Write $n$ for the maximum cardinality of
the nonempty sets $C_i$ of one group. This is fixed on
the orbit. For the full projection $E_i$ on $C_i$ use
$$
 \|R_i K^{-j}\|\le b^{-2}\sqrt{|C_i|}\|E_i K^{-j}\|_{\rm HS},
 \qquad \Theta=b^{-4} n\operatorname{Tr}\mathcal R_\mu^j .
$$
Here $R_i$ is the row restricted to that set. The sum
of the squared costs is at most $\Theta$ by disjointness.
The reciprocal of $\Theta$ is bounded by $C_j b^4$.
For the derivatives write $\operatorname{Tr}\mathcal R_\mu^j$
as a trace of $2j$ factors $K^{-1}$ or $K^{-\dagger}$.
In each differentiated factor keep one inverse in
Schatten $2j$ norm and estimate all the other products
by the operator bound on $K^{(l)}K^{-1}$ or its adjoint
from the [positive extension §2](overlap_measured_metric_dec22.md).
For one angular coordinate this costs $C_l\Lambda^l$ at
each positive total order $l$ in that factor, with the
small parameter $\Lambda$ of measured tree §3. Schatten
Hölder gives
$$
              |\partial_i^l\Theta|\le C_{l,j}\Lambda^l\Theta .
$$
The reciprocal powers used in the moments inherit this
relative estimate. For an assignment with a singleton
each factor $K^{-j}$ has derivatives of order $l$ bounded
by $C_{l,j}\mu^{-j}\Lambda^l$ in operator norm. Thus
the fixed polynomial loss per position grows with $j$
but is independent of the number of integrations by
parts. Increase that number after the moment order.
The assignments without singletons and the discarded
indices use the sum of squared costs just proved. This
proves measured tree (6) with the new $\Theta$.
The number of groups is $O(1+\log N)$, so even charging
their full trace separately and adding by Cauchy–Schwarz
costs at most $C(1+\log N)^2$. On the initial sample
bounds $n\le B_\mu(N^\eta)$ by the within-set distance
estimate. Absorb the logarithms in the same slack between
the threshold exponent $\eta/2$ and $\eta$, proving (2).

## 3. Returning to the actual shift

Put $X=tQ M Q^T$. The identity
$\operatorname{Re}M=M^\dagger(D^\dagger D+tQ^TQ)M$
gives $\|X\|\le1$. Since $D M Q^T=Q^T(1-X)$,
$$
 \|\mathcal R_\mu^{-1/2} M Q^T\|^2
          \le 4+\mu^2\|M\|^2\le5
                   \qquad(8\mu\|M\|\le1).
$$
In particular $\|X\|^2\le 5 t^2\|Q\mathcal R_\mu Q^T\|$.
By Jensen on the spectral probability of $\mathcal R_\mu$
in the unit vector $Q^T v$ for a unit terminal $v$,
$$
             \|X\|^{2j}\le 5^j t^{2j}
                                \|Q\mathcal R_\mu^{j/2}\|_{\rm HS}^2 .
                                                                    \tag{3}
$$

If $\mu_*\ge N^{-8}$ choose the first dyadic floor $\mu$
at or above $\mu_*$, so $\mu_*\le\mu<2\mu_*$ and
$8\mu\|M\|\le1$. Apply measured tree (2) and the present
(2) at every such deterministic floor, with $\eta<\epsilon$
and failure exponent $B+2$. Only $O(1+\log N)$ floors occur.
As $\mu$ increases the local site norms decrease and tree
distances increase. Thus $Y_\mu(s)\le Y_{\mu_*}(s)$ and
$B_\mu(s)\le B_{\mu_*}(s)$. Also in increasing order
$\sigma_{l+r}(D)\ge\sigma_l(A)$ by rank interlacing, so
$$
 \operatorname{Tr}\mathcal R_\mu^j
    \le r\mu^{-2j}+\|M\|_{2j}^{2j}
    \le C_j\|M\|_{2j}^{2j}.
$$
For the last inequality the dyadic choice $\mu\ge\mu_*$
gives $\mu^{-1}\le16(1+\|M\|)$, and
$\|M\|\ge(1+t)^{-1}$ absorbs the constant term.
Insert these bounds in (3), using measured tree (2)
for the first line of (1). Absorb the fixed constants
by $\eta<\epsilon$.

If $\mu_*< N^{-8}$, then $\|M\|>N^8/32$ for large $N$.
In a unit right singular vector for the least singular
value of $A$,
$$
         \sigma_{\min}(D)^2\le\langle\operatorname{Re}A\rangle
                             \le \|M\|^{-1}<32N^{-8}.
$$
Consequently $Y_{\mu_*}(s)\ge b^{-4}\operatorname{Tr}
\mathcal R_{\mu_*}\ge cN^4$ for $s\ge0$ by the diagonal pairs.
The second right side of (1) is at least
$c_j N^{-4+14j+\epsilon}$. Both bounds now follow from
$\|X\|\le1$ alone. This proves (1) on the full probability
space. In particular neither $\mu_*$ nor the singular values
of the shifted matrix have been differentiated.

## 4. Vacuum and ordered source consequences

For a fixed $\epsilon>0$ take any event $\mathcal E_N$
on which one of the right sides of (1) is bounded by
$N^{-2\delta}$ in the first line or $N^{-2j\delta}$
in the second, with $\delta>0$. Use $p_0=|\det D|^{1/2}$,
$Z_0=\int p_0\,d\mu_\beta$. The complete terminal identity
$p_0/T_b=\operatorname{Pf}(C D_b)$ includes every exact
kernel sector. Such a field requires $\|X\|\ge1$ if
$p_0=0$ and $T_b>0$. Therefore
$$
 \begin{aligned}
   \mathbb P_{\rm top}(\mathcal E_N,\ p_0=0)&\le C_B N^{-B},\\
   \left|Z_T^{-1}\int_{\mathcal E_N}p_0\,d\mu_\beta
            -c_b^{-r/2}\mathbb P_{\rm top}(\mathcal E_N)\right|
                    &\le C_\delta N^{-\delta},\\
   Z_T^{-1}\int_{\mathcal E_N}
                 |I_J-p_0 I_{J,\mathrm{contact}}|\,d\mu_\beta
                    &\le C_{J,\delta} N^{-\delta}.                  \tag{4}
 \end{aligned}
$$
Here $I_J$ is any fixed ordered coefficient with the original
bounded rows and gauge spectator of modulus at most one.
The contact uses the noise covariance $-c_b C^{-1}$ only.
Indeed divide by $T_b$ on its positive set and use the
bounded terminal polynomials of original terminal §3 at
$D_b$ and at $c_b^{-1}1$ on $\|X\|\le N^{-\delta}$.
On the exception use $\|X\|\le1$ and (1) with $B>\delta$.
All coefficients vanish on $T_b=0$. The last two error
bounds use (1) at parameters chosen for the asserted event.

In particular if the lower limit of the probability of
$\mathcal E_N$ is at least $p>0$, then
$$
                       \limsup_N Z_T/Z_0\le 2^{-r/2}/p .             \tag{5}
$$
Equivalently for an obstruction, on any subsequence with
$Z_T/Z_0\to\infty$ the probability of **each** of the
small right-side events just specified tends to zero.
This follows from (4) by nonnegativity. The same proof
works for $\|X\|\le q<1$ using a fixed positive lower
bound $[(1-q)/c_b]^{r/2}$ on the vacuum polynomial
instead of the asymptotic expansion.

## 5. Exceptional long runs are allowed

For a ternary divisor $L$ of $b$, let $\mathcal W_L$ be the
actual mesh-$L$ runs as in original terminal §1. Write
$D_L(s)$ for the **number** of them of total length at most
$s$ in $\omega_{\mu_*}$. Then, deterministically,
$$
            B_{\mu_*}(s)\le 81 L^4 (1+D_L(s)).                      \tag{6}
$$
In fact take the roots of the two $L$-subcells containing
the endpoints. The path between these roots is the coarse
tree path with edges replaced by their runs. Concatenate
the two end paths inside the endpoint subcells and erase
backtracking. An expanded edge lies in the subcell of its
parent except for its last vertex in the child. The coarse
path is simple, so only its first and last edges can have
a part erased. Every other run must therefore have length
at most $s$ if the endpoints are in the prescribed ball
relation. In the forest of these short coarse edges, start
with the center subcell and its neighbors in the coarse
tree, at most nine vertices. The union of their components
has at most $9+D_L(s)$ vertices. One last neighbor expansion
costs at most a factor nine. Each resulting subcell has
$L^4$ sites, proving (6), including the cases of zero,
one and two coarse steps.

For instance let $L$ be the first ternary power at least
$N^\lambda$, $0<\lambda<1$. Suppose that, except on at most
$C N^\tau$ runs, each has at least $cL$ individual links
with $d_e\le C N^\nu$ evaluated at $\mu_*$, where
$\tau\ge0$ and $\nu<\lambda$. There is no cap on the other
link costs. For $0<\epsilon<\lambda-\nu$ the good runs
have length greater than $N^\epsilon$ eventually. Thus
(1), (4) hold with any positive $\delta$ as indicated
in the following two cases, choosing $\epsilon$ sufficiently
small:
$$
 \begin{array}{c|c}
 \text{additional condition}&\text{allowed decay}\\ \hline
 \|M\|_{\rm HS}\le C N^{2+\gamma}
       & 2\delta<2-2\gamma-4\lambda-\tau\\
 \|M\|_{4}\le C N^{1+\gamma}
       & 4\delta<4-4\gamma-4\lambda-\tau .
 \end{array}                                                        \tag{7}
$$
For the first line the link condition can be evaluated at
$N^{-2-\gamma}$ instead when $\gamma\ge0$: on the stated
Hilbert–Schmidt bound $\mu_*\ge c' N^{-2-\gamma}$, so
the actual costs increase by at most a fixed factor.
In particular the former arithmetic-mean tests imply the
new fraction condition with $\tau=0$ by Markov counting.
At $\gamma=1/10,\lambda=2/5,\nu=1/5,\tau=0$ the first line
gives every $\delta<1/10$, whereas the former
$2\gamma+3\lambda<1$ fails. In the second line
$\gamma=1/20,\lambda=4/5,\tau=1/5$ also give every
$\delta<1/10$ for any fixed $\nu<4/5$.

No lower probability for the conditions in (4) or (7)
has been established. The unrestricted fixed-resolution
partition ratio, estimates through the scale induction,
interacting trajectory and continuum limit remain open.
There is no change of regulator or assessment.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
