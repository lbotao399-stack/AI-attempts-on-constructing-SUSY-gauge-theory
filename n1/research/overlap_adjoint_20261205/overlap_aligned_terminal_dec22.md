# Fixed-grid thermal overlap sources from the shifted trace and path averages

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c0001bf75afa5c59438854d0cd6b30c7f4a97ce7**.

## 1. A joint estimate in the physical probability

Use [the shifted test and the link metric (1)–(5)](overlap_aligned_density_dec22.md)
at **5ea58ca2e54445de0e05dd7fbf87551404759f98** and
[the branch estimate (1)](overlap_aligned_transport_dec22.md)
at **ad12915f64e44f08b147efb95e329a8db5284b6d**.
The law is the original single positive adjoint Majorana with
the smooth gauge product $d\mu_\beta=w\,dU$, antiperiodic
time, periodic spatial spin and links, and the actual top
density at **one fixed grid**. Thus $N=32b$, $b=3^i$,
$\beta/\log N$ is in a fixed compact positive interval,
$Q=Q_b$ has $r=12\cdot32^4$ rows,
$c_b=(1-b^{-1})/2$, $t=(bc_b)^{-1}$ and
$$
 A=D+t Q^T Q,\qquad
 T_b=c_b^{r/2}|\det A|^{1/2},\qquad
 d\mathbb P_{\rm top}=T_b\,d\mu_\beta/Z_T,\quad
 Z_T=\int T_b\,d\mu_\beta.
$$
Use $M=A^{-1}$ on the full-probability set $T_b>0$.
Keep the unmodified massless half overlap $D$ and write
$p_0=|\det D|^{1/2}$, $Z_0=\int p_0\,d\mu_\beta$.

Take fixed $\gamma\ge0$, $\nu>0$ and $\lambda$ satisfying
$$
                    \nu<\lambda,\qquad 2\gamma+3\lambda<1.
$$
Use the smallest ternary power $L\ge N^\lambda$. The
transport tree on subcells of side $L$ has fine edges
replaced by the corresponding straight $L$-link runs.
Let $\mathcal W_L$ consist of these runs inside the
terminal cells. Take $\mu=N^{-2-\gamma}$ and
$\mathcal R=(D^\dagger D+\mu^2)^{-1}$. Use the original
cosine margins $s_f$ and the exponentially decaying
endpoint multipliers $B_e$ of physical density §2. For
any fixed $C_0,C_2>0$ take the event
$$
 \mathcal E_N=\left\{
 \begin{aligned}
 &\|M\|_{\rm HS}\le C_0 N^{2+\gamma},\\
 &\max_{I\in\mathcal W_L}
 \frac1L\sum_{\substack{e\in I\\\mathrm{links}}}
 \left(1+\beta+\operatorname{Tr}(B_e^2\mathcal R)
       +\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}\right)
                                              \le C_2 N^\nu
 \end{aligned}\right\}.                                             \tag{1}
$$
For the terminal
operator $D_b=c_b^{-1}(1-tQMQ^T)$ and every
$0<\delta<(1-2\gamma-3\lambda)/2$, $B>0$, we prove
$$
 \boxed{\displaystyle
   \mathbb P_{\rm top}\{\mathcal E_N,\
            \|1-c_b D_b\|>N^{-\delta}\}
                    \le C_{B,\delta}N^{-B}.}                       \tag{2}
$$
For instance $\gamma=\nu=1/10$, $\lambda=1/5$ allow every
$\delta<1/10$. The inverse in the first test is of the
**shifted** matrix, including all terminal paths. The second
test is finite on every open-support field at fixed $N$,
including exact kernels. Neither an opening by gauge derivatives,
an unshifted inverse, a local chiral overlap, a small-slot
product nor a bound on the mass of a deleted sector occurs
in (1). The second test is a substantive local requirement.
A global average over all links does not by itself provide it.

## 2. Keeping the same tree in every row

Partition each terminal cell into the $L^4$-site subcells of
the [actual hierarchy §§1–3](uv20_exact_blocking.md).
On the coarser tree the depth of a subcell root is the
sum of its four coordinate offsets, in units of $L$ from
the terminal root. Indeed the digit path uses positive
steps, ending at that root on the integer lift. At every
positive depth take the final incoming run of each subcell
at that depth, and use its entire cube in branch estimate
(1). The runs are edge disjoint. On a path to another
subcell the coarser steps increase depth by one, so at most
one selected step occurs. Within a final subcell the path
may follow part of an outgoing selected run before turning.
It can do so only from the preceding depth and then along
a prefix, since it remains inside that subcell. The coarse
path to this preceding root used no selected run.
These facts verify the two path conditions also for entries
of $Q$ outside the observed row. The time seam contributes
its original scalar signs. In particular the density is
never restricted to one depth.

Let $E_j$ denote the site projection of the cubes at depth
$j$ on the whole lattice. Set $J=\mu\mathcal R^{1/2}$.
The $E_j$ are disjoint with sum one. At $j=0$ use the
deterministic bound $\|Q E_0\|\le(L/b)^2$ by the site
weights and disjoint terminal cells. At positive depth use
branch estimate (1). There are at most $1+4b/L$ depths.
For any $\epsilon>0$, outside a set of top probability
at most $C_{\epsilon,B}N^{-B}$ on (1),
$$
 \begin{aligned}
 \|QJ\|_{\rm HS}^2
 &\le (1+4b/L)
      \sum_{\substack{j\\\mathrm{depths}}}\|Q E_j J\|_{\rm HS}^2\\
 &\le (1+4b/L)N^\epsilon(L/b)^4
      \sum_{\substack{j\\\mathrm{depths}}}\|E_jJ\|_{\rm HS}^2\\
 &\le C N^\epsilon(L/b)^3.                                         \tag{3}
 \end{aligned}
$$
The last sum is $\operatorname{Tr}J^2\le r+C_0^2$ by
interlacing. The union used the branch estimate with $B+2$.
Retaining the trace on the actual sites of each group is
essential in the second line.

On $T_b>0$, $D M Q^T=Q^T(1-tQMQ^T)$. The identity
$\operatorname{Re}M=M^\dagger(D^\dagger D+tQ^TQ)M$
gives $\|tQMQ^T\|\le1$ by testing on $Q^T v$. Consequently
$$
 \|\mathcal R^{-1/2}M Q^T\|^2
   \le \|D M Q^T\|^2+\mu^2\|M Q^T\|^2\le 4+C_0^2
$$
on (1). The Hilbert–Schmidt norm in (3) therefore gives
$$
 \|tQ M Q^T\|\le t\mu^{-1}\|QJ\|_{\rm HS}\sqrt{4+C_0^2}
             \le C N^{-(1-2\gamma-3\lambda-\epsilon)/2}.            \tag{4}
$$
Choose $\epsilon$ with strict slack. This proves (2).
All three lines of (3) and the last factorization retain
the full fine spectrum. In particular an eigenvalue of
$D$ far below the floor $\mu$ is not replaced in $M$.

## 3. Zeros, ordered coefficients and normalization

Use the exact [Gaussian and vacuum identity](terminal_spectral_probability.md)
on $T_b>0$,
$$
              p_0/T_b=\operatorname{Pf}(C D_b).
$$
The right side is the product of square roots of the
terminal singular values. A vacuum-null field has singular
$D_b$, hence $\|1-c_bD_b\|\ge1$. Thus (2) bounds the **entire**
portion of (1) with $p_0=0$ by $C_{B,\delta}N^{-B}$
in the top probability. This treats charged and accidental
zeros together. No conclusion on their probability off
(1) is used.

For an ordered terminal coefficient $I_J$ with the physical
rows and noise, take $I_{J,{\rm contact}}$ from the noise
alone, with the same spectator. Here the subscript $J$
is the ordered insertion label. For bounded row norms,
fixed degree and spectators of modulus at most one,
$$
 \boxed{\begin{aligned}
 \frac1{Z_T}\int_{\mathcal E_N}
                 |I_J-p_0 I_{J,{\rm contact}}|\,d\mu_\beta
                  &\le C_{J,\delta}N^{-\delta},\\
 \left|\frac1{Z_T}\int_{\mathcal E_N}p_0\,d\mu_\beta
       -c_b^{-r/2}\mathbb P_{\rm top}(\mathcal E_N)\right|
                  &\le C_\delta N^{-\delta}.                        \tag{5}
 \end{aligned}}
$$
Indeed the unnormalized Gaussian divided by $T_b$ is
$\exp(\chi_b^T C D_b\chi_b/2)$. Taking any of the fixed
ordered readings is a polynomial of bounded degree in
$D_b$ with bounded coefficients. At $D_b=c_b^{-1}1$
it is $c_b^{-r/2} I_{J,{\rm contact}}$, by the physical
noise contraction $-c_b C^{-1}$. On the good set use
(2) and the polynomial bounds on $\|D_b\|\le2$ and
$c_b^{-1}\le3$ for $b\ge3$. On its complement within
(1) use boundedness and (2) with $B>\delta$. The vacuum
polynomial gives the second line, then the first follows
by subtraction. All original coefficients vanish on
$T_b=0$ by the terminal criterion.

In particular if $\liminf_N\mathbb P_{\rm top}(\mathcal E_N)
\ge p>0$ then
$$
           \limsup_N Z_T/Z_0\le 2^{-r/2}/p .                        \tag{6}
$$
If the probability tends to one then $Z_T/Z_0\to 2^{-r/2}$
and the absolute noncontact errors in vacuum units tend to
zero. For the upper bound on the vacuum contribution of
the discarded set use $p_0/T_b\le2^{r/2}$. The conclusion
in (6) would give the fixed-resolution scalar criterion.
The earlier [algebraic obstruction §2](overlap_terminal_schur_anticoncentration_dec20.md)
to relying on the trace alone is respected: (2) uses (1)
on actual tree runs and an integral argument on the gauge
group. We have not proved a uniform positive probability
for (1). The unrestricted C14 and C18 estimates, the
coupled trajectory and interacting limits remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

