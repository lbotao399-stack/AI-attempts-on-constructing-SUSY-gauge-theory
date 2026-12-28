# Two spatial layers and the singular values left after a finite projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a9d699ba5990393a0472c17ef89e2cf9afce93ad**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Births (1)–(2)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Decay (1)–(3)](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Trace (1)–(3)](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Regulator §1](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.

## 1. A four-factor estimate

Use a fixed physical period $d$, $a=a_N$, the charged mass unit
$q=q_N$ of Births, and
$$
       \alpha=q/a\asymp (1+N)^{-1},\qquad
       V=D^{-1},\qquad K=V-1,\qquad R=q K .
$$
We omit the factor $\mathrm i$ of the Hermitian convention for $R$.
This leaves the singular values unchanged and keeps the two-by-two
partner blocks in quaternionic form. Use the original probability
$\mathbb P_0=p_0\,d\mu/\mathcal Z$, including the conditional history.
All inverses in this note are on $p_0>0$. In the application in §3
the term being estimated is zero on the other strata by saturation.

Let $P,Q$ be coordinate projections on two position sets at physical
torus maximum distance at least $\Delta>0$. Either can include a
restriction to a fixed chirality or a selection of spin and color
coordinates. Use deterministic position envelopes in defining the
distance. Two full layers $I,J$ of intervening sites can be fixed as
in §2, with each of $P,I,J,Q$ at positive distance from each other.
Write
$$
     T=PRQ,\quad A=PRI,\quad B=IRJ,\quad C=JRQ,
     \qquad e_m(U)=\sum_{i>m}s_i(U)^2 ,
$$
where $s_i$ are the singular values in decreasing order with zeros
appended. Thus $e_0(U)=\|U\|_2^2$ with the Hilbert–Schmidt norm.
By Trace §2 the expectation of $e_0$ for each of the four matrices is
bounded by $C_{d,\Delta}$. Use $\|\cdot\|_1$ for the trace norm.

**Proposition 1.** For any measurable event $G$ on the whole draw
and any four nonnegative integers $m_U$, with $m=\sum_U m_U$,
$$
 \boxed{\begin{aligned}
 \alpha\,\mathbb E_0[{\bf1}_G\|T\|_1]
   &\le \alpha\sqrt{m}\,
            (\mathbb E_0[{\bf1}_G e_0(T)])^{1/2}\\
   &\quad+C_{d,\Delta}
      \prod_{U=T,A,B,C}
            \big(\mathbb E_0[{\bf1}_G e_{m_U}(U)]\big)^{1/4}
          +C_{d,\Delta}e^{-c_\Delta/a}.
 \end{aligned}}                                                    \tag{1}
$$
Here and below positive exponential rates can decrease. In particular
the four norms can be controlled by **separate first moments**.
There is no moment of a product on the right.

One useful consequence concerns two disjoint tests on one draw.
For each $\eta>0$ suppose there is a finite $m_*$ and events $G_N$
such that
$$
 \limsup_N\left\{
    \mathbb E_0[{\bf1}_{G_N^c} e_{m_*}(T)]
       +\mathbb E_0[{\bf1}_{G_N} e_{m_*}(B)]\right\}\le\eta.         \tag{2}
$$
Then
$$
                 \lim_N\alpha\,\mathbb E_0\|T\|_1=0 .              \tag{3}
$$
Indeed in (1) apply the indicated rank budget only on $T$ off the
event, only on $B$ on the event, take the limit superior at fixed
budget, then send $\eta$ down to zero. The same implication holds
for budgets depending on $N$ with $\alpha^2 m_*\to0$.
The events in (2) need not have probabilities tending to zero.
This avoids an assumption of uniform integrability of the unrestricted
squared inverse. Condition (2) is a sufficient test to be checked.

## 2. Factorization and interpolation

Let $h$ be distance to the envelope of $P$. Put $I,J$ at the
sites where $h/\Delta$ is in $[1/8,3/8]$ and $[5/8,7/8]$
respectively. Let $\phi_1,\phi_2$ be one to the left and zero to
the right of $[3/16,5/16]$ and $[11/16,13/16]$ respectively,
linear on the indicated intervals of $h/\Delta$. For $L_1=I$,
$L_2=J$, put
$$
          [D,\phi_i]=a F_i+H_i,\qquad
          a F_i=L_i[D,\phi_i]L_i .
$$
Decay (3) gives $\|F_i\|\le C_\Delta$ in operator norm. For every
block omitted in forming $F_i$, either the profile difference
vanishes or the distance is at least $\Delta/16$. Thus
$\|H_i\|\le C_\Delta e^{-b/a}$ with $b=b_\Delta>0$ by the
exponential row and column sums of Trace §2. The profile values at
the two ends give
$$
    PVQ=PV[D,\phi_1]VQ,\qquad IVQ=IV[D,\phi_2]VQ.
$$
Every occurrence of $V$ between two different layers equals the
restriction of $K$. Hence
$$
       T=\alpha^{-2} A F_1 B F_2 C + E,\qquad
       \|E\|\le C_\Delta q e^{-b/a}
                          (\|V\|^2+a\|V\|^3).                     \tag{4}
$$
The first error keeps $H_1$ with the original two inverses. Only
in the first main term is the second identity used.

Discard for this estimate the event $\|V\|>e^{b/(8a)}$.
Its probability is at most $C_d(aq)^{-2}e^{-b/(4a)}$ by
Decay (1). The contribution of the **original** left side of
(1) on that event is exponentially small, by
$\|T\|_1\le\sqrt{12}(d/a)^2\|T\|_2$ and Cauchy–Schwarz.
On its complement $\alpha\|E\|_1\le C_{d,\Delta}e^{-c_\Delta/a}$
by (4) and the dimension bound. Thus no third inverse moment is
required.

For $U=A,B,C$ write $U=U_0+U_1$ using its first $m_U$ singular
directions and the remainder. Replace the three factors successively
by $U_1$. The discarded three products have total rank at most
$m-m_T$. Set $W=A_1 F_1 B_1 F_2 C_1$. The minimum characterization
of singular values gives
$$
            s_{m+i}(T)\le s_{m_T+i}(T),\qquad
            s_{m+i}(T)\le s_i(\alpha^{-2}W+E)
                          \qquad(i\ge1).
$$
In particular, writing $x=e_{m_T}(T)^{1/2}$ and
$y=\prod_{U=A,B,C}e_{m_U}(U)^{1/2}$, for every integer $k\ge1$
$$
    \sum_{i>m}s_i(T)
       \le \sqrt{k}\,x + C_\Delta\,\alpha^{-2}y/\sqrt{k}
                            +\|E\|_1 .                            \tag{5}
$$
For the second term, intersect the subspace of codimension at
most $j-1$ where $C_1$ has norm at most $s_j(C_1)$ with the
inverse images under $F_2 C_1$ and $F_1 B_1 F_2 C_1$ of the
corresponding two subspaces for $B_1,A_1$. The codimension is
at most $3(j-1)$. Thus $s_{3j-2}(W)\le C_\Delta y j^{-3/2}$.
Summing gives the trace error of the best rank-$k$ truncation.
The trace error for $\alpha^{-2}W+E$ is bounded using that same
truncation scaled by $\alpha^{-2}$. This last bound holds also at
$k=0$ with $1$ in place of $1/\sqrt{k}$.

If $x=0$ the tail is zero. If $y\le\alpha^2 x$, take $k=0$
in this latter bound. Otherwise take
$k=\lceil y/(\alpha^2 x)\rceil$ in (5). In both cases
$$
      \alpha\sum_{i>m}s_i(T)
          \le C_\Delta\sqrt{xy}+\alpha\|E\|_1 .
$$
The first $m$ values cost at most $\alpha\sqrt m\|T\|_2$.
Integrate and apply Hölder with exponent four on $G$ to obtain (1).
The argument includes empty subspaces and arbitrary degeneracies.

## 3. Physical consequence of the test

If (2) holds for the full separated position rectangles, then in
Trace (1) the weighted variation tends to **zero**. Indeed Trace (3)
bounds it by $C_\epsilon\alpha\|PRQ\|_1$ on the deterministic
envelopes there. One can also use a fixed finite sum over chirality
restrictions of $P,Q$. The two contraction orders, the signs and
the shared history are unchanged. At zero vacuum weight any surviving
quartet is entirely in the kernel, which has zero height weight.

In particular for each $b>0$ the absolute contribution with a
height $c/a\ge b$ on one line and the other line uncut would tend
to zero even for measurable phases, with $\epsilon,\Delta$ fixed.
This assertion concerns the charged probes of Births, and requires
(2) or another proof of (3). It makes no inference on an unresolved
two-retained-row contraction from the trace estimate alone.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
