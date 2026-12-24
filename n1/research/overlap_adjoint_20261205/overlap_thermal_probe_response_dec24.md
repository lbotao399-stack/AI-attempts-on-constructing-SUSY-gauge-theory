# A summable change of the physical spectral matrix

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the compression and both inverse splits (1)–(3)](overlap_thermal_probe_log_dec24.md)
through **3f37583760bb4980c58e18a24aea07d51c059c5c**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$, $t=m/\sqrt{1-m^2}$,
$\omega=\beta^{-7/16}$, $\ell=1+\log\beta$ and $T=t(A-\mathrm i t)^{-1}$.
Both fields have the same original marginal $\mathbb P_m$.
They agree except on bonds incident to an axial slab of at most
$\lceil\beta/\omega\rceil$ slices. Arbitrary dependence is allowed.

For $Y= T,\operatorname{Re} T,\operatorname{Im} T=B_t$,
$mD_m^{-1}$ or their adjoints, put $Y'=Y(U')$, $Y=Y(U)$.
Then
$$
  \boxed{\displaystyle
    \mathbb E\|Y'-Y\|_{\rm HS}^2
          \le C N^3 \ell^{53}\beta^{-21/16}.}                        \tag{1}
$$
This uses no volume divisor in the Hilbert–Schmidt norm.
All zeros of $D$ are retained. Constants may depend on
$B,b_0$ and the bounds on $\beta/\log N$.

## 1. A thin slab in the full inverse

Enlarge the slab by $d=\lceil C_1\beta/\omega\rceil$ slices
on each side to get $J$, then by $d$ again on each side to
get $I$. The two sets also denote the site projections.
They are eventually shorter than half a circle. For the
original $A$ the compression $M=I(A^2+t^2)I$ satisfies
$$
                 M I T=t I(A+\mathrm i t)-I A^2(1-I)T.
$$
Use the unweighted split (3) on the first source, with
$h=b_0\beta/8$. Since $\|A\|\le1$, the part retained on
$J$ has norm at most $C\omega^{-2}e^h t$.

For the second source set $\varphi(x)=\operatorname{dist}(x,I^c)$
and $S=e^{c\omega\varphi}$ as in the weighted split.
The exponential kernel bound gives $\|S A^2 S^{-1}\|\le C$.
Also $S=1$ off $I$ and $\|J S^{-1}\|\le e^{-c\omega d}$.
Write the term on $J$ as
$$
             J S^{-1} M_S^{-1} I (S A^2 S^{-1})(1-I)T .
$$
Use (3) and $\|T\|\le1$. Taking $c C_1>B+1$, the retained
norm is at most $C\omega^{-2}e^h e^{-c\omega d}
\le C\omega^{-2}e^h t$. Thus for a field-dependent integer
$r$ and singular values listed in decreasing order,
$$
 \begin{aligned}
 r&\le C\operatorname{Tr}\Phi(M)/\beta,&
 \mathbb E_m r&\le C N^3(d/\beta)\ell^{53}\beta^{-7/4}
                    \le C' N^3\ell^{53}\beta^{-21/16},\\
 \sigma_{r+1}(JT)&\le C\omega^{-2}e^h t,&
 \sigma_{r+1}(JT^\dagger)&\le C\omega^{-2}e^h t.                   \tag{2}
 \end{aligned}
$$
The sign reversal of $\mathrm i t$ does not change the
compression. The same estimates apply at $U'$ with $r'$.

## 2. The cost of moving all the links in the slab

By [strip (4)](overlap_thermal_probe_strip_dec24.md) and the
same sign polynomial, $\|A'-A-J(A'-A)J\|\le C e^{-c'd}$.
The resolvent identity gives
$$
 T'-T=-T'J(A'-A)JT/t+E,\qquad\|E\|\le C e^{-c'd}/t .
$$
In the displayed product keep only the two small factors
from (2) and its primed adjoint. The rank cost is at most
$r+r'$ by telescoping. The retained product has rank at
most $12|\mathrm{sites}(J)|$ and norm at most
$C\omega^{-4} e^{2h} t$. Bound the actual difference by
two on the exceptional singular directions, then use
the small norm of the product plus $\|E\|$, and beyond
its rank just $\|E\|$. Equivalently use the best rank
approximation in squared Hilbert–Schmidt norm after its
first $r+r'$ directions. This gives
$$
 \|T'-T\|_{\rm HS}^2\le
     4(r+r')+C N^3d\,\omega^{-8} e^{4h}t^2
                          +C V e^{-2c'd}/t^2 .
$$
Here $e^{4h}t^2\le 2 e^{-3 b_0\beta/2}$ eventually and
$\log(N/t^2)\le C\beta=o(d)$. Take expectations to prove
(1) for $T$. Use the Hermitian parts and [passage (5)](overlap_thermal_probe_passage_dec24.md)
for the other choices.

For the conditional Gaussian experiment of passage §1
this bounds the additional information, per transverse
line, by $C\ell^{53}\beta^{-21/16}$. Its sum over at most
$C\beta$ levels tends to zero. This statement about the
information alone does not sum its square roots. The gauge
density in that experiment also has a separate cost.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
