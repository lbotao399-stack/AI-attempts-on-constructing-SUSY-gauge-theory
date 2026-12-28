# Two individually projected positions of one chirality at arbitrary degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Signed (1)–(7)](critical_signed_dec28.md)
  **7336348d8b9a35695529a643f3b3550a970b9b70**.
* [Gram (1)–(2)](critical_gram_dec28.md)
  **e58bb32d7972ed6831fc812a894e91a902fc9d41**.
* [Defect §1](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Edges (1)–(5)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Cartan §§2–3](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-actual-all-AP-flat-Cartan-multislot-ultrasoft-saturation-obstruction-dec28.md)
  **d34c16ef7a10addb145d07923792d4e67bc3c9cf**.

## 1. Two named slots, with the remaining word uncut

Use Signed and Gram on the fixed plateau of Defect. Let $u,v$
be bounded output combinations on $B$ of one common chirality,
with the corresponding $T$ rows $u_t,v_t$. For $c,d\ge0$ write
$$
   Z_{cd}(u,v)=\mathcal W_s(uE_c,vE_d).
$$
Here $d$ in a subscript denotes a singular value. The two positions
are ordered individually. Their values may coincide and every
other output slot stays unprojected. Bounds are on the full ket,
so they also hold after evaluating any fixed remaining word of
bounded output coefficient cost, paying the product of those costs.
For $b>0$ with $q/b\le P_N$ put $\mathcal H_b=\{(c,d)\in(0,1]^2:
\max(c,d)\ge b\}$, where both values must be positive.

We claim
$$
 \begin{aligned}
 \left[\sum_{c,d>0}\|Z_{cd}(u,v)\|\right]&\le P_N,\\
 \left[\sum_{\mathcal H_b}
       \|Z_{cd}(u,v)-Z_{cd}(u_t,v_t)\|\right]&\le\epsilon_N,\\
 \left[\sum_{\mathcal H_b}\|Z_{cd}(u,v)\|\right]&\le C x^\eta .
 \end{aligned}                                                       \tag{1}
$$
Gram (2) proves the first estimate and bounds the integral of the
comparison term over **all** positive heights by $C x^\eta$.
For the difference telescope the two rows and split according to
which endpoint is at least $b$, allowing overlap in the bounds.
Consider $c\ge b$ and $d>0$.

* If $u$ is replaced by a discrepancy row $f$, the expansion at
  $c$ has no contraction with the other projected endpoint by
  chirality. In each component only contractions against an
  output row $l$ of $B$ remain. In norm the sum is therefore
  bounded by a fixed multiple of sums of
  $$
    \left(\sum_{c\ge b}|A_c(f,l)|\right)
        \left(\sum_{d>0}\|\mathcal W_s(wE_d)\|\right),
  $$
  with $w=v$ or $v_t$. By Signed (3) the second parenthesis is
  bounded by $\sqrt q P_N E$. Signed (6) gives a rapid original
  integral of this product, since the first parenthesis has the
  high weight. This is the step that keeps the two bounds on
  the **same** draw.
* If the discrepancy row is at the other position, expand the
  high endpoint again. Now each contraction sum costs at most
  $P_N$ pointwise by $q/b\le P_N$ and the row lengths. The
  remaining projected discrepancy ket costs a rapid integral by
  Signed (4), even with the entire remaining output retained.

Interchanging the positions gives the same result on $d\ge b$.
This proves (1). The proof also gives rapid variation on
$\mathcal H_b$ when one endpoint is a chiral elementary ordinary
measured row satisfying Signed (4), (6) and the same row length
bound, with the other endpoint an actual retained row. This last
statement concerns positive heights only.

## 2. A physical weight on the larger height

Let $v_a(y)=\min(1,y/a)$ as in Signed §3. Then
$$
 \left[\sum_{c,d>0} v_a(\max(c,d))\|Z_{cd}(u,v)\|\right]
                                \le C x^{-1+3\eta/2}.               \tag{2}
$$
Use $v_a(c)+v_a(d)$ as an upper bound. For the first weight,
expand at $c$. Again only unprojected output rows $l$ can be
partners. Replace the two ends in each $A_c(u,l)$ by their
comparison rows. Each error sum against the unrestricted second
slot has rapid integral by exactly Signed (3), (6) as in §1 with
weight $v_a(c)$. This estimate applies at arbitrarily small
positive $c$. The main contraction sum costs $C x^\eta q/a$
pointwise. The whole remaining second-slot sum has integral at
most $C x^{\eta/2}$ by Signed (5), with the original output row
still used there. This gives (2) since $q/a\le C/x$.
The second weight uses the reverse order.

For mixed cases with just one height zero use
$$
 Z_{c0}(u,v)=\mathcal W_s(u E_c,v)
                  -\sum_{d>0} Z_{cd}(u,v),\qquad c>0,               \tag{3}
$$
and the symmetric relation with the original order. Here the
first summand is obtained from $\mathcal W_s(uE_c)$ by contraction
in the output index with the bounded coefficient vector of $v$,
so its norm costs the norm of that vector. This is exactly why
we take the other endpoint to be an **actual** retained row here.

Signed (5), (7) bound the single term for the unweighted and
weighted estimates. For $c\ge b$ the remaining sum in (3) is
already in $\mathcal H_b$. Thus the last bound of (1) extends
to all nonnegative heights with $\max(c,d)\ge b$, and (2)
extends to all nonnegative heights. The $(0,0)$ term has zero
weight in (2). To include it in an unweighted polynomial bound,
subtract every other pair from $\mathcal W_s(u,v)$. Its integrated
norm is bounded by $C[\Lambda]$ since both are actual output
combinations. We obtain
$$
 \begin{aligned}
 \left[\sum_{c,d\ge0}\|Z_{cd}(u,v)\|\right]&\le P_N,\\
 \left[\sum_{\substack{c,d\ge0\\\max(c,d)\ge b}}\|Z_{cd}(u,v)\|\right]
     &\le C x^\eta,\\
 \left[\sum_{c,d\ge0}v_a(\max(c,d))\|Z_{cd}(u,v)\|\right]
     &\le C x^{-1+3\eta/2}.                                        \tag{4}
 \end{aligned}
$$
The polynomial in the first line is independent of $b$. For
$b=q x^{-L}$ the constants and onset in the second line may
depend on the chosen finite $L$.

## 3. Very small positive heights

Use any $0<\alpha\le1$. Fix $L>0$ and $b=q x^{-L}$. On
$\max(c,d)\ge b$ interpolate the last two lines of (4) by
Hölder against the positive sum-integral of the norms. On the
complement use $v_a(\max(c,d))^\alpha\le C x^{-\alpha(L+1)}$
and the first line. This proves
$$
  \left[\sum_{c,d\ge0}v_a(\max(c,d))^\alpha
                      \|Z_{cd}(u,v)\|\right]
  \le C_L x^{-\alpha+(1+\alpha/2)\eta}
                           +C P_N x^{-\alpha(L+1)} .               \tag{5}
$$
On each fixed plateau take $\alpha=1/J$ and choose $L$ **after**
the degree of the polynomial in the first line of (4) is fixed,
large enough to make the last exponent including that polynomial
less than $-1$. This is possible before choosing the candidate
$N$. The first exponent is strictly negative since $\eta=1/(4J)$.
Consequently both terms can be made as small as required there.

This uses the physical smallness of a Hölder weight near the
origin. It supplies no claim that the unweighted variation below
$b$ is small. In particular the argument never pays two independent
small-height gains on a repeated singular line.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
