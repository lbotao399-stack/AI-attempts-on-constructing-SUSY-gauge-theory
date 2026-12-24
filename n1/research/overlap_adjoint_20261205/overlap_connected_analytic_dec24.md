# Uniform alternating tensors with gauge-source derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap B08.5, C14.2 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the joint terminal chain (1)–(4)](overlap_connected_chain_dec24.md)
at **deafee1acdee920847dce766790c5781f28ecf2d**.
In particular all the retained fields at the chosen levels
are included. The output below concerns the full gauge integral
and its source derivatives in those frames.

## 1. Domain and norm

For $h_0$ the smallest retained width, use
$$
 T=1+(m h_0)^{-1},\qquad
             A_*=\max(1,(ah_0)^{-1/2}),\qquad
                         A_*\sqrt T=o(\ell) .                       \tag{1}
$$
Retain $e^{-B\beta}\le m\le e^{-b_0\beta}$ as there.
For example the whole domain $a/\sqrt\ell\le m\le a$,
$ah_0\ge\ell^{-1/2}$ works since $A_*\sqrt T\le
\ell^{1/4}\sqrt{1+\ell}$. At $ah_0\ge\sigma>0$ it suffices
to take $a/u\le m\le a$ with $u\ge1$, $u=o(\ell^2)$.
These uses of terminal rows (1) need no earlier lower bound
on $ah_0$. Condition (1) gives $h_0^{-1}\le a\ell^2$ and
$T\le\ell^2$ eventually.

For each scalar or vector polynomial $F$ in the full odd
source column $\eta$, write $F_n$ for its alternating tensor
of degree $n$. More explicitly $F_n(v_1,\ldots,v_n)$ is
the coefficient on $n$ ordered odd generators after substituting
their linear combination with the indicated ordinary vectors
into $F$. For $n=0$ take the constant. Write $\|F_n\|$ for
the supremum of the output modulus or counting norm over
deterministic complex input vectors of counting norm at most
one. Use the analytic bound
$$
                  |F|_r=\sum_{\substack{n\ge0\\\mathrm{degrees}}}
                                   \|F_n\|r^n/n! .                  \tag{2}
$$
This estimates the sum of absolute ordered coefficients on
any list of unit directions with product radii of total at
most $r$, since the weights of the $n$-subsets sum to at
most $r^n/n!$. The tensor supremum in (2) is separate at
each degree. A supremum before gauge integration would give
a different norm.

For scalar products and the bilinear pairing of columns
the absolute majorants multiply by the subset expansion.
For an odd vector polynomial $P$ without constant term,
$|F(P)|_r\le |F|_{|P|_r}$. Indeed the $n$th alternating
tensor is evaluated on $n$ ordered nonempty disjoint blocks,
divided by $n!$. For block sizes $l_1,\ldots,l_n$ of total
$d$ there are $d!/\prod_j l_j!$ ordered choices. The original
sign is the shuffle sign. Taking norms and summing proves the
bound. For two such columns $P,P'$ bounded by $s$ in this
norm, telescoping the $n$ slots gives
$$
 |F(P)-F(P')|_r\le |P-P'|_r\,
                      \frac{d}{ds}|F|_s .                         \tag{3}
$$
The formal derivative on the right differentiates the positive
series. For scalar $F$, $|\partial^L F|_r\le (d/dr)|F|_r$
by testing one additional unit vector, using the Euclidean
norm also for the complex bilinear dual. Each fixed number
of derivatives therefore costs just a constant if the input
bound is used at radius $r+1$, by the binomial formula.
These rules require no dimension factor.

## 2. The actual mixed generating polynomial

Let $b$ be a bounded complex measurable function of the full
gauge field with $|\operatorname{Re} b|\le M$ and
$|\operatorname{Im} b|\le \alpha<\pi/2$. Set
$$
 \begin{aligned}
 H_b(\eta)&=\frac{\mathbb E_m e^b
                 \exp(\eta^TK\eta/2)}{\mathbb E_m e^b},
 & W_b&=\log H_b,\qquad W_*(\eta)=\eta^T S C^{-1}\eta/2 .
 \end{aligned}
$$
Here $b$ is an insertion in the gauge law, with width still
denoted by $h$. The pure gauge-source dependence is retained
in $Z_m\mathbb E_m e^b$ separately.
The denominator has real part at least $e^{-M}\cos\alpha$,
and $H_b(0)=1$. For each fixed $R>0$,
$$
 \boxed{\displaystyle
 |H_b-e^{W_*}|_{R A_*}
 +|H_b^{-1}-e^{-W_*}|_{R A_*}
 +|W_b-W_*|_{R A_*}\le C_{R,M,\alpha}\beta^{-\epsilon/64}.}          \tag{4}
$$
In particular all orders of the actual higher connected
interactions are controlled. The estimate depends on the
original $Z_m$ through the probability of the same mass.

To prove (4), at fixed links interpolate the skew matrix from
$SC^{-1}$ to $K$. On $2d$ input directions the coefficient
is the Pfaffian of their pulled-back skew matrix. The Pfaffian
on any $2l$ of them has modulus at most $(C T)^l$. In fact
the pullback has the form $V^T K' V$ with input columns of
length at most one and $\|K'\|\le C T$. Orthonormalize the
columns and use the determinant of their triangular change
of basis, of modulus at most one. On the orthonormal frame
square the Pfaffian and use the determinant norm bound. Linear
dependence gives zero. The derivative is a sum of at most
$\binom{2d}2$ terms each with one differentiated pair and a
remaining Pfaffian. By [chain (4)](overlap_connected_chain_dec24.md)
the mean absolute differentiated pair is bounded by
$$
                 D_*=C(h_0^{-1}+\ell^{1/4}\beta^{-\epsilon/32}T^3).
$$
The gauge weight and division cost at most $e^{2M}/\cos\alpha$.
Thus for $r=R A_*$ summing directly gives
$$
 |H_b-e^{W_*}|_r
 \le \frac{e^{2M}}{2\cos\alpha} D_* r^2
            \sum_{\substack{l\ge0\\\mathrm{remaining\ pairs}}}
                      \frac{(C T r^2)^l}{(2l)!}
 \le C_{M,\alpha} D_* r^2 e^{C r\sqrt T}.                           \tag{5}
$$
No term arises at degree zero. Since $\|S\|\le C$, the
same Pfaffian estimate gives $|e^{\pm W_*}|_r\le e^{C r}$.
With $Y=e^{-W_*}(H_b-e^{W_*})$ one has $|Y|_r<1/2$
eventually by (1). The reciprocal and logarithm series now
give errors at most $2e^{Cr}|Y|_r$ and $2|Y|_r$, respectively.
All prefactors of $\beta^{-\epsilon/32}$ are bounded eventually
by any fixed positive power of $\beta$ by (1). This proves
(4). It remains true with any fixed number of source derivatives
by §1. Terms from degree $n$ on gain $2^{-n}$ on using $2R$
in the constants.

## 3. Bounded gauge derivatives

The estimates apply throughout any fixed narrower complex
strip. For $q\ge1$ gauge directions $b_i$ of supremum at most
one, center $b$ as above, choose $\delta>0$ so that
$\alpha+\delta<\pi/2$. Apply (4) at
$b+\sum_{i\ \mathrm{directions}} z_i b_i$ on the polydisc
$|z_i|\le\delta/q$. Holomorphy follows by integration of
bounded exponentials, the nonzero denominator and finite
Grassmann operations. Cauchy gives the same bounds on the
joint derivative once in each variable with extra factor
$(q/\delta)^q$ and the enlarged strip constants. Repetition
of directions is allowed. The independent factors $W_*$
and $e^{\pm W_*}$ drop out in these derivatives. The same
argument applies to $\log\mathbb E_m e^b$ with a uniform
constant in place of the small bound, on its principal
branch by the positive real part.

Thus bounded joint gauge observations may include repeated
or subdivided paths on the whole tower, retaining every
common link. A derivative with respect to an individual
coarse link or the bare mass is a different operation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
