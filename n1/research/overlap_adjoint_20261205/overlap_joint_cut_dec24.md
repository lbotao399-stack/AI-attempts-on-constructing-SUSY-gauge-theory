# Two fixed buffers with an error charged only at the cuts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18 and C14.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [pressure (1)–(2)](overlap_joint_pressure_dec24.md)
at **e9437d112807ce24f2600b168ab4e67843bbccf8**.
Here $e^{-B\beta}\le m\le e^{-b_0\beta}$,
$t=m/\sqrt{1-m^2}$ and $s^{-1}=h_*$ is the largest
dyadic integer at most $\beta^{19/25}$. Keep arbitrary
$i\ge j$. A norm without subscript is the operator norm,
and $\|\cdot\|_1$ is the trace norm.

## 1. A square with exact exterior dependence

Use the two axial intervals $E_1,E_2$ separated on each
side by one buffer of length
$d=\lceil C_1\beta/s\rceil$. Denote the union of the
buffers by $I$. Both intervals have at least $d$ slices.
As in [two buffers §1](overlap_thermal_probe_bridge_dec24.md)
let $X_1,X_2$ be sets of links with endpoints inside
the corresponding intervals at distance at least $d/4$
from $I$. The remaining variables are $W$. Every plaquette
misses at least one of the sets. At fixed $W$ the pure
conditional is a product and supports the Wilson gap on
its product domain up to null sets.

Use $A=\Gamma D$ and write $A_k$ for its Hermitian
term of binomial order $k$, including the constant at
order zero. By [strip §2](overlap_thermal_probe_strip_dec24.md)
each uses paths of length at most $2k+1$ and
$\|A_k\|\le C(97/98)^k$. Let $P_{\nu,k}$ project
onto the sites at distance greater than $2k+1$ from
$E_\nu^c$ inside $E_\nu$, for $\nu=1,2$.
For $l=\lceil C_2\beta\rceil$ take
$$
 \widetilde A=
    \sum_{\substack{0\le k\le l\\\mathrm{binomial\ orders}}} A_k
    +\sum_{\substack{k>l\\\mathrm{binomial\ orders}}}
     \sum_{\substack{\nu\in\{1,2\}\\\mathrm{intervals}}}
           P_{\nu,k} A_k P_{\nu,k},\qquad K=\widetilde A^2+t^2 .
$$
For any fixed $C_3>0$, taking $C_2$ large enough,
$$
 \boxed{\begin{aligned}
 K&\ge t^2,\qquad
 \|K-A^2-t^2\|+N^{-3}\|K-A^2-t^2\|_1
                      \le t^2 e^{-C_3\beta}.
 \end{aligned}}                                                     \tag{1}
$$
Indeed at $k>l$ the two deep projections have zero cross
term by propagation. Their complement has rank at most
$C N^3(d+k+1)$. Subtracting the compression leaves an
operator of rank at most twice this and norm at most
$2\|A_k\|$. Sum the geometric tail and use the bounded
norms of both factors on passing to the square. This
also works when a deep projection is empty. A global
truncation would give $V$ in the trace estimate.

The high terms of $\widetilde A$ on $E_\nu$ use only
links in that interval. Their endpoints have distance
greater than $2l+1$ from $I$. Hence $K_I=IKI$ on $I$
and $K_{E_\nu I}$ depend only on $W$, using just the
two short factors of total range $R=4l+2<d/10$.
There is no $E_1,E_2$ block. Each exterior diagonal
block uses only $(W,X_\nu)$, including those short paths
that leave $E_\nu$. Eliminate $I$, writing the result
in exterior order as
$$
 \begin{pmatrix} L_1(X_1)&F\\F^\dagger& L_2(X_2)\end{pmatrix}
 \ge t^2,\qquad
 F=-K_{E_1 I} K_I^{-1} K_{I E_2}.
$$
The notation suppresses the common $W$. The lower bound
follows by minimizing over $I$.

## 2. Transmission and logarithms

Set $\eta=\beta^{-56/25}$ and take $C_3$ large and fixed.
For a matrix $F_0$ determined by $W$,
$$
 \boxed{\begin{aligned}
 \|F-F_0\|+N^{-3}\|F-F_0\|_1&\le t^2e^{-C_3\beta},\\
 \mathbb E_m\operatorname{rank}F_0&\le C N^3\eta .
 \end{aligned}}                                                     \tag{2}
$$
In fact $\widetilde A$ retains uniform exponential kernel
bounds. The row and column sums of terms of range $2k+1$
cost at most $C(1+k)^4(97/98)^k$. Consequently for a
real one-Lipschitz site function $\varphi$ and
$S=e^{cs\varphi}$,
$\|S\widetilde A S^{-1}-\widetilde A\|\le Ccs$ at small
fixed $c$. Apply [both inverse splits (3)](overlap_thermal_probe_log_dec24.md)
to $K_I$ with $\omega=s$, using its own Hermitian square
in the quadratic form estimate. The split at $h=\beta$
for $S K_I^{-1} S^{-1}$ has small part of norm at most
$C s^{-2}e^\beta$ and remaining rank at most
$C\operatorname{Tr}\Phi(K_I)/\beta$. For the $\Phi$ of
pressure (2), $|\Phi'(y)|\le3/y$. By ordered eigenvalues,
(1) and pressure (2),
$$
 \mathbb E_m\operatorname{Tr}\Phi(K_I)
 \le C N^3 d\left(\beta^{-3-2\epsilon}+e^{-C_3\beta}\right).
$$
Use $\varphi$ equal to the distance from the ends of $I$
within $R$ of $E_2$. On the support at the other ends
it is at least $d-2R-2$, including across the two buffers.
Undo the weights on the exterior factors. The error in
$F$ has norm at most
$$
 C s^{-2}\exp(\beta-cs(d-2R-2))\le t^2 e^{-2 C_3\beta}
$$
after choosing $C_1$ sufficiently large. The constants
can be chosen in the order $C_3,C_2,C_1$, and then $\beta$
large. Take the singular truncation of $F$ strictly above
$t^2 e^{-2C_3\beta}$ for $F_0$. Its rank is bounded by
the exceptional rank, and $F$ has rank at most $24 N^3 d$.
Thus the trace error has the bound in (2). In expectation
use $d/\beta\le C\beta^{19/25}$ and $19/25-3=-56/25$.

## 3. The original conditional law

With $I_m$ denoting mutual information under $\mathbb P_m$,
averaged over the conditioning variables,
$$
                 \boxed{I_m(X_1:X_2\mid W)\le C N^3\eta .}          \tag{3}
$$
The exact identity is
$p_m=(1-m^2)^{3V}\det(A^2+t^2)^{1/4}$.
Replacing the square by $K$ and then replacing $F,F^\dagger$
by $F_0,F_0^\dagger$ costs $C N^3 e^{-C_3\beta}$ in
absolute log determinant by (1) and (2). Integrate the
logarithmic derivative on each line segment, using
$t^2(1-e^{-C_3\beta})$ as the lower bound. The normalized
density ratio incurs the same order of log error with twice
the constant. It need not be close to one.

The eliminated determinant depends only on $W$. Factor
$F_0=P Q^\dagger$ with $r=\operatorname{rank}F_0$ columns.
The remaining determinant equals
$$
 \det L_1\det L_2
 \det[1_r-(P^\dagger L_1^{-1}P)(Q^\dagger L_2^{-1}Q)] .
$$
The principal minors and Cauchy–Binet give at most
$\binom{2r}{r}\le4^r$ separated terms. By the row-basis
argument in [two buffers §3](overlap_thermal_probe_bridge_dec24.md)
the normalized fourth root is bounded by $2^{1/4}4^r$
times a product probability density. At rank zero the
density itself is a product. Compare the true conditional
to this product, using the log error above. Its divergence
bounds the conditional mutual information from above.
Average and use (2) to obtain (3). The rank is used before
the fourth root.

The off-diagonal block of $(A^2+t^2)^{-1}t^2=B_t$ between
$E_1,E_2$ also differs by at most $C e^{-C_3\beta}$ in norm
from a matrix of norm at most two and expected rank at
most $C N^3\eta$. Use the same replacement and the inverse
identity twice, then the inverse block
$$
        -t^2 L_1^{-1}F_0
                (L_2-F_0^\dagger L_1^{-1}F_0)^{-1}.
$$
The error in trace norm is at most $C N^3e^{-C_3\beta}$
by the same inverse products. These bounds have no factor
depending on either exterior length.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
