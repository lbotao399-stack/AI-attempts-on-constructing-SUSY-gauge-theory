# Boundary transmission and the contribution of short reflected intervals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the law and count (1)](overlap_folded_count_dec24.md)
with original input **7ef0ee900968475625861842939283c2f11bac5a**.
All intervals below are actual restrictions of the sampled field.
In particular their probability is always $\mathbb P_m$.

## 1. The two end factors

Use the two blocks $K_I,F_I$ of the reflected Wilson sign and
the integrated row $T_I$ of [the boundary square (2)](overlap_cut_observation_dec19.md).
At test mass $0\le z\le1$, independent of the sea mass $m$,
put
$$
 \begin{aligned}
 T&=\sqrt{1-z}\,T_I,\quad
 b=b_{I,z}=(1+z)\Gamma+(1-z)K_I+\mathrm i TT^\dagger,\quad
 W_{I,z}=T^\dagger b^{-1}T,\\
 \mathcal B&=\begin{pmatrix}0&b\\ b^\dagger&0\end{pmatrix},\qquad
 \mathcal T=\operatorname{diag}(T,T).
 \end{aligned}
$$
The [finite-slice argument §§3–4](overlap_cut_observation_dec19.md)
gives invertibility almost surely at zero. It uses a nonzero
spatial covariant Laplacian gap on each slice, which holds
almost surely under product Haar and therefore under every
$\mathbb P_m$. Positive $z$ gives singular values at least $2z$.
The imaginary part of $b$ gives
$$
 W_{I,z}-W_{I,z}^\dagger=-2\mathrm i W_{I,z}^\dagger W_{I,z},
 \qquad \|W_{I,z}\|\le1,\qquad
 \|\mathcal T^\dagger u\|^2\le\|u\|\|\mathcal B u\|.
$$
For the norm bound, $1-2\mathrm i W_{I,z}$ is an isometry.
The last estimate follows by taking the imaginary parts for
$b^\dagger$ on the first component and $b$ on the second,
then Cauchy–Schwarz. Write $\|\cdot\|_1$ for trace norm.

For $k=|I|$, $2\le k\le N$ and $0<v\le1$,
$$
 \boxed{\displaystyle
 \mathbb E_m\|\mathbf1_{[-v,v]}(\mathcal B)\mathcal T\|_{\rm HS}^2
       \le C A\min(1,kv)(v^4+\rho^4).}                              \tag{1}
$$
The factor $kv$ follows by summing the preceding estimate in
an eigenbasis and applying the folded count. To get the other
bound, take $l=\min(k,\lceil C_0/v\rceil)$ with large fixed
$C_0$. For $l=k$ use $kv\le C_0+1$. For $l<k$ apply the
[odd sine polynomial and localization (3)](overlap_terminal_bands_dec20.md)
at the left and right ends separately. Its fourth power
$p_v(x)$ is bounded below by a positive constant on $|x|\le v$
and above by $C(1+|x|/v)^{-4}$ on $|x|\le2$. The squared
Hilbert–Schmidt error at each end is at most $C A e^{-2cl}$.
This comparison uses the original short double of length $2l$,
with the temporal sign restored at its crossing. Its hypotheses
are the same Wilson gap and row, $l\ge C_0/v$ and $l<k$.
The estimate on the short interval through $v$ costs at most
$C A lv(v^4+\rho^4)$. On the band from $2^{j-1}v$ to $2^jv$
the squared polynomial and the end weight give at most
$$
           C A\,2^{-8j} l\,2^j v\big((2^jv)^4+\rho^4\big)
$$
by the same short count. Both geometric series converge,
$lv\le C_0+1$ and $e^{-2cl}\le C v^4$. This proves (1).

For $\rho\le\tau\le1$ let
$f_\tau(x)=x/(x^2+\tau^2)+\tau^2 x/(x^2+\tau^2)^2$.
The following decomposition works even when $k\rho$ is large,
$$
 \boxed{\begin{aligned}
 \mathcal T^\dagger(\mathcal B^{-1}-f_\tau(\mathcal B))\mathcal T
       &=R+S,\\
 \mathbb E_m\operatorname{rank} R&\le C A k\rho^4,\qquad
                     \mathbb E_m\|S\|_1\le C A\tau^3 .
 \end{aligned}}                                                     \tag{2}
$$
Assign the entire subspace $|x|\le\rho$ to $R$. The multiplier
on the rest equals $\tau^4/[x(x^2+\tau^2)^2]$. On a doubling
band $v<|x|\le2v$ starting at $\rho$, $2v\le1$, its sandwiched
trace norm costs in expectation at most
$C A\min(v^3,\tau^4/v)$ by (1) on both factors. Sum below and
above $\tau$ separately. The final band through two costs
$C A\tau^4$ by $\|\mathcal T\|_{\rm HS}^2\le CA$ from the
boundary resolvent integral and the doubled gap. This proves
(2) without a small inverse assumption on any discarded mode.

## 2. From one end to the other

Let $P_1,P_2$ be the two distinct end selectors in either
order in the spectral space. For a finite-rank matrix $B$
write $n_h(B)=\sum_{j\ {\rm singular\ slots}}
\min(1,e^h\sigma_j(B))$ as in [the prescribed half](overlap_length_boundary_dec22.md).
Take $0<\tau\le1$, $\tau\ge\rho$ and $k\tau\ge C_0\ell$.
For a sufficiently small fixed $c>0$ we have
$$
 \boxed{\displaystyle
 \mathbb E_m\,n_{c k\tau}(P_1 W_{I,z}P_2)
                         \le C A(\tau^3+k\rho^4).}                 \tag{3}
$$
Here $C_0$ can be chosen independently of $k,m,z$. We include
the power of $k$ because it matters when the strip is long.

Use the conjugation $S$ on both copies by $e^{-c_0\tau j}$
at depth $j$ from the first end, $h_0=c_0\tau(k-1)$.
Put $B=S\mathcal B S^{-1}$ and
$f(x)=\tau^6/(x^2+\tau^2)^3$. By
[conjugation (5)](overlap_frequency_transmission_dec20.md)
and [the rational inverse (3)–(5)](overlap_transmitted_volume_dec22.md),
$\|B-\mathcal B\|\le\tau/2$ after choosing $c_0$ small,
$\|f(B)\|_1\le C\operatorname{Tr} f(\mathcal B)$ and
$\|(1-f(B))B^{-1}\|\le C/\tau$. These use only the two
resolvents at $\pm\mathrm i\tau$, the uniform Wilson gap and
the two end weights. In the $b^{-1}$ block the left and
right end factors after conjugation have product of norms
at most $Ce^{-h_0}$.

Let $E$ be the spectral projection through $\rho$ in absolute
value, of rank $r$. For $G=1-f(B)+SES^{-1}$,
$$
 \begin{aligned}
 -\log|\det G|&\le
 \sum_{\substack{x\in\operatorname{spec}\mathcal B,\ |x|>\rho\\
                         {\rm eigenvalue\ slots}}}-\log(1-f(x)),\\
 \sum_{j\ {\rm singular\ slots}}\log^+\sigma_j(G)
       &\le C(1+h_0)r+C\operatorname{Tr}f(\mathcal B).
 \end{aligned}
$$
The first estimate uses similarity and $2-f(x)\ge1$ on $E$.
For the second pay $C(1+h_0)$ on the first $r$ slots, then
interlace with $1-f(B)$ and use its trace perturbation.
The folded count gives $\mathbb E_m r\le CAk\rho^4$.
The trace of $f$ costs $CAk\tau^4$ in expectation by summing
the sixth-power tail on doubling bands. The log sum above
$\tau$ has the same bound since $f\le1/8$ there. On the
band from $2^{-j-1}\tau$ to $2^{-j}\tau$ with upper endpoint
above $\rho$, the cost is at most $C(1+j)Ak\,2^{-4j}\tau^4$
by $1-f(x)\ge x^2/(x^2+\tau^2)$ and the folded count.

Consequently the expected number of singular values of
$G^{-1}$ above $e^{h_0/4}$ is bounded by
$CA(k\rho^4+k\tau^4/h_0)$. In
$$
 B^{-1}=G^{-1}(1-f(B))B^{-1}+G^{-1}SES^{-1}B^{-1}
$$
discard these directions in the first term and the entire
rank-$r$ second term. Compress to the transmission with its
two end factors. The remaining norm is at most
$C\tau^{-1}e^{-3h_0/4}$. Its rank is at most $24Ak$.
For $c k\tau\le h_0/4$, its contribution to $n_{c k\tau}$
is at most $C A k\tau^{-1}e^{-h_0/2}\le C A\tau^3$.
Indeed $k\tau\ge C_0\ell$ and $\tau\ge\rho$ absorb the five
inverse powers of $\tau$ after writing $k=(k\tau)/\tau$.
Singular interlacing adds the discarded ranks once. This
proves (3).

## 3. Both ends after a further join

Take $d=\lceil\beta^{7/10}\rceil$, $\tau=\beta^{-69/100}$
and $2d+2\le k\le\beta^{77/100}$. For $W^{(d)}_{I,z}$ use
the two exterior compressions from the length-$d$ intervals,
in direct sum. For a sufficiently small constant $c>0$,
$$
 \boxed{\displaystyle
 \mathbb E_m n_{c\beta^{1/100}}(W_{I,z}-W^{(d)}_{I,z})
       \le C A\left(\beta^{-207/100}
                   +\ell^{20+K}\beta^{-203/100}\right).}             \tag{4}
$$
Split into both ends and the middle, setting the interior
crossing links to identity by endpoint rotations. The common
spin and gauge frame changes preserve singular values.
For the direct sums $\mathcal W,\mathcal T_0$ of the three
responses and their scaled rows let $U$ extract the outer
ends and $P$ select the interior ends. By
[the interior multiplier (4)](overlap_frequency_ends_dec20.md)
and [the ordered inverse update (5)](overlap_length_boundary_dec22.md),
$$
 \begin{aligned}
 R&=U+B_1P,\qquad \|B_1\|\le Ce^{-c'd},\quad L_1=PL_1P,
                                                 \quad\|L_1\|\le C,\\
 G&=1+L_1 P\mathcal W P,\qquad
 G^{-1}=1-L_1P\mathcal T_0^\dagger b_{I,z}^{-1}\mathcal T_0P,\\
 W_{I,z}-W^{(d)}_{I,z}
   &=R\mathcal W R^\dagger-U\mathcal W U^\dagger
       -R\mathcal W P G^{-1}L_1 P\mathcal W R^\dagger .
 \end{aligned}
$$
In the second line the inverse on the joined interval is
crucial. Split it through singular value $\rho$ of $b_{I,z}$.
The inverse of $G$ is thus a matrix bounded by $1+C/\rho$
plus one of expected rank at most $C A k\rho^4$ by (1)
of the folded count and $\|\mathcal T_0\|\le1$.
Only the two short transmissions occur in $U\mathcal W P$.
Use (3) at length $d$ to leave norm at most $C e^{-c''d\tau}$
with expected rank removed at most $C A(\tau^3+d\rho^4)$.
Apply the replacements successively to the product in the
last line so ranks add. The first difference has norm at
most $Ce^{-c'd}$ by contractivity. The retained terms have
total rank at most $C A k$, so their contribution to
$n_{c\beta^{1/100}}$ is bounded by
$CAk(1+\rho^{-1})e^{-c''d\tau/2}$ for small enough $c$.
This proves (4) since $d\tau\ge\beta^{1/100}$.

For an interval of order $\beta/\ell$ the same proof costs
$CA k\rho^4$ at the joined inverse. This can exceed $A/\beta^2$.
Equation (4) gives no such estimate on a whole thermal half
and does not yet bound the ordinary surplus at physical mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
