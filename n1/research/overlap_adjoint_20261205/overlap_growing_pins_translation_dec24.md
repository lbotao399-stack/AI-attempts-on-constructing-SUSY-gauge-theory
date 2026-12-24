# Moving source tags to the rough sites

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the body (2)](overlap_growing_pins_target_dec24.md) and
[the comparison inverse (2)–(6)](overlap_growing_pins_lift_dec24.md)
through **fa9774676e978fb8b0a2ff7ca39a9a95f9670c45**.

## 1. An undivided identity

At one fixed admitted field translate the fine variable by
$\lambda=\psi+G\eta$. The new source column is
$\eta-A_M G\eta=\Delta G\eta$ and the constant term is
$\eta^T(2G-GA_M G)\eta/2$. Thus
$$
 \boxed{\displaystyle
 \mathcal Z_M(\eta)=
 \exp[\eta^T(G+G\Delta G)\eta/2]\,
                 \mathcal Z_M(\Delta G\eta).}                       \tag{1}
$$
Indeed the two odd cross terms in the original quadratic
are equal and $G^T=-G$. Only $A'=A_M+\Delta$ was inverted.
The remaining integral still has $A_M$ in its exponent.

For an ordered list $J$ of distinct fine slots denote the
corresponding tag coefficient by $[\eta_J]$. If a list $I$
lies over a set $Y$ of sites, then
$$
 \big|[\eta_I]\mathcal Z_M\big|\le 2^{6|Y|}p_{M\cup Y}.               \tag{2}
$$
To verify this first take $m>0$ and insert $P_{Y\setminus M}$
in the precision. Undo it by multiplying by
$\exp[-\lambda^T C P_{Y\setminus M}\lambda/2]$. This has
at most $2^{6|Y|}$ monomials of modulus one. All remaining
slots are over $Y$. For $v$ supported there put
$x=(L_b+P+P_{M\cup Y})^{-1}v$. Then
$$
 \|P_Yx\|^2\le\operatorname{Re}\langle x,v\rangle
                    \le\|P_Yx\|\|v\|.
$$
Hence the compression of the inverse skew matrix to $Y$
is a contraction, since the charge preserves $Y$. A monomial
with repetitions vanishes. Otherwise its normalized integral
is a signed principal Pfaffian minor of this compression,
of modulus at most one. This proves (2), also at $m=0$
by continuity of both undivided sides. In particular the
argument covers $Y\cap M\ne\varnothing$ and $p_{M\cup Y}=0$.

## 2. Coefficients independent of the gauge field

For $n=|J|$ there are nonnegative numbers $h_J(Y)$
independent of $U,P,M,m$ such that
$$
 \begin{aligned}
 |[\eta_J]\mathcal Z_M|
   &\le\sum_{\substack{|Y|\le n\\\text{site sets}}}
       h_J(Y)\,\mathbf1_{\{Y\subset B\}}\,p_{M\cup Y},\\
 h_J(\varnothing)&\le C_2^n,\qquad
 \sum_{Y\ \mathrm{site\ sets}} h_J(Y) A^{|Y|}
           \le(C_2+C_3 A b^{10})^n\quad(A\ge1).
 \end{aligned}                                                       \tag{3}
$$
Here $A$ without a subscript in bounds denotes a positive
number. In (1) select the subset of $J$ sent to the last
factor. The complement produces one principal Pfaffian
bounded by $C_2$ per slot by lift (5). The selected slots
map injectively to output slots by $\Delta G$, using
the expansion of each minor as a signed permutation sum.
For each injection take $Y$ to be the image sites. Keep the
indicator on these sites, bound the entries by lift (6),
and multiply by the cost in (2). Sum the resulting nonnegative
numbers at each $Y$. For the last line of (3), charge
$2^6 A$ per selected slot and now drop injectivity. Each
output sum costs at most $C_1 b^{10}$. Summing the subsets
proves (3) without an additional pairing factorial.

## 3. Two admitted endpoints

Let $\mathcal M$ be any specified set of $k$ fine positive
links. For admitted $U,Z$ agreeing outside $\mathcal M$,
there are nonnegative numbers $h_{\mathcal M}(Y)$ independent
of both fields, $P,M,m$, such that
$$
 \begin{aligned}
 p_M(U)&\le\sum_{Y\ \mathrm{site\ sets}} h_{\mathcal M}(Y)
           \mathbf1_{\{Y\subset B(Z)\}}\,p_{M\cup Y}(Z),\\
 \sum_{Y\ \mathrm{site\ sets}} h_{\mathcal M}(Y) A^{|Y|}
         &\le \exp(C_4 k A^2 b^{23})\quad(A\ge1).
 \end{aligned}                                                       \tag{4}
$$
In fact $E=A_M(U)-A_M(Z)$ has a deterministic entrywise
majorant $e_{uv}$ with
$$
       \sum_{u<v\ \mathrm{fine\ slots}}e_{uv}\le C_5 k b^3.          \tag{5}
$$
For the Wilson kernel each changed link affects only its two
endpoint blocks with bounded norm. On the circle $|z-4|=7/2$
the resolvents at both fields have norm at most five by
$1/2\le H^2\le49$. Their entries decay as $C e^{-c d}$ by
the shift conjugation in lift (6) with sufficiently small
**fixed** exponent. Apply the resolvent difference identity
in the contour for the positive spectral projector. Since
$D$ is this projector times chirality on the left plus a fixed
matrix, the difference is dominated by a constant times
$$
 \sum_{e\in\mathcal M\ \mathrm{links}}
           e^{-c[d(u,e)+d(v,e)]}
$$
where distance to an edge is the smaller endpoint distance.
Its two-slot sum costs $C k$. The two tree projections can
differ only on $b$-cells containing changed internal links.
All descending paths lie in their cells, including the
subdivided coarse segments. Each such block has at most
$144 b^8$ entries and each change costs at most $2t_b b^{-4}$,
with $t_b\le3/b$. Multiplication by $C$ just permutes signed
rows. This proves (5) without an interpolation of $H$.

Expand $\exp(\lambda^T E\lambda/2)$ under the integral at
$Z$. At order $l$ there is an ordered list of $l$ pairs
$u<v$, with coefficient $\prod E_{uv}/l!$. Discard lists
with repeated slots. The remaining integral is up to sign
one of (3), with $n=2l$. Applying (3) and (5) gives the total
weighted cost at most
$$
 \sum_{\substack{l\ge0\\\text{exponential series}}}
  \frac{[C_5 k b^3(C_2+C_3 A b^{10})^2]^l}{l!}.
$$
This constructs (4). It allows $p_M(Z)=0$ even when
$p_M(U)>0$.

For adding one whole site $z\notin M$ at fixed $U$, use
$E=CP_{\{z\}}$ in the same argument. Only six disjoint
charge pairs are available. We obtain
$$
 \begin{aligned}
 p_{M\cup\{z\}}&\le h_z(\varnothing)p_M+
       \sum_{\substack{1\le |Y|\le12\\\mathrm{site\ sets}}}
            h_z(Y)\mathbf1_{\{Y\subset B\}}p_{M\cup Y},\\
 h_z(\varnothing)&\le(1+C_2^2)^6,\qquad
 \sum_{Y\ \mathrm{site\ sets}} h_z(Y) A^{|Y|}
           \le[1+(C_2+C_3 A b^{10})^2]^6 .                         \tag{6}
 \end{aligned}
$$
The first price in (6) is independent of both $b$ and $A$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
