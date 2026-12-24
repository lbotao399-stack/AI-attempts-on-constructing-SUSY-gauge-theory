# The integrated scalar change between consecutive retained widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [scale (1)–(5)](overlap_growing_pins_scale_dec24.md) and
[locality (1)](overlap_growing_pins_locality_dec24.md)
through **70ff2534c923629dbe8ee6e4839132e46bed2898**.
[The previous pressure bounds (3)–(5)](overlap_joint_body_dec24.md),
blob **3fa09e8fda953b2b888b87bae7266cb6cb28ae55**, concern an
extensive quantity per fine site or a mean logarithm.
Here we estimate a logarithm **after integration**, per changed
block, including its leading term at the same thermal period.

## 1. Interpolate the exact bodies

Take $b=3h\le\beta^{\kappa/4}$, $h\ge3$ a ternary width.
For each $b$-cell $X$ let $R_X$ be the restriction to that
cell of the block diagonal difference
$$
            t_h Q_h^T Q_h-t_b Q_b^T Q_b .
$$
It is extended by zero elsewhere. The descending identity
$Q_b=UQ_h$ with $U$ the next coisometry gives
$0\le R_X\le t_h 1\le9/b$ and rank at most $12\cdot81$.
It is real, spin-independent and determined within $X$.
For arbitrary parameters $0\le u_X\le1$ at each cell write
$$
 \begin{aligned}
 \Pi&=\sum_{X\ \mathrm{cells}}u_X R_X,\qquad
 p(U_{\rm fine};u)=\operatorname{Pf}\big(C[L_b+\Pi]\big),\\
 Z(u)&=\int p(U_{\rm fine};u)\,d\mu_\beta,\qquad
 p^0(u)=p(1;u).
 \end{aligned}
$$
Here the argument $1$ means all links equal to identity, with
the original thermal seam. The notation $U_{\rm fine}$ refers
to the whole link configuration. Both $Z(u)$ and $p^0(u)$ are
positive on the closed parameter cube by the free symbol.
For the derivative $\partial_X=\partial/\partial u_X$ we prove
$$
 \boxed{\begin{aligned}
 |\partial_X\log p^0(u)| &\le C,\\
 Z(u)^{-1}\int|\partial_X p-p\,\partial_X\log p^0(u)|\,d\mu_\beta
                              &\le C\beta^{-\kappa/3}.
 \end{aligned}}                                                       \tag{1}
$$
At zero parameters the derivatives are ordinary derivatives
of undivided polynomials. The insertions do not require
absolute continuity between different bodies.

Use the comparison $L_s$ of scale (1) at this $\Pi$ and put
$$
       d_X=\tfrac12\operatorname{Tr}(L_s^{-1}R_X),\qquad
       d_X^0=\tfrac12\operatorname{Tr}\big((L_b(1)+\Pi(1))^{-1}
                                                           R_X(1)\big).
$$
The latter is $\partial_X\log p^0(u)$. Both absolute values
are bounded by a constant by rank and scale (2).
The exact derivative inserts $\lambda^T C R_X\lambda/2$.
Resolve $R_X$ in a real orthonormal eigenbasis of the
site-color part tensored with the spin identity, and put
the square root of each eigenvalue on both rows of its
pair insertion. Each row has norm at most $3/\sqrt b$,
within one $b$-cell. There are at most $6\cdot81$ pairs.
Apply locality (1) to these extra rows with no contact.
In field order the contraction is $-G_s$ rather than
the left-source coefficient $G_s$. Thus
$-\sum_{i<j\ \mathrm{slots}}(C R_X)_{ij}(G_s)_{ij}
=\operatorname{Tr}(G_s C R_X)/2$ in the original skew-matrix
notation. Equivalently this sign follows by differentiating
the augmented Pfaffian with $P_{\widehat B}$ held fixed.
Consequently
$$
 Z(u)^{-1}\int|\partial_X p-p d_X|\,d\mu_\beta
                             \le C e^{-c\beta^{3/4}/b^4}.           \tag{2}
$$
All choices of eigenrows are allowed since the bound is
pointwise in the row norm before imposing the rough tests.

## 2. Replacing the local trace by its thermal value

Fix a sufficiently large constant $K_2$ independent of the
parameters and let $r=\lceil K_2 b(1+\log\beta)\rceil$.
With probability at least $1-Cr^4 e^{-\beta^{3/4}}$
under $p\,d\mu_\beta/Z(u)$ all faces within $10r$ of $X$
have deficit below $\tau$. This is scale §1 and integral (1).
On this event $\widehat B$ misses the $4r$ neighborhood
for large $\beta$. We prove there that
$$
              |d_X-d_X^0|\le C b r\beta^{-\kappa}
                                       +C b e^{-c r/b}.              \tag{3}
$$

Take shortest axis-ordered paths from the root of $X$
within the lifted ball of radius $8r$ and gauge-transform
by their transports. This ball embeds since $r=o(N)$.
The comparison of a positive link to identity in that frame
uses at most $C r$ elementary faces. In fact its two
root paths differ by one appended step commuted past at
most $8r$ following steps before a possible cancellation.
This also works for negative coordinate displacements.
Every face used here for links within $6r$ lies in the
$10r$ neighborhood. The adjoint norm change of each link
is at most $C r\beta^{-\kappa}$. Extend the gauge arbitrarily
elsewhere, leaving the spin seam as it was. The trace $d_X$
is invariant by covariance of all the terms including $\Pi$.
Only gauge links are being compared to identity in this frame.

On a cell within $4r$, each descending path has at most
$4b$ steps. The norm difference of each $Q_b$ block from
its flat value is at most $C b r\beta^{-\kappa}$ by
Cauchy–Schwarz in the mean with entries $b^{-2}$.
The bound applies also to the subblocks at $h$.
It follows that
$$
   \|R_X-R_X(1)\|\le C r\beta^{-\kappa},\qquad
   \|t_b Q_b^T Q_b+\Pi-(t_b Q_b^T Q_b+\Pi)(1)\|_{\rm local}
                                        \le C r\beta^{-\kappa},
$$
where the local norm is the maximum on those disjoint cells.
For $D_m$ use the Wilson contour and split the stencil
difference into links inside $5r$ and its complement.
The first part has operator norm at most $C r\beta^{-\kappa}$
since each row and column has a bounded number of blocks.
Between projections on the $2r$ neighborhood the second
part costs $C e^{-cr}$ after the two resolvents by exponential
conjugation with distance to that neighborhood.
Thus with $J$ the projection on the $2r$ neighborhood,
$$
   \|J(L_s-L_s(1))J\|\le C(r\beta^{-\kappa}+e^{-cr}).
$$
Both precisions are bounded everywhere, and the two inverses
have norms at most $Cb$ with off-diagonal operator estimates
$Cb e^{-c r/b}$ between $X$ and the complement of $J$
by scale §3. The inverse difference identity with $J+(1-J)$
on both sides of the perturbation therefore bounds the
difference compressed to $X$ by
$C b^2(r\beta^{-\kappa}+e^{-c r/b})$.
The trace norm of $R_X$ is at most $C/b$ and that of its
change at most $C r\beta^{-\kappa}$ by the two ranks.
This proves (3).

Choose $K_2$ so $b e^{-c r/b}\le\beta^{-\kappa}$ and use
$b r\beta^{-\kappa}\le C(1+\log\beta)\beta^{-\kappa/2}
\le C'\beta^{-\kappa/3}$. The complementary event costs
at most its probability times a constant. Together with
(2) this proves (1).

## 3. Integrated normalization and local variations

For any two arrays $u,v$, integrate (1) on their segment.
For normalized fine-link densities use the $L^1(d\mu_\beta)$
norm, so no factor $1/2$ is included. We have
$$
 \begin{aligned}
 \left|\log\frac{Z(u)}{Z(v)}
       -\log\frac{p^0(u)}{p^0(v)}\right|
   &\le C\beta^{-\kappa/3}
                      \sum_{X\ \mathrm{cells}}|u_X-v_X|,\\
 \left\|\frac{p(\cdot;u)}{Z(u)}-\frac{p(\cdot;v)}{Z(v)}\right\|_1
   &\le C\beta^{-\kappa/3}
                      \sum_{X\ \mathrm{cells}}|u_X-v_X|.
 \end{aligned}                                                       \tag{4}
$$
Indeed in differentiating the normalized density one subtracts
$\partial_X\log Z$ instead of $\partial_X\log p^0$, at most
doubling the bound. This second estimate is useful on local
changes. It does not make the macroscopic change small in
total variation.

With $T_h=c_h^{6V_h}\operatorname{Pf}(C L_h)$ as in
[the original joint body §1](overlap_joint_body_dec24.md),
the choice of all ones and all zeros gives
$$
 \boxed{\displaystyle
 \frac1{V_b}\left|\log\frac{\int T_h\,d\mu_\beta}{\int T_b\,d\mu_\beta}
                     -\log\frac{T_h(1)}{T_b(1)}\right|
                  \le C\beta^{-\kappa/3}.}                           \tag{5}
$$
The factors $c_h^{6V_h}$ and $c_b^{6V_b}$ occur on both
sides of the comparison with the same log signs. The
absolute flat log per $V_b$ is bounded by a constant by (1),
$V_h=81 V_b$ and $1/3\le c_h\le1/2$.
For widths $h_0<h_1$ in this range the total absolute
log **error** of all consecutive steps is at most
$C V_{h_0}\beta^{-\kappa/3}/80$, by summing $81^{-l}$
over the positive step numbers $l$. In particular the
sum of the errors each divided by its own output volume
is at most $C(1+\log\beta)\beta^{-\kappa/3}$.
The calculation stops at widths in [lift (1)](overlap_growing_pins_lift_dec24.md).
It does not control the subsequent ratio to the unlifted
physical vacuum in units of its last retained site.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
