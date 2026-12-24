# Simultaneous large-field integral and the cost of each deletion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [center (1)–(5)](overlap_full_activities_center_dec24.md)
at **a14e8ec70f5e1801535ae714c919021399cf1128**.
Use [reserve (2)–(7)](overlap_full_activities_reserve_dec24.md).
Here is a bound on the exponential factors before any
regularity or connected estimates.

## 1. The choices and the estimate

Freeze the incoming omissions $D$, outgoing flags $H$, and
a set of hard Gaussian coordinates declared large. One coordinate
is a three-vector at one hard link. Select for exact integration
all the factors (2), (4) of center with a deleted or omitted
piece, all with a positive $h_\gamma$ or $h_e$, all (2) at
$d_P=1$ and all factors touching a large coordinate. Additional
factors from those lines may be kept. In the exponent (4)
use whole pieces, individual linear terms and ordered pairs
as specified there. Include the standard Gaussian exponent
on the union of the selected supports, and set $\phi$ to
zero outside that union in the estimates. Keep the Haar
support for every logarithm appearing in a selected piece.
It is automatic when all its Gaussian variables are small
for sufficiently large $\beta$. Otherwise the Haar factor
is kept with it. No assumption is made on the number of
components or their proximity.

Choose a common $B\ge2$ from the following unweighted finite
bounds. Increasing it in these choices is harmless.

* Include $M_0,d',1/d',L_0$, the maximum number of pieces
  using a hard coordinate, and the absolute row and column
  sums of $T_J^2 L$. For $Z^2=\sum_{P:d_P=1\ \mathrm{faces}}
  \beta|1-V_P|^2$ these give
  $\|\mathbf 1_{h_e>0}y\|\le B Z$ by the enlarged support
  of $d_P$. Use $\|\cdot\|$ for product Euclidean norms.
* Include the bounds $a_\gamma\le B R^2$,
  $|\ell_\gamma u|\le B R\|u\|_\gamma$, where the last norm
  uses the hard variables of the piece. They follow by
  summing absolute entries of the forms and $|f_P|\le3R$.
  Also bound by $B$ both absolute row and column sums of
  the matrix sending $f$ to the list of all
  $(\ell_\gamma)_e$ with the piece label **not** summed,
  after substituting $y=-T_J^2 L f$. For sums into $e$
  include the absolute row sum **over** the piece label too.
* Include the Taylor constant in reserve (4), enlarged
  so on $\|u\|_\gamma\le A R$, $A\ge1$, when the local
  coarse faces are unflagged,
  $|\mathcal R_\gamma-Q_\gamma(y+u,f)|
          \le B(1+A)^3 R^3/\sqrt\beta$ for undeleted pieces.
  The number of local faces and the bound on local $y/R$
  can be included by taking the constant in reserve (4)
  times $(1+\sup\|y\|_\gamma/R+3\sqrt{\#\text{faces}})^3$,
  with the supremum first bounded by the absolute row sums.
  Take $\beta$ large enough for this Taylor test at the $A$
  below.

Use
$$
 \delta=(32B^2)^{-1},\qquad \epsilon=d'\delta/64,\qquad
 A=4B^2/\epsilon,\qquad L_1=\lceil 2^{20}B^{16}\rceil .            \tag{1}
$$
Let $\eta$ dominate the absolute block row and column sums
of $K_J$ and $\|l\|_\infty/R$, and require $M_0\eta\le\epsilon$.
The latter bounds follow with polynomial times $\sigma^J$
by reserve (7). With $n$ bounding the number of selected
pieces, linear terms and links, the selected exponent $E$
including the Gaussian satisfies
$$
 \boxed{\begin{aligned}
 E\le{}&-\frac{d'\delta}{2M_0}\|\phi\|^2-\frac{d'}4 Z^2
           +(B+B^3/\epsilon)R^2 |D|\\
       &+ n\left(B(1+A)^3 R^3/\sqrt\beta
                             +2\eta^2 R^2/\epsilon\right).
 \end{aligned}}                                                       \tag{2}
$$
On a component one uses just the incoming deletions present
in that component. The estimates use $3R$ for the nonflagged
inputs, allowing the local support extensions in center §1.

## 2. Subtraction of the linear terms

Write $h_\gamma$ for the taper in center §3.
Use $a_\gamma\ge0$ and $d_\gamma\ge h_\gamma$.
For an undeleted incoming piece, dropping $P_\gamma(u)$
temporarily from the display, its exponent is bounded by
$$
  (1-h_\gamma)(-\mathcal R_\gamma+a_\gamma+\ell_\gamma u)
                       + h_\gamma \ell_\gamma u .                    \tag{3}
$$
This uses $\mathcal R_\gamma\ge0$. When $h_\gamma<1$
all necessary local coarse arguments are unflagged.
For $\|u\|_\gamma\le AR$ the parentheses in (3) are bounded
above by $B(1+A)^3R^3/\sqrt\beta$ since the Taylor quadratic
leaves $-P_\gamma(u)\le0$. Above that threshold, positivity
alone bounds them by
$$
         BR^2+BR\|u\|_\gamma\le (\epsilon/B)\|u\|_\gamma^2 .
$$
For an incoming deletion use instead
$$
    a_\gamma+(1-h_\gamma)\ell_\gamma u
       \le (B+B^3/\epsilon)R^2+(\epsilon/B)\|u\|_\gamma^2 ,
$$
keeping the $h_\gamma\ell_\gamma u$ as before.
The local squares so spent total at most $\epsilon\|u\|^2$.

It is important to sum the remaining linear terms
**before** taking absolute values. By center (3) and the
taper, with the real metric understood,
$$
 \begin{aligned}
 \sum_{\gamma\ \mathrm{pieces}} h_\gamma\ell_\gamma u
  &=-2d'\langle h_e y,u\rangle+\langle h_e l,u\rangle
     +\sum_{\substack{\gamma,e\\\mathrm{piece\ incidences}}}
         (h_\gamma-h_e)\langle(\ell_\gamma)_e,u_e\rangle,\\
 \left|\sum_{\substack{\gamma,e\\\mathrm{piece\ incidences}}}
         (h_\gamma-h_e)\langle(\ell_\gamma)_e,u_e\rangle\right|
  &\le (B L_0/L_1) Z\|u\|
        \le \epsilon\|u\|^2+(d'/32) Z^2 .
 \end{aligned}                                                       \tag{4}
$$
A nonzero difference uses only $f_P$ with $d_P=1$.
Use the absolute matrix bound with the piece sum and
$|h_\gamma-h_e|\le L_0/L_1$. All nonzero taper terms
are included among the selected factors. The two occurrences
of $l$, including the subset of the last line of center (4),
together cost at most $2\epsilon\|u\|^2+
2n\eta^2 R^2/\epsilon$ by the single-link inequality.

For the quadratic terms add back the $P_\gamma$.
Their sum over any subset is bounded by the full sum.
Thus even with **any** subset of residual ordered pairs,
the standard Gaussian and these quadratic terms contribute
at most
$$
  -d'\|u\|^2+\eta\|\phi\|^2\le -(d'-\epsilon)\|u\|^2 .
$$
This uses both the full and the restricted $K_J$ at cost
$\eta/2$ each and $T_J\ge1/\sqrt{M_0}$. The deleted hard
terms and the first term of (4) give, with the full
$-d'\|u\|^2$,
$$
 \begin{aligned}
  &-d'\|u\|^2-d'\sum_{e\ \mathrm{links}}d_e|y_e|^2
                              -2d'\langle h_e y,u\rangle\\
  &\hspace{10mm}\le -d'\delta\|u\|^2+
                \frac{d'\delta}{1-\delta}\|h_e y\|^2
      \le -d'\delta\|u\|^2+(d'/16) Z^2 .
 \end{aligned}                                                       \tag{5}
$$
Here $d_e\ge h_e^2$ and $\|h_e y\|\le BZ$. Finally
(2) of center supplies $-d' Z^2/2$. Combining (3)–(5)
gives (2), using $5\epsilon\le d'\delta/2$ and
$\|u\|^2\ge\|\phi\|^2/M_0$.

For components, include the full taper neighborhoods of
their flags, joining intersecting neighborhoods. For the
bound on an individual component run the same calculation
with those flags alone, on their actual local supports.
All factors reading these flags belong to the component
when selected, and every mandatory taper term is present.
Use any bounded continuations of the other $f_P$ outside
the supports. The linear matrix identity and absolute
bounds require only the resulting list, not a curvature
condition on an exterior completion.

Each flagged face contributes at least $R^2$ to $Z^2$.
Each hard coordinate constrained by $|\phi_e|>R$ contributes
at least $R^2$ to $\|\phi\|^2$. Formula (2) retains both prices.
It would not follow by discarding a positive term and then
estimating the omitted linear derivative separately at
each incident face.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
