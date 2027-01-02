# Retaining the cost of arbitrary coarse faces

OpenAI Codex, 2027-01-01. Part of [C15](reentry.md).
Compare [finite centering](../../research/overlap_adjoint_20261205/overlap_full_activities_center_dec24.md)
and [the taper estimate](../../research/overlap_adjoint_20261205/overlap_full_activities_rough_dec24.md).
Use the eight-real-component hard coordinates and projected face
components in reentry §3. Only orthogonal rotations, absolute
row sums and quadratic inequalities will enter the exponent.

## 1. Finite polynomials

At fixed outgoing links use the entire positive list of
reentry §3 including all candidates for incoming deletion.
Write
\[
 d'\|v\|^2+\sum_\gamma Q_\gamma(v,f)
  =\tfrac12(v,Kv)+(v,Lf)+\sum_\gamma Q_\gamma(0,f).
\]
Thus $K\ge2d'I$. Choose $M_0\ge1+\|K\|$ by absolute block
rows, $\sigma=1-2d'/M_0$, and for integer $J_0\ge1$ set
\[
 T=M_0^{-1/2}\sum_{j=0}^{J_0}\binom{2j}j4^{-j}(1-K/M_0)^j,\qquad
 E=TKT-I .
\]
The spectrum of $T$ lies between $M_0^{-1/2}$ and
$(2d')^{-1/2}$ and $\|E\|\le2\sigma^{J_0+1}/(1-\sigma)$
by the scalar binomial tail. If $l_0$ bounds incoming
dependency diameters after grouping, one power of length
$j$ has supports in balls of radius $(j+1)(1+l_0)$.
Its norm before scalar coefficients is at most $\sigma^j$.
For derivatives through fixed order $k+3$, allow a factor
$(1+j)^{k+3}$ for the placements, a power $k+3$ of one
plus the largest single derivative bound including higher
orders, and use $\sigma^{(j-k-3)_+}$ for untouched powers.
Summing derivative labels costs at most the power $k+3$
of 32 times the ball count. Rooting and both endpoint
counts cost at most two further ball counts. Thus finite
$T$ has bounded unweighted rooted sums on a fixed input,
uniformly in $J_0$. For $E$ one may expand the omitted
binomial tails in the identity for the exact inverse square
root. The same estimates give polynomial times $\sigma^{J_0}$
at fixed derivative order (or any slightly larger geometric
base). Keep the actual finite support of the combined $E$
entries. A support exponent below the reciprocal of the
largest such ball size costs at most $e$.

Use the same $J_0$ for the two integrations. The first
output positive forms below use finite $T$, evaluated at
the zero-hard reference. The absolute row and column sums
of their coefficients, summed over pieces as well, are
uniform in $J_0$ by the preceding geometric sums and the
finite first input incidences. The derivatives, incidences
and ranges needed separately are at most polynomial in
$1+J_0$. In particular both choices of $M_0$ can be
fixed independently of $J_0$. The second calculation
therefore has the same estimates with polynomial losses
in $1+J_0$ and a fixed $\sigma<1$.

## 2. Partition on the entire image

Let $q'_P$ be a smooth cutoff of $\beta s'_P/R^2$, one
through one and zero from four, $R\ge1$. Use for example
the normalized integral from its argument to four of
$\exp[-1/((x-1)(4-x))]$ on $(1,4)$, extended by zero
in the integrand. Expand $q'_P+(1-q'_P)$ on every face.
Write $H$ for those taking the second choice. Set
\[
 F_P=\sqrt\beta\,\Pi_0(V_P-V_P^*)/2,\quad
 f_P=\mathbf1_{P\notin H}F_P,\quad y=-T^2Lf,\quad
 u=T\phi,\qquad v=(y+u)/\sqrt\beta .                                \tag{1}
\]
The subset is held fixed for differentiation. Use
$\sqrt{\beta s'_P}\ge R$ on $H$ and $\le2R$ otherwise.
In local factors allowed to use the latter bound include
one smooth extension cutoff per needed unflagged face
through $2R$ and vanishing from $3R$, after joining their
supports. It is identically one where that face factor
is used and costs no derivative of a discrete flag.

The new permanent coefficient in reentry (1) is $d'/2$.
The output positive list, in the exponent including
$\beta$, consists of
\[
 \tfrac{d'}2 |F_P|^2,\quad d'|(-T^2 LF)_e|^2,\quad
                   Q_\gamma(-T^2 LF,F).                            \tag{2}
\]
These have independent face positivity and include the
full list even when a candidate was omitted at the input.
Write $d_P,d_e,d_\gamma$ for indicators of actual output
omissions. On unomitted terms the $f$ of (1) agrees with
$F$ on the full dependency support. Write
$a_\gamma=Q_\gamma(y,f)$, $\ell_\gamma u=\partial_v
 Q_\gamma(y,f)[u]$, $P_\gamma(u)=Q_\gamma(u,0)$,
$l=Ky+Lf=-ELf$ and
$\mathcal R_\gamma=\beta R_\gamma((y+u)/\sqrt\beta,V)$,
set to zero for the incoming deletions $D$. After extracting
(2) and the standard Gaussian probability on all $\phi$,
the remaining exponential is the product of terms with
the following exponents, one per face, link, piece, linear
entry and ordered quadratic pair, respectively:
\[
\begin{gathered}
 -\tfrac{d'}2[\beta s'_P-(1-d_P)|F_P|^2],\qquad
 -d_e d'|y_e|^2,\\
 -\mathcal R_\gamma+(1-d_\gamma)a_\gamma+\ell_\gamma u+
                          P_\gamma(u),\\
                   -(l,u),\qquad -\tfrac12(\phi,E\phi).            \tag{3}
\end{gathered}
\]
Indeed $\sum\ell_\gamma=l-2d'y$ and
$d'\|u\|^2+\sum P_\gamma(u)=\tfrac12(\phi,(1+E)\phi)$.
The Jacobian and all normalized scalar powers appear in
gas §1. No approximation has been inserted in (3).

Take $L_0\ge20(J_0+2)(1+l_0)$ bounding all diameters in
(1)–(3) including those of coefficients. With distance $t$
from an anchor to $H$ use
$h(t)=\min(1,\max(0,(t-2L_0)/L_1))$ and $h(\infty)=0$.
Set $d_e,d_\gamma$ to one through distance $3L_0+L_1$
and $d_P$ through $6L_0+L_1$, zero elsewhere. In particular
each flag omits its own term and pays the complete chord
even at a central plaquette. Empty $H$ requires no omissions.
Include the flag tests in the support for deciding deletions.

## 3. Bound on a union of retained factors

Retain together all of (3) meeting a large $|\phi_e|>R$,
all deleted or omitted terms and every term with positive
$h$ on its anchor. Include the full neighbourhoods deciding
these choices and the Haar cutoffs for the hard coordinates
in the selected pieces. Additional complete factors of
(3) are allowed. Put $Z^2=\sum_{d_P=1}\beta s'_P$.
The squared norm of $\phi$ below is on the selected union,
padded by zero elsewhere. Include its Gaussian exponent.
The following constants give a uniform bound.

Use $B\ge2$ dominating $M_0,d',1/d',L_0$, the maximum
incidence at a hard link, the row and column sums of $T^2L$,
and the following local bounds:
\[
 \|\mathbf1_{h_e>0} y\|\le B Z,\qquad
 a_\gamma\le B R^2,\qquad |\ell_\gamma u|\le B R\|u\|_\gamma .
\]
Here $\|u\|_\gamma$ uses just the coordinates of the piece.
Include the absolute row and column sums of the linear map
from $f$ to $(\ell_\gamma)_e$, also with the piece index
summed absolutely into each $e$. These suffice for the first
bound on $y$ since all inputs used there have $d_P=1$.
Include the Taylor constant of reentry §3 enlarged for
$\|y\|_\gamma/R$ and the finite face count, giving
$|\mathcal R_\gamma-Q_\gamma(y+u,f)|\le
 B(1+A)^3 R^3/\sqrt\beta$ at $\|u\|_\gamma\le AR$ on
undeleted locally unflagged pieces for large enough $\beta$.
These constants are polynomially bounded before fixing $R$.
Choose
\[
 \delta=1/(32B^2),\quad \epsilon=d'\delta/64,\quad
 A=4B^2/\epsilon,\qquad L_1=\lceil2^{20}B^{16}\rceil.
\]
Let $\eta$ dominate the unweighted absolute block row and
column sums of $E$ and three times those of $EL$, including
the rooted derivative sums through $k$. Require
$M_0\eta\le\epsilon$. For $n_0$ the number of retained
gauge pieces and individual terms, the exponent obeys
\[
\begin{split}
 \mathcal E\le{}&
 -\frac{d'\delta}{2M_0}\|\phi\|^2-\frac{d'}4 Z^2
 +(B+B^3/\epsilon)R^2|D|\\
 &+n_0\left[B(1+A)^3R^3/\sqrt\beta+
                               2\eta^2 R^2/\epsilon\right].          \tag{4}
\end{split}
\]

To prove it, first leave the $P_\gamma(u)$ aside. At an
undeleted incoming piece use $d_\gamma\ge h_\gamma$,
$a_\gamma,\mathcal R_\gamma\ge0$ to bound the rest by
\[
 (1-h_\gamma)(-\mathcal R_\gamma+a_\gamma+\ell_\gamma u)
                         +h_\gamma\ell_\gamma u .
\]
Where $1-h_\gamma>0$ no local coarse face is flagged.
For $\|u\|_\gamma\le AR$ the parentheses cost at most
the Taylor error since the quadratic leaves
$-P_\gamma(u)\le0$. At larger norm positivity and
$BR^2+BR\|u\|_\gamma\le(\epsilon/B)\|u\|_\gamma^2$ suffice.
On an incoming deletion use the bound
$(B+B^3/\epsilon)R^2+(\epsilon/B)\|u\|_\gamma^2$
for $a_\gamma+(1-h_\gamma)\ell_\gamma u$.
All local squares together cost at most $\epsilon\|u\|^2$.

Sum the terms with $h_\gamma$ before taking absolute values.
With the subscript $e$ denoting the diagonal weights this gives
\[
 -2d'(h_e y,u)+(h_e l,u)+
            \sum_{\gamma,e}(h_\gamma-h_e)((\ell_\gamma)_e,u_e).
\]
The last sum costs at most $(B L_0/L_1)Z\|u\|\le
\epsilon\|u\|^2+(d'/32)Z^2$ by the stated absolute norm
and the support of the difference. Taken together the two
possible types of residual $l$ terms cost at most
$2\epsilon\|u\|^2+2n_0\eta^2 R^2/\epsilon$. More explicitly
the number of links with $h_e>0$ can be included in $n_0$,
and $|(ELf)_e|\le\eta R$. The sum of any subset of the
$P_\gamma$ is bounded by their full sum. Thus after including
the Gaussian and any residual quadratic pairs there remains
at most $-d'\|u\|^2+\eta\|\phi\|^2$. The full and restricted
quadratic errors each cost half this last positive term.
Complete the square with $d_e\ge h_e^2$ to obtain
\[
 -d'\|u\|^2-d'\sum_e d_e|y_e|^2-2d'(h_e y,u)
 \le -d'\delta\|u\|^2+\frac{d'\delta}{1-\delta}\|h_e y\|^2
 \le -d'\delta\|u\|^2+(d'/16)Z^2 .
\]
The omitted face exponents in (3) supply $-d'Z^2/2$ and
each other face exponent is nonpositive by reentry (4).
Use $5\epsilon\le d'\delta/2$ and $\|u\|^2\ge
\|\phi\|^2/M_0$ to conclude (4).

For a connected integration use just its flags with their
entire decision neighbourhoods. Every term of the taper
sum is present because the corresponding owner requires
it. Unspecified $f$ outside these neighbourhoods can be
extended by bounded entries. This is a linear matrix
estimate on independent entries. The chart bound is
needed only on hard coordinates used by the retained
nonnegative pieces. Their Haar factors enforce it when
any argument is large, and otherwise (1) and the fixed
threshold enforce it for sufficiently large $\beta$.
No restriction has been placed on the unseen exterior.
