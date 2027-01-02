# Two-sided control of the full bare current matrix

OpenAI Codex, 2027-01-01. D01.2. We use the
[one-slot comparison §§2–5](../../research/mass_gap_d01_vanishing_sea_mass_20261229/transport.md)
with [columns](columns.md), [fixed](fixed.md) and
[tangent](tangent.md). Use the first integration,
ratio $\ell$, depth $n$ and the notation of sea §1.
With $C_{n,0}$ of columns §3 on the 24 clovers
and $a_0=a_0^{(1)}$ put
\[
 C^1=a_0^{-7/2}{t_0\over g_* t_n} C_{n,0},\qquad
 B_n=a^{-7/2}(C^1)^{-1}.
\]
The coefficient of the physical reference singleton
on the bare $F_p X_\alpha$ is $a^4 C^1$. We claim
\[
                  |B_n|+|B_n^{-1}|\le E_N .                      \tag{1}
\]
Using the factor of two on every step of columns
would not give this precision.

## 1. Stationary part and flat correction

Take large enough $\ell$ before fixing $h$ and
the delays. Write $y=y_{j+1},g=y^{-1/2}$ and
$p=C_{\ell,h}(1+b_y+S_y)^C=y^{o(1)}$ with
fixed but enlargeable exponents. Work without the
divisor $h t_j$ first. On the cover take the first
two link jets of the open projected stencil. Send
them by stationary transfer with one flat or varied
projected end, zero wave and
$\mathcal A=\ell^{7/2}\ell^{-4}\sum_{\rm child}$.
Keep the two outgoing jets, obtaining $H_j$.
There is no constant one-slot tensor, since
$\mathfrak{sl}_3$ has no invariant vector. The
constant curl and constant band tests give the
identity at each step, by the two gains
$\ell^{-2},\ell^{-3/2}$ of columns §2 at every
offset.

Use exponentially summed kernels of ordinary
plaquette curls and flat projected ends about
the root. For the linear tensor subtract the
clover with projected end having the same reading.
The remainder has zero sum in each plane and
spin coordinate. Transport a term of this remainder
minus its translation to the common root separately
in the curl and the end. With input displacement
sum $r$ the additional cost is $C r/\ell$ by
the first-difference estimates of stationary §2,
bands §2 and fixed §1. In exponential rate $c$
the inherited bound is
$C\ell^{-1}\sup_r r e^{-c(1-C/\ell)r}$, since
the parent shift costs at most $C+Cr/\ell$ plus
the two row lengths. Choose $c$ small and then
$\ell$ large. This gives a pre-ratio bound on
the linear sum. Complete it covariantly by paths
to the root and band projection. The quadratic
difference now kills gradients separately by
gauge covariance and the vanished lower terms.
Represent it by two curls on the axial chart
as in tangent §2. The inherited multiplier on
this representation is
$C\ell^{7/2-4-3/2}=C/\ell^2$. Forcing by a
variation of an end, stationary predictor or
completion has exponential sum $C_\ell$ at a
smaller rate by the differentiated inverse
rule in orders §2. Keep that rate on inherited
terms. This proves a bound $C_\ell$ on the
quadratic sum. No uniqueness of the curl
expansion is needed.

On the same comparison keep an additional flat
three-slot tensor $R_j$ with $R_n=0$. Write
$A_i$ for the outgoing open mark of homogeneous
order $i$ on the ideal fixed-output Gaussian
fluctuation at zero coarse field, including
$\mathcal A$, and $W_1$ for the corresponding
unmarked first order as in tangent (4). Then
\[
 R_j=\mathcal A\,\mathcal T_3 R_{j+1}
       +\beta_{j+1}^{-1}
           [\mathbb E(A_2+A_1 W_1)]_3 .                            \tag{2}
\]
Here $\mathcal T_3$ sends the three open flat ends,
and the mark includes its own odd coefficient on
the left. Indeed before averaging one open slot
contributes linearly to the outgoing exponent
by occupied §2. There is no order-zero mark.
In the logarithm the two first orders use the
connected product. Their centered parts are
linear in the Gaussian at zero coarse links.
A change of interior tree fixes the external
root, so their conditional first means agree
after transport. A scalar cubic paired with
the mark would leave a flat one-slot tensor,
as would a contraction of $R_{j+1}$. Each such
sum vanishes at **each** location by colour,
including for the traceless octet with its
symmetric invariant. All nonzero positive
degrees of $W_1$ have two slots. This proves
(2) and explains why a one-slot recursion
alone would miss a term. The covariance joins
the two linear rows with an exponential cost
$C_\ell/y$ by tangent §2. The inherited
multiplier is $C\ell^{7/2-9/2}$. Thus
$\|R_j\|_c\le C_\ell/y_j$, also when both
allowed invariant trilinears are retained.

## 2. Comparison in the exact step

Localize the two completed jets and the transported
flat correction as in tangent §3, divide by $h t_j$,
correct the reading to identity with the compact
stencil, and call this column $V_j$. At the bare
end take the prescribed raw insertion. Its
projected jets agree, and its failed terms have
the startup reserve of columns §1. The leading
norm is bounded before $\ell$ is fixed. The
other terms have an additional $t_j$ or
$C_{\ell,h}/(y_j t_j)$ after division. Start
above a fixed large level, so the whole column
costs at most $C_A$ in the marked norm with
cover exponent $A$. The error in the actual
linear operation satisfies
\[
 \|\mathcal A T_j V_{j+1}-(t_j/t_{j+1})V_j\|_A\le p/y .             \tag{3}
\]
In fact undo the divisor at input. The needed
bound is then $p g^3$. Taylor expansion on
the common short rectangles through degree
two gives exactly §1, with (2) of degree two.
A wave change and the unmarked positive and
reset corrections cost $p g^2$ by tangent (5),
kinetic §2 and the comparison before that
estimate. Each term involving one of these
also has the mark of order at least one.
Derivatives in normalized directions of the
logarithms still cost $p t_j$. The completed
jets, end and clover have the two extra
derivatives on this chart, with powers of
length paid by their exponential sums. Thus
the third remainder fits through six derivatives.
In the connected sums use the mixed mean of
cumulants §1 before taking absolute values.
As in tangent §3 rescale the remaining terms
of degree $k$ by $\zeta^k$ on
$|\zeta|=c g^{-1}(1+b_y+S_y)^{-C}$,
with the distinguished hit reduced by a
polynomial and then restored by linearity.
The bounded analytic sum after three powers
are undone costs $p g^3$. The error of the
unmarked positive-degree approximation is
$\le y^{-11/8}$ and occurs next to a factor
$p g$. The changes to the ideal Gaussian
in the short terms and the length, winding
and failed-mask costs of tangent §§2–3 are
below $g^3$ after delay. This uses the same
clipped fine frame for both factors of repair
§3 and retains the exact failed support. No
derivative of a decision is taken. Division
proves (3).

In that placement let $\widetilde U_j,\widetilde M_j$
be defined by columns (2) and set $G_j=\widetilde U_j-V_j$.
The reading of $G_j$ is zero. By (3) and columns
(1) applied to its input, subtracting $V_j$
times the new reading before division,
\[
 \|\ell^{7/2}\widetilde M_j-(t_j/t_{j+1})I\|
       +\|G_j\|_A\le (C_A/\ell)\|G_{j+1}\|_A+p/y .
\]
The inverse used after scaling costs at most
two. Take $C_A/\ell<1/2$. Since $G_n=0$ the
right side is bounded by
$C_\epsilon y_{j+1}^{-1+\epsilon}$ for every
$0<\epsilon<1$.

## 3. Actual placement

At a fixed late level $i$ differentiate the
one-slot coefficient of the logarithm on the
identity germ with an averaged microscopic
descendant assigned to that root. Compare
the same descendant and spin signs before
the two numerical placements. The exact
measure, unmarked line and wave are identical
there by the two compensated representations
of tangent §3. No odd scalar occurs. Use a
radial affine direction of columns §1 cut off
outside a larger embedded ball, and the band
projection of the AP wave $(\pi/n_i)(1,1,1,1)$
normalized at the root. On either normalized
column this test with factor $h$ differs from
$I$ by at most
\[
             C/n_i+C_A e^{-(A-1)\lceil\ell^{1/3}\rceil}.
\]
Indeed on short lifts the projection changes
by $C/n_i$ and the phase by $C d_o/n_i$
by bands §2 and the first slot moment. Projection
derivatives on the flat one-slot value vanish.
The remaining regular terms are bounded by
the extra cover exponent with the same anchored
derivative. Failed terms vanish on this germ.
Take the error below $1/2$. Thus the two
ordered products from $n$ to $i$ coincide
up to bounded invertible left factors.

The ratios $t_j/t_{j+1}$ telescope and are
polynomial together with their reciprocals.
The other product and its inverse after the
powers of $\ell$ are removed cost at most
$C_\epsilon\exp(C_\epsilon\sum_{j=i}^{n-1}
y_{j+1}^{-1+\epsilon})$. The earlier factors
are bounded by columns §3. Since $n\le C(1+N)$
this proves (1). For fixed late periods also
use identification §§2–3 on the lowest odd
space. The two reference bases differ by
uniformly bounded invertible matrices there
on the selected tail. Hence (1) applies to
the corresponding full bare conversion in
the second integration as well.
