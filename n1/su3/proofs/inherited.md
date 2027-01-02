# The previous regular interaction shrinks

OpenAI Codex, 2027-01-01. This is the octet application of the
[short-patch alignment](../../research/overlap_adjoint_20261205/overlap_occupied_inherited_dec24.md)
and [two-end cancellation](../../research/overlap_adjoint_20261205/overlap_occupied_cancellation_dec24.md).
Use the [component hypotheses](components.md) at zero wave.
Call an input short if its cover $n$ satisfies $n^3<L$. For
each short scalar require zero value and zero affine-pair Hessian
at identity. For the short particle-hole coefficients let $k(z)$
be the summed translation kernel at identity, lifting the
displacement $z$ and undoing the seam signs within the unique
short lifts. Assume
\[
 J(p)=(1-P_M(p))\widehat k(p)P_M(p),\qquad
                    J(0)=\partial_\mu J(0)=0 .                      \tag{1}
\]
These are derivatives of both projectors as well as the kernel.
We prove that switching on $E$ while holding all other inputs
fixed changes the regular output in anchored norm by at most
\[
                 (C_A/L+o_{L,h}(1))\,\eta .                         \tag{2}
\]
Here $A$ is any prescribed fixed output exponent and $C_A$ is
fixed before $L,h$. The flagged bound is unchanged up to a rate
decrease. Condition (1) concerns lifted coefficients and is
stronger than testing a single finite mesh point.

## 1. Principal terms

Outside a principal singleton the bound is $pg\eta$ by components §5.
A singleton is the expectation of one $E_i$ with its internally
decorated Wick kernels, its even interior guard and full output
indicator under the no-seed marginal and its shared tree tags.
Each end sum at the fine endpoint still costs $CL^{-3/2}$ with
two powers of one plus displacement from the parent. For the
free end use bands §2. For an undressed curved error the two
extra moments cost $C L^6$ at the $c L^{-3}$ rate, leaving
$C\delta L^{186}\le C L^{-14}$. For the graph first fix $L$ and
take the norm with these two powers and any smaller common
exponential rate. The polynomial weight is submultiplicative.
Stationary §4 makes the graph arbitrarily small also in this
norm. Use the inverse identity about zero graph to keep the
additional error below $L^{-14}$. The single-lattice incoming
projection has bounded weighted sums independent of $L$.
For outgoing moment use
$(1+d_{o'}(I'))^2\le C(1+d_o(I))^2\prod_{\rm open}(1+l_i)^2$
for projected anchor $o'$ and end displacements $l_i$.

Take $h$ also large enough that the contraction-row bound
$b_L/h^2\le L^{-5}$. Then by changes §3 and components (3)
the relative cost for $d$ incoming slots before multiplying by
the old cover discount is
$C_A e^{C A n/L}(C_A L^{-3/2})^d$. Use $L^{-5}$ for the last
factor if just two slots contract. Differentiating at fixed $Z$
on the guard, (10.20), (10.30) of
[windowed sensitivities §§3, 5](../../research/overlap_november_uv_suppliers_20270102/local_energy_and_window_gram.md)
give a first sensitivity bounded by $C$ in the old direction
units plus $C_L(1+b+n+d+D)^C t(1+\|Z\|)^C$ where $D$ is
attached length. Higher sensitivities have just the second
bound. The leading differential uses the whole direction
array. A derivative on any open or contracted kernel or on the
marginal covariance gains $t$ with that polynomial. At most
six factors lose their sharp bound. The absolute complex
marginal costs a vanishing cover exponent, tending to one on
bounded covers. Spare exponents, slot suppression, length sums
and Gaussian moments leave error $C_{L,h}(1+b)^Ct\eta$ after
the $L^4$ anchor count.

For $n^3\ge L$ use $L^4 e^{-c n}\le15!/(c^{15}L)$. On short
patches $d\ge4$ gives $C_A L^4 L^{-6}$ and a contracted pair
$C_A L^4 L^{-5}$. Modulo six a two-letter neutral word can
only be particle-hole. In particular the four-creation and
four-removal words allowed by a modulo-four test are absent.
No gain from deleting them is needed for (2).

## 2. Lifted scalar and variable two-slot terms

Use the two interpolation paths and directions of (13.6)–(13.11) in
[guarded contraction §§1–2](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md).
Here are the checks on these estimates. On the
lifted short support include **all** indicator inputs, the fine
paths to the anchor used below and the full guard lists.
In the common output axial gauge, pass from the fine tree slice
to the centered linear lift by the gauge in (13.6). For
$0\le s\le1$ the protected $sZ$ values are still in the good
domain by Lemma 10.8. Interpolate at $Z=0$ to the centered
response $A_0 B$ and then radially. The curl is at most
$C L^{-2}t'+C_L(1+b)^C(t^2+t e^{-c_L b})$ by stationary §2,
and the nonlinear error $C_L(1+b)^Ct^2$ by the short log bounds.
This puts both paths strictly inside the required domains.
The scaled differential on $\exp(tu)$ in the fine norm
$\sup_e |u_e|/(1+d(o,e))^2$ therefore costs a pre-$L$ constant
per derivative by (13.9), since the extra chart derivatives
carry $t(1+d(o,e))^2=o(1)$.

On the deterministic response $T=(t'/t)A_0$ the constant,
linear and remaining spatial parts in this norm cost $C/L$,
$C/L^2$ and $C/L^3$ respectively. They follow by telescoping
the first and second fine differences of the lift with output
moments from Theorem 8.1. For the scalar, a constant direction
is a pure infinitesimal gradient and the Hessian kills all affine
pairs by assumption. For a constant $c$ and homogeneous linear
field $d$ gauge $\exp(t(sc+s^2d))$ by the site exponential of
$ts(x-o)\cdot c$. The new scaled logarithm starts at order two
with an affine coefficient, since the only quadratic brackets
use the difference across one edge. The scalar has no linear
term by color. Its coefficient of $s^3$ and $s^4$ vanishes
by the Hessian assumption. Vary $d$ and polarize to get
$F'''[c^3]=F'''[c^2,d]=F^{(4)}[c^4]=0$ at identity.
Thus the smallest remaining powers for orders two, three and
four are respectively $2+3,1+1+3,1+1+1+2$. Higher differentials
already gain five powers. Through four output derivatives expand
to first order in $sZ$ with integral remainder. The odd term
vanishes also for the even complex marginal and its covariance
derivatives. The remainder costs $C_L(1+b)^C S_y^{-2}$ by
(13.7) with at most six old derivatives. At orders five and
six use just the first sensitivities and bound all higher ones
by the $t$ error. This gives the linear estimate of (13.13)
per anchor, $C L^{-5}+C_L(1+b)^C(t+S_y^{-2})$ relative to
the old norm. The $L^4$ preimages leave (2).

For an open pair transport both input colors to the old anchor
with inverse transports on the kernels. Include these canceling
paths already at eligibility. The resulting tensor $F$ transforms
only at that anchor. It can be evaluated in the preceding fine
gauge by undoing the anchor rotation, at cost
$O_L((1+b)^C t)$ beyond identity including positive normalized
derivatives. No change of the roots of the gauge block is made.
A constant direction is generated by a gauge vanishing at the
anchor, so $F'(0)[c]=0$. The change from $F(0)$ on the scaled
deterministic response is therefore bounded by $CL^{-2}$ times
its input bound. Use the nonconstant part on its linear term
and two first sensitivities on its Taylor remainder. For first
derivatives subtract $F'(0)$, and at higher orders two first
sensitivities already suffice. Moving to the actual argument
in values and first derivatives costs in addition
$C_L(1+b)^C(t+S_y^{-1})$ by (13.7) along the verified paths.
At higher orders apply the sensitivity bounds directly there,
avoiding a seventh derivative. With two open ends this gives
$C_A L^4 L^{-3}L^{-2}\eta+o_{L,h}(1)\eta$.

## 3. The constant tensor

Cut at $D\le c_L b$ with exponentially small tail in (2).
On this lift replace the two kernels beside $F(0)$ by their
flat versions. The gauged logarithms are $C_L(1+b)^C t$ and
the differentiated path sums on the radial segment give the
same error after increasing the polynomial. The missing guard
has probability $C_L(1+b)^C e^{-c_L S_y^2}$, including the
derivative bounds by components §4. The tree probabilities sum
to one. The constant color intertwiner is scalar on the real
octet by stationary §2. On undoing the gauge, choose one
averaged coordinate path for each output displacement. On the
common good hull the old path differs by $C_L(1+b)^Ct'$ by
sorting and the normalized derivative estimates.

Let $Y$ run from the first to the second output slot. For short
base and cut decorations $|Y|_\infty\le b$ by (3) of components
and the diameter bound $(2b_y+1)n/L$ on the projected base,
taking $L$ large and the length cut small. Use a common mask
on a box of radius $Cb$ about the first output slot, $C$ fixed
before $L$. Counting the old anchors and lengths before
cancellation costs $C_{L,h}(1+b)^C\eta$ in enlarged hit for
the mask differences, allowed by components §5. No such loss
is put on the aligned sum. For each $Y$ in range complete
the two flat kernel lists by adding the full numerical tail
and retaining its negative on this very same mask and path.
The tail costs $C_{L,h}(1+b)^C e^{-c_L b}\eta$ at the new
anchor. Indeed for each relative first slot $u$ and fine
site $x$ of that slot the old anchor is $x-u$, so the reverse
first end sum and the forward second end sum suffice, allowing
a polynomial count for possible old anchors only in this tail.
Include winding walks in the numerical completion. All short
spin signs agree after lifting.

By signed translation invariance, averaging the absolute
row bound of $k$ over the first fine site counts each ordered
slot pair once. The volume divisor cancels the old anchor count.
Since $|z|_1\le 8d_o$ and $|z|_1\le4(2b_y+1)n$ on the lift,
\[
 h^2\sum_z (1+|z|_1)^2\|k(z)\|\le C\eta .
\]
The same holds for the coefficients $J(z)$ of (1) by the
uniform strip. The aligned numerical sum, with the domain
projections of the ends, is exactly
\[
 K(Y)=\sum_{x,z} E_p(x,0)^* J(z) E_h(x+z,Y).
\]
We prove $\sum_Y(1+|Y|_1)^2\|K(Y)\|\le C\eta/(h^2 L)$ before
restriction to the required $Y$. For a shift $u$ and zero or
one fine difference on each end, say $i,j\in\{0,1\}$, the
weighted sum over $x,Y$ of the product of their norms costs
$C L^{1-i-j}(1+|u|_1/L)^2$. Write $x=L X+r$ in a cell.
The parent shift of $x+u$ has at most sixteen values. On each
piece the shifted offsets are injective. Use Cauchy–Schwarz
over offsets and the two square estimates in bands §2, then
sum the two relative coarse displacements with their weights.

The two zeros in (1) allow replacement of $T_z$ on the second
end by $T_z-1-\sum z_\mu\nabla_\mu$ with forward differences.
For $|z|_1\le L$ telescope twice along coordinate paths with
signed steps. A negative step uses the negative forward difference
at the new point. The result uses at most $|z|_1^2$ pairs of
differences with shifts $\le2|z|_1+2$. Sum one difference by
parts onto the first end. The bound above gives $C|z|_1^2/L$.
For $|z|_1>L$ use the expression directly, at cost
$C[L(1+|z|_1/L)^2+L+|z|_1]\le C'|z|_1^2/L$.
This proves the claimed bound with only the old second moment.
The common box costs a fixed $C_A$ and derivatives of the
aligned transporter cost $C(1+b)^Ct'$. Restoring $h^2$ proves
(2). In particular the error coefficient can be bounded by
\[
 C_{L,h}(1+b)^C
 (g(1+S_y)^C+S_y^{-1}+e^{-c_L b}+e^{-c_L S_y^2}) .
\]
This vanishes at fixed $L,h$, without requiring zero holonomy
on any uninspected neighborhood.
