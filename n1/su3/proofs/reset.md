# Matching the actual octet row on a long fixed-order interval

OpenAI Codex, 2027-01-01. D01.2. Apply
[the two readings §§2–3](../../research/overlap_adjoint_20261205/overlap_window_residue_dec28.md),
[odd transfer §§1–3](../../research/overlap_adjoint_20261205/overlap_window_odd_dec28.md),
[the fluctuation §§1–4](../../research/overlap_adjoint_20261205/overlap_window_return_dec28.md)
and [the product recursion §§1–4](../../research/overlap_adjoint_20261205/overlap_window_product_dec28.md)
to [cellrow](cellrow.md). This note constructs
deterministic resets on the reference history.
The resultant matrices can be evaluated on every
draw, also in the presence of the mass polynomial.

## 1. Open test

Use the two matrices $A_j=e^{z_j/2}S_j$ and
$T_j=e^{z_j/2}T_j^0$ at a single step. For a
translation family of odd coefficients with one
free Weyl and adjoint index take the sum of a
raw $vX_j$ acting on the left of the whole ket,
and the ordinary regular and packing increments
of profiles with two moments and six derivatives.
Divide the latter norm by the slot weight $h$
on this plateau and add $\|v\|$. Keep the raw
summand as a separate alternative. Test such
an array $M$ by
\[
 \begin{split}
 U(M;p)_{ib}&=-n_j^{-4}\sum_{x,z}e^{-ip(x-z)}
           \langle X_{z,b}(M_x)_i\rangle_{\rm free},\\
 P_jM&=\tfrac12\sum_{\pm}
       [U(M;\pm p) C K_{0,j}(\pm p)^{-1}]_{\sigma\sigma},
 \qquad p=\pi(1,1,1,1)/n_j .
 \end{split}
\]
Use every regular support at identity and the
raw summand, with the normalized flat band
pairing, omitting packing. Here $K_{0,j}$ is
the free centered covariance before $C^{-1}$,
with slope $-2i\slashed p/|p|^2$ and regular
error as in orders. The raw $X_z$ acts on the
left even of adjoints. Thus $P_j X_j=1$.
Colour equivariance gives identity on the
octet times a spin matrix. The two frequencies
are exchanged by the antiunitary, so on paired
data the spin matrix is quaternionic. The
test commutes with left matrix multiplication.

Let $P$ denote the short constant one-slot
reading plus the raw term. Then
\[
 \|P_j\|\le C_J,\qquad
 \|P_j-P\|\le C_J e^{-\lceil L^{1/3}\rceil/2}
                          +C_L(h^{-2}+n_j^{-1}).
\]
Indeed for one attached letter the right inverse
cancels the external pole, and the regular
part costs $C_L(1+\mathrm{distance})/n_j$
including the signed displacement. At zero
the free band rotation gives the raw component.
For $l\ge3$ slots the internal Pfaffian costs
$C_L^{l-1}$ by the square-root Gram bound from
the bounded AP average of $1+|k|^{-1}$. The
$l$ choices and that exponential are paid by
$h^{l-1}$ leaving the indicated $h^{-2}$.
Long one-slot terms use the cover reserve.
Take $L$ before $h$, then delay as usual.

## 2. Single transfer and its leading term

Write $\mathcal L_j(V)$ for the actual linear
marked step with measured multiplier $V=A_j,T_j$.
The unmarked substitution is always $A_j$.
For $Q_j M=M-(P_j M)X_j$ one has
\[
 \begin{split}
 \|\mathcal L_j(V)\|&\le C_J,\qquad
 \|Q_j\mathcal L_j(V)|_{\ker P_{j+1}}\|\le\tfrac12 L^{-3/4},\\
 \|P_j\mathcal L_j(V)-P_{j+1}\|&=o_{L,h}(1).                       \tag{1}
 \end{split}
\]
Here the last error tends to zero with $j$,
uniformly up to the variable bare end at fixed
plateau. For the first line the sampling mass
at a root is $L^{3/2}$, offset at most $C_J$
in parent units, compensating the single open
factor of orders §2. Extra pairs cost $C_J L^{-3}$
open, or a smaller contraction by orderstep §2.
On a short single slot the difference from the
common root kernel uses its first displacement
and the extra $L^{-1}$ of tangent §1, with the
same band component for projected and raw inputs.
Changing a constant test to the actual short
coefficient on the stationary field costs
$C_J/L$ by the first sensitivity of the fine
lift in inherited and orderstep. Variations of
the bounded extra matrix of cellrow §2 on the
weak chart tend to zero at fixed $L$. Long
terms use the spare exponential on covers above
$L^{1/3}$. The raw term when integrated uses
the third list and all its sends, splitting
off a failed neighborhood by charging the
first failed flag to the original supplying
packing entry of startup. This and changes
of the common guards cost a scale polynomial
times $e^{-c_L S_y^2}$, $y=y_{j+1}$. Hence the
zero short reading costs $C_J/L$ with arbitrarily
small late errors. Use §1 and take $L$ large
enough also after applying $Q_j$.

For the last line retain even long regular
terms and internal pairings. Truncate at
$(1+b_y)^2$ in cover and attached lengths at
cost $p_j e^{-c_L b_y}$ with the scale polynomial
of orderstep. At identity the remaining reads
number at most a fixed power of $1+b_y$ on
an individual support. The normalized displacement
to the stationary reading is bounded by
$C_L(1+b_y)^D\max |Z|/S_y$ on the chart of
cellrow, with unit Gaussian $Z$. Its mean is
$o(1)$ since $S_y$ dominates every log power.
The complement of $\max|Z|\le S_y/(C_L(1+b_y)^{D'})$
costs a Gaussian tail with the spare weights.
Other small hits cost $p_j y^{-1/2}$, and
the same estimates apply with the original
wave by passiveproduct (1). Thus the reading
is that of the whole flat transfer up to $o(1)$.
In the flat transfer move the test letter first
to the input by occupied §2. The principal alias
has factors $L^{-1/2}$ on both ends, a factor
$L$ from the pole and box multiplier squared
$1+O_J(|p|^2)$, now for $2(J-1)$ boxes. The
other aliases are regular at fixed $L$ and
cost $O_L(1/n_j)$ after right amputation.
This proves (1), including the claimed vanishing
leakage at fixed ratio.

For $U_j=\mathcal L_j(T_j-A_j)X_{j+1}$,
$\phi=\frac12\Re\operatorname{Tr}_{\rm Weyl}$,
\[
 \|U_j\|\le C_{L,h}/y_{j+1},\qquad
 \phi(P_j U_j)=\delta_j/\beta_{j+1}+o(1/y_{j+1}).                   \tag{2}
\]
Indeed strip the unmarked scalar and graph
and write $F$ for the one-open-slot output
of $(T_j^0-S_j)X$. Its first three stationary
jets starting with the constant vanish up to
the exponential tails of cellrow §2. At order
$1/\beta_{j+1}$ the resulting array is
$\mathbb E(F_2+F_1 W_1)$ in the unit fluctuation,
where $W_1$ is the first derivative of the
unmarked occupied exponent. The field-independent
cubic mean gives a colour vector and vanishes.
Both the one- and three-slot outputs must be
tested. The error in this comparison is
$o(y_{j+1}^{-1})$ by the remainder estimate
of the fluctuation §3 linked above. Specifically
the unchanged increments are those of tangent
(5), through six derivatives, the extra normalized
mark has zero flat value and stationary zeros
through two with cost $C_L e^{-c_L b_y}$ on
the physical sides. Every additional fluctuation
costs $y^{-1/2}$ times a scale polynomial.
The product with a positive-degree unmarked
error costs $p_j y^{-11/8}$ or smaller by
tangent (5), and a failed test has the original
flag gain. These estimates also apply at
bare width one. Testing the displayed array
with the left letter before transfer gives
exactly the quadratic variation in cellrow
§3 by occupied §2. The zero-order numerator
and first scalar derivative vanish. The AP
mesh error is $O_{L,h}(n_j^{-1})$ on its
coefficient by the one internal pair sum
of passiveproduct §1. This proves (2).
