# Full physical coupling response at the original separated-current cut

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/thermal_interference`.
Task `cliff40-15`, Issue 149, PR 166.
Scientific input: `6e6b8a885167a7d4005d531344b4b8f713c34380`,
tree `617f744c8dca0d1aa236b9e6aa60b06c1cebfdd2`.

This note computes the physical beta derivative of the complete
electric-plus-magnetic current norm. It retains the original two
thermal arcs, the potential, the canonical density, every spinor
row and the partition function. It identifies the terms that would
have to accompany a response argument for the ordered electric
remainder. It proves no small relative remainder bound and changes
no score, criterion, weight, assessment or ledger.

Use exactly `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and
`beta>=4`. Every beta derivative below keeps N and m fixed. The
original source dictionary and all Haar and Fock variables remain.
The scalar potential is
`v=exp[-beta sum_p(1-tr(U_p)/2)]`, where this sum contains all
`3N^3` spatial plaquettes. The canonical density and the original
clover source coefficients have no explicit beta dependence.

## 1. The physical transfer derivative

In the original kinetic presentation, ordinary differentiation gives

\[
\begin{aligned}
T&=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},\\
\partial_\beta T
&=\frac12\{\partial_\beta\log K,T\}
-K^{1/2}\left[\sum_p\left(1-\frac12\operatorname{tr}U_p\right)\right]
 vF_m^{\mathrm{can}}K^{1/2}.
\end{aligned}
\tag{1}
\]

The derivative of the complete product K is the sum over every
original spatial bond. Since there are exactly `3N^3` bonds,

\[
\begin{aligned}
&\partial_\beta T-3N^3(\partial_\beta\log\lambda_0)T\\
&=\frac12\left\{
\sum_e\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right],T\right\}\\
&\quad-K^{1/2}\left[\sum_p\left(1-\frac12\operatorname{tr}U_p\right)\right]
vF_m^{\mathrm{can}}K^{1/2}.
\end{aligned}
\tag{2}
\]

In particular, centering the kinetic eigenvalues does not remove
the spatial potential derivative. The braces in (2) are not a
positive map on all positive operators: their factors need not
commute.

For each complete one-density source, with its original coherent
annihilation or creation order, the same calculation gives

\[
\begin{aligned}
&\partial_\beta\!\left[
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
-3N^3(\partial_\beta\log\lambda_0)
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\\
&=\frac12\left\{
\sum_e\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right],
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}
\right\}\\
&\quad-K^{1/2}\left[\sum_p\left(1-\frac12\operatorname{tr}U_p\right)\right]
vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}.
\end{aligned}
\tag{3}
\]

Every Haar generator commutes with the full kinetic score sum in
(3). It does not commute with the displayed density or spatial
potential.

## 2. The full marked-current response

The inherited exact current has the following full middle:

\[
\begin{aligned}
T_{\chi_a}=T^{1/2}\Biggl[
&K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}\\
&+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}
\right\}\Biggr]T^{1/2}.
\end{aligned}
\tag{4}
\]

Here `D_i^j=L_(x,i)^j+R_(x-e_i,i)^j` is exactly the original
incoming-plus-outgoing derivative. The electric marked current
`T_(chi_a^E)` is the second term of (4), including both outer
half-powers. Write no separate source approximation when
differentiating (4).

For clarity, the next formula displays the derivative of the entire
bracket in (4), before differentiating its two outer half-powers:

\[
\begin{aligned}
&\partial_\beta\Biggl[
K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}
\Biggr]\\
&=\frac12\Biggl\{
\sum_e\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right],\\
&\hspace{17mm}
K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}
\Biggr\}\\
&\quad+3N^3(\partial_\beta\log\lambda_0)
\Biggl[
K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}
\Biggr]\\
&\quad-\frac1{\beta^2}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}\\
&\quad-K^{1/2}\left[\sum_p\left(1-\frac12\operatorname{tr}U_p\right)\right]
vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}\\
&\quad-\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,
K^{1/2}\left[\sum_p\left(1-\frac12\operatorname{tr}U_p\right)\right]
vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}.
\end{aligned}
\tag{5}
\]

The last line differentiates the potential and the whole electric
source in its original order. Expanding that line would also
differentiate the potential with the original Haar generator; it
cannot be replaced by multiplication of the electric middle by
the potential sum.

The derivative `partial_beta T_(chi_a)` consists of (5) between
the two original outer half-powers, plus both outer derivatives:

\[
\begin{aligned}
& (\partial_\beta T^{1/2})
\Biggl[
K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}
\Biggr]T^{1/2}\\
&+T^{1/2}
\Biggl[
K^{1/2}vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]K^{1/2}
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right\}
\Biggr](\partial_\beta T^{1/2}).
\end{aligned}
\tag{6}
\]

Thus the physical derivative contains the full magnetic response,
all pairs of a kinetic bond and an electric bond, the potential
response, the explicit derivative of `1/beta`, and (6).
The native ordered-score remainder contains only the kinetic
response of each outgoing or incoming electric term to that same
bond. The distinct-bond terms in (5) do not vanish when the
`lambda_0` normalization is centered.

## 3. Both original thermal arcs and the partition function

The Hilbert--Schmidt pairing means `tr(A^dagger B)` on the full
physical input space. Retain every spinor output. The positive
quantity being differentiated is exactly

\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2,
\qquad t=N/3.
\tag{7}
\]

The current in (7) is `T_(chi_a^E)+T_(chi_a^B)` before the
square. Therefore both interference terms remain in (7) and its
derivative. No positive law for an absolute fermion source is
inserted.

Ordinary differentiation of (7), and cyclic differentiation of
`Z_N=tr_phys T^N`, give the exact relative response

\[
\begin{aligned}
\partial_\beta\log c_2(t)
={}&\frac{2\operatorname{Re}\displaystyle\sum_a
\Biggl\langle
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2},\\
&\qquad
(\partial_\beta T^{(t-2)/2})T_{\chi_a}T^{(N-t-2)/2}
+T^{(t-2)/2}(\partial_\beta T_{\chi_a})T^{(N-t-2)/2}\\
&\qquad
+T^{(t-2)/2}T_{\chi_a}(\partial_\beta T^{(N-t-2)/2})
\Biggr\rangle_2}
{N^3 Z_Nc_2(t)}\\
&-\frac{N\operatorname{Tr}_{\mathrm{phys}}
\left[T^{N-1}(\partial_\beta T)\right]}{Z_N}.
\end{aligned}
\tag{8}
\]

In (8), (1), (5), and (6) are substituted without moving a score
through the complete source. The last term is the partition
response. It is not a replacement of either numerator by an
unmarked trace bound.

## 4. Fractional powers, domains, and absence of tangent positivity

For an original positive integer power, the derivative is exactly
the finite product rule

\[
\partial_\beta T^k
=\sum_{q=0}^{k-1}T^q(\partial_\beta T)T^{k-1-q}.
\tag{9}
\]

Here k is only the integer power being differentiated; (9) will
be applied to the original thermal powers. Because `N=3t`, the
right power in (8) is always the integer `t-1`. When t is even,
the left power is also an integer and (9) applies to both arcs.
When t is odd, the exact derivative of the original left arc is

\[
\begin{aligned}
\partial_\beta T^{(t-2)/2}
={}&\sum_{q=0}^{(t-5)/2}
T^q(\partial_\beta T)T^{(t-4)/2-q}
+T^{(t-3)/2}(\partial_\beta T^{1/2}).
\end{aligned}
\tag{10}
\]

The square-root derivative is the weak derivative on the original
smooth domain. Its resolvent formula is

\[
\partial_\beta T^{1/2}
=\frac1\pi\int_0^\infty
s^{1/2}(T+sI)^{-1}(\partial_\beta T)(T+sI)^{-1}\,ds.
\tag{11}
\]

The integration variable s is positive. To prove (11), start with
the scalar identity
`sqrt(x)=pi^(-1) integral_0^infinity s^(-1/2) x/(x+s) ds`
for `x>0`, apply its functional calculus, and differentiate the
resolvent product. The derivative of `T(T+sI)^(-1)` is
`s(T+sI)^(-1)(partial_beta T)(T+sI)^(-1)`. This gives (11)
without a spectral restriction. The full positive transfer has
zero kernel; its accumulation of eigenvalues at zero does not
license a bounded inverse.

Only the thermally sandwiched uses of (11) are required here.
At fixed finite N and on a compact beta interval in `(0,infinity)`,
the complete kinetic convolution and all derivatives in (1) and
(3) are smoothing, and the canonical Fock space is finite. Thus
`partial_beta T` is bounded and trace class. Multiplying (11)
on either side by any power `T^k`, `k>=1`, makes the integral
converge in operator norm: near zero the weighted resolvent is
bounded while the other resolvent costs `1/s`, leaving an
integrable `s^(-1/2)`; at infinity both resolvents give an
integrable `s^(-3/2)`. With another positive smoothing power,
the same argument gives trace convergence. The actual arc powers
are at least five and eleven. The left outer derivative in (6)
has the original left arc immediately on its left; the right outer
derivative has the original right arc immediately on its right.
Thus all uses of (11) in (8), including both terms in (6), retain
the required adjacent powers. No estimate
of a separately unweighted square-root derivative is asserted.

Equations (9)--(11) preserve every fractional power for odd N.
They also show why an entrywise positive scalar divided difference
does not supply the missing positive response form. For the
already sufficient example of the square power, its divided
difference on two positive values x and y has the matrix

\[
\begin{pmatrix}2x&x+y\\x+y&2y\end{pmatrix},
\qquad
4xy-(x+y)^2=-(x-y)^2.
\tag{12}
\]

For distinct x and y that determinant is negative. Consequently
positive scalar entries do not imply a positive matrix multiplier.
In particular, the long-power derivatives in (8) cannot be given
a sign from the positivity of their scalar divided differences.
This calculation is a functional-calculus warning, not a
replacement model or a restriction of the Wilson Hilbert space.

## 5. Exact cancellation of the centered kinetic scale

The complete marked current (4) contains two kinetic transfer
scales: its middle is degree one in K and the two outer
half-powers have total degree one. Accordingly, replacing the
transfer tangent in (8) by

\[
\partial_\beta T-3N^3(\partial_\beta\log\lambda_0)T
\tag{13}
\]

requires replacing the marked-current tangent by

\[
\partial_\beta T_{\chi_a}
-6N^3(\partial_\beta\log\lambda_0)T_{\chi_a}.
\tag{14}
\]

The left and right arc tangents acquire their own scalar
subtractions, with coefficients respectively
`3N^3(t-2)/2` and `3N^3(N-t-2)/2`, multiplied by
`partial_beta log lambda_0`. The complete column subtraction is
therefore exactly

\[
3N^3\left(\frac{t-2}{2}+2+\frac{N-t-2}{2}\right)
(\partial_\beta\log\lambda_0)
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
=\frac{3N^4}{2}(\partial_\beta\log\lambda_0)
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}.
\tag{15}
\]

Twice the real pairing in (8) consequently changes by
`-3N^4 partial_beta log lambda_0`. The partition derivative
changes by the identical scalar because its transfer degree is N.
The two changes cancel exactly. This proves that centering the
complete kinetic scale preserves (8), provided (13)--(15) and
the partition subtraction are all retained. Centering only the
one-density primitive would not give this cancellation.

## 6. Independent consistency with the original signed finite integral

This independent identity was supplied by `/root/ordered_symbol`.
Use the original timeslice sum `chi_t=sum_vec_x chi(t,vec_x)` and
the original point probe `chi(0)` at the origin. The inherited
spinor readout is `ell_2(mathcal G)=tr(C gamma_0 mathcal G)`;
in particular
`c_2(t)=ell_2(<chi_t chi(0)^T>_m)`.

The original source chi is independent of beta before transfer
placement. The canonical field normalization depends on m, which
is fixed here. Moreover,
`S_W/g^2=beta sum_p(1-tr(U_p)/2)`, now with the sum over all
`6N^4` four-dimensional plaquettes. Direct differentiation of
the original finite signed integral therefore gives

\[
\begin{aligned}
\partial_\beta\log c_2(t)
={}&-
\frac{\ell_2\!\left(
\left\langle
\chi_t\chi(0)^T
\sum_p\left(1-\frac12\operatorname{tr}U_p\right)
\right\rangle_m\right)}{c_2(t)}\\
&+\left\langle
\sum_p\left(1-\frac12\operatorname{tr}U_p\right)
\right\rangle_m .
\end{aligned}
\tag{16}
\]

The sum in (16) is different from the spatial sum in (1)--(5):
it also includes every temporal plaquette. Differentiating the
unnormalized current numerator inserts minus that full sum;
differentiating its partition denominator supplies the second
term in (16). The complete transfer representation of the same
integral proves that (8) and (16) agree, including the explicit
inverse beta and polar-placement derivatives in the transfer
expression.

Both copies of chi in (16) remain `chi^E+chi^B`, in their
original fermionic order. Their full electric/magnetic
interference and the signed Majorana measure remain. Neither
inserted expectation is replaced by an absolute-source
probability law. In particular, (16) is a relative response
identity, not a bound on its signed current-inserted numerator.

## 7. The remaining relative estimate

The sibling ordered-identity calculation identifies the native
score terms as same-bond centered kinetic source tangents plus
complete source double commutators. Equations (1)--(16) determine
precisely what is added when those tangents are placed in a
physical full-current beta response: distinct-bond electric
terms, the complete magnetic response, the potential derivative,
the explicit derivative of `1/beta`, both outer half-powers,
both original thermal arcs, and the partition response.

No sign or vanishing bound for that full response, or for the
compensating terms, follows from the positive norm (7).
In particular, (8) is an exact current-relative identity, not a
bound for the complete ordered electric remainder divided by
`N^3 Z_N c_2(N/3)`. The signed source and interference remain in
the unresolved pairing. No original physical numerator sign,
admissible tuned mass or `N mathfrak m_N -> 0` conclusion is proved.

## Immutable dependencies and attribution

1. `../../b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (3), (10)--(13): complete kinetic source placement,
   both coherent orders, and the original thermal denominator.
2. `../../b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1)--(5), (16), and (19)--(23): complete canonical
   normalization, adjoint relation, and the scope of the existing
   same-current moment estimates.
3. `../../b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md`,
   equations (9)--(11): exact complete ordered remainder and the
   original complete-current norm.
4. The distinct `/root/ordered_symbol` author supplied the local
   same-bond tangent and adjoint-Casimir identities. This note
   supplies the full physical coupling derivative and the two-arc
   response, without counting either identity as a remainder bound.
5. `../../b08_ordered_current_20261129/physical/inputs/original_condition.md`,
   sections 1--2: original timeslice sum, point probe and
   complete spinor readout used in (16).
6. `../../b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (1), (3)--(5): gauge normalization and original
   beta-independent canonical source. `/root/ordered_symbol`
   supplied the signed-integral consistency identity (16).

`verify_physical_beta_response.py` checks four exact groups: the
complete noncommutative product rule, both symbolic thermal-arc
parities, the full kinetic-scale cancellation, and every full-norm
derivative placement with both interference terms. Its formal
operator words are arbitrary complete insertions. It does not
evaluate the interacting integral or prove a relative bound.
