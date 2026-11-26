# The complete compact-reference Gram bound gains four powers

27 November 2026, UTC. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.  
Original Wilson B08, Issue149 / PR166. Scientific parent:
`e73b5f462ca661f3fee0d7b365915e79d7c921d9`. Inspected main:
`d752d60d42443378ada25f04e6d5d80e5b13b9bc`.

**Result.** The complete positive Gram expression from the preceding
packet, divided by the squared reference current Wronskian, has an
explicit bound of power `N^(-4)` on bounded original `N|m|` windows.
The proof computes the full `S_0,S_0` correlation and both centered
differences. It does not infer an upper Gram bound from a small signed
defect. Its `N^(-4)` power is sharp at zero mass in the fixed-period
compact reference followed by the large-period limit.

Every spatial momentum, all 36 clover-plane pairs, all four spinor and
three color coordinates, both thermal images and the compact harmonic
term remain. The mass-series argument retains every propagator contact.
No interacting spectral gap, infinite-volume clustering theorem or
Yang--Mills mass-gap assertion is used. Original B08 remains open;
accepted Wilson score remains 40.

## 1. Original expression and explicit conclusions

The notation is the original current family and the complete physical
two-source correlator of the
[published Gram theorem](sources/physical_defect_gram.md). A subscript
`0` denotes its fixed-period compact reference, obtained by dividing a
two-current amplitude by `g^2` before taking `g` to zero. In particular,
the new `S_0,S_0` amplitude retains the same open-index two-gluino minor
and two full clover rows as the
[compact identification](sources/compact_ward_root.md), section 1.
Its domination and central-residue calculation apply before contraction
by the source gamma matrices. The different probe transpose is computed
explicitly below; no holonomy is fixed to the identity.

First use

\[
3\mid N,\qquad N\ge15,\qquad t=N/3,\qquad |m|\le1/2592.
\tag{1}
\]

In the existing scalar source-shift notation choose the exact value

\[
\mu^0=\frac{(1+m)-(1+m)^{-1}}2.
\tag{2}
\]

This coefficient depends on the original mass. All its mass derivatives
are included. The complete shifted-divergence norm obeys

\[
\boxed{
N^{10}\sum_{n\ge0}
\frac{\left|\partial_m^n\ell_2\!\left(
\mathcal G_0^{\partial_0^cS_0+\mu^0\chi,
                     \partial_0^cS_0+\mu^0\chi}\right)\right|}
     {n!(4N)^n}
\le10^{34}(1+N|m|)^4 e^{-N|\log(1+m)|/6}.}
\tag{3}
\]

For a specified `M>=0`, strengthen (1) to

\[
3\mid N,\qquad
N\ge10^{17}(1+M)^2e^{M/2},\qquad |m|\le M/N.
\tag{4}
\]

The prior reference theorem proves the signed cap and a strictly
positive current Wronskian on (4). The new complete Gram comparison is

\[
\boxed{\begin{aligned}
0\le{}&
\frac{(c_{2,0}^2-c_{1,0}^2)
\left[c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0})
      -s_{2,0}^2\right]}
{\left(c_{1,0}\partial_0^c c_{1,0}
       -c_{2,0}\partial_0^c c_{2,0}\right)^2}
\le\frac{2\cdot10^{71}(1+M)^4e^{2M}}{N^4}.
\end{aligned}}
\tag{5}
\]

In particular, the fully explicit condition

\[
\boxed{
3\mid N,\qquad N\ge10^{18}(1+M)^2e^{M/2},\qquad |m|\le M/N
}
\tag{6}
\]

makes the ratio in (5) at most `1/[5(1+M)^4]<=1/5<1/4`.
Thus the preceding sufficient Gram comparison is actually verified
for the full compact reference on (6). It was not verified merely
by the preceding signed mixing estimate.

The first two scaled mass derivatives of the full ratio in (5), with
all its numerator and denominator differentiated, are bounded by

\[
\frac{16\cdot10^{71}(1+M)^6e^{2M}}{N^4}
\left[1+4\cdot10^{29}(1+M)e^M\right]
\tag{7}
\]

and

\[
\frac{128\cdot10^{71}(1+M)^6e^{2M}}{N^4}
\left[1+4\cdot10^{29}(1+M)e^M\right]^2,
\tag{8}
\]

respectively. Here scaled means division of the first derivative by
`N` and of the second by `N^2`. These follow from complete coefficient
products and the quotient rule, not differentiation of inequality (5).
No third uniform Gaussian-map derivative is assumed.

## 2. Full supercurrent selfcorrelator

Use the inherited `w,S^2,b,omega_b,omega_f,E,B,G_+,G_-,H,U` from
the [all-period determinant proof](sources/all_period_reference_determinant.md),
equations (4)--(7). At a nonzero spatial momentum, the complete fermion
matrix is

\[
Y=U\gamma_0+iH\sum_j\sin k_j\,\gamma_j
 +(b-\cosh\omega_f)H I.
\tag{9}
\]

For a clover plane matrix `gamma_r gamma_s`, its charge transpose is
its negative. For the supercurrent probe it instead is

\[
C^{-1}(\gamma_r\gamma_s\gamma_0)^TC
=\gamma_0\gamma_r\gamma_s.
\tag{10}
\]

Thus all 36 plane pairs in the supercurrent selfcorrelator have the
spin trace

\[
\operatorname{tr}
\left[\Gamma\gamma_r\gamma_s\gamma_0\,
Y\,\gamma_0\gamma_u\gamma_v\right],
\qquad \Gamma=I,\gamma_0,
\tag{11}
\]

with the original full color-traced curvature covariance multiplying it.
In contrast to the `chi` probe, there is no external minus in (11).
Performing the complete Clifford and color contractions gives, before
the original `N^(-3)` spatial sum,

\[
\begin{array}{c|cc}
\text{sink, probe}&\ell_1&\ell_2\\ \hline
\chi,\chi&12(B-E)(b-\cosh\omega_f)G_+H
 &12[(E+B)G_+U+2B\sinh\omega_bG_-H]\\
S_0,\chi&12(B-E)G_+U
 &12(E+B)(b-\cosh\omega_f)G_+H\\
\chi,S_0&-12(B-E)G_+U
 &-12(E+B)(b-\cosh\omega_f)G_+H\\
S_0,S_0&-12(B-E)(b-\cosh\omega_f)G_+H
 &-12[(E+B)G_+U-2B\sinh\omega_bG_-H].
\end{array}
\tag{12}
\]

The electric--magnetic cross term in the last entry is retained with
its actual opposite sign. Both the table and its probe transpose are
checked in the complete four-spinor algebra. The factor twelve is the
spin trace four times all three colors.

At spatial zero, the full electric and magnetic curvature entries are
`-2/N` and `1/N`. The complete twelve-coordinate trace gives

\[
\left.\ell_2(\mathcal G_0^{S_0,S_0})\right|_{\boldsymbol k=0}
=-\frac{36}{N^4}U(t)
=-\left.c_{2,0}\right|_{\boldsymbol k=0}.
\tag{13}
\]

The exact finite-power images satisfy

\[
\partial_0^c U=-\mu^0(b-\cosh\omega_f)H,
\qquad (\partial_0^c)^2U=(\mu^0)^2U
\quad(\boldsymbol k=0).
\tag{14}
\]

Together with `s_{2,0}=-mu^0 c_{2,0}` in that mode, (13)--(14) make
its contribution to the norm in (3) exactly zero. This cancels the full
harmonic contribution after retaining it. The identity is a finite
rational function of `1+m`, so every mass derivative of it also vanishes.

## 3. Both centered differences and the complete residual

Keep the four products of the two boson and two fermion images. Their
exact shift relations are

\[
\begin{aligned}
G_+(t\pm1)&=\cosh\omega_bG_+(t)
                  \mp\sinh\omega_bG_-(t),\\
G_-(t\pm1)&=\cosh\omega_bG_-(t)
                  \mp\sinh\omega_bG_+(t),\\
H(t\pm1)&=\cosh\omega_fH(t)\mp U(t),\\
U(t\pm1)&=\cosh\omega_fU(t)\mp\sinh^2\omega_fH(t).
\end{aligned}
\tag{15}
\]

In each line the displayed `mp` coefficient follows the shift sign.
These are image identities, not derivatives of estimates. The two
source differences give the negative second difference of (12):

\[
\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0}(t)
=-\tfrac14[
\mathcal G_0^{S_0,S_0}(t+2)-2\mathcal G_0^{S_0,S_0}(t)
+\mathcal G_0^{S_0,S_0}(t-2)].
\tag{16}
\]

All these times lie outside the original clover contact for (1).
The mixed terms in the shifted norm are `2 mu^0 s_{2,0}`. Its complete
nonzero-spatial contribution is therefore

\[
\begin{aligned}
\frac{12}{N^3}\sum_{\boldsymbol k\ne0}\Big\{&
\Big[(E+B)\big(
\sinh^2\omega_b\cosh^2\omega_f
+\cosh^2\omega_b\sinh^2\omega_f
-2\mu^0(b-\cosh\omega_f)\cosh\omega_b+(\mu^0)^2\big)\\
&\hspace{8mm}-4B\sinh^2\omega_b\cosh\omega_b\cosh\omega_f
\Big]G_+U\\
&+2\sinh\omega_b\Big[
(E+B)\cosh\omega_f
 \big(\cosh\omega_b\sinh^2\omega_f
          -\mu^0(b-\cosh\omega_f)\big)\\
&\hspace{8mm}-B\big(
\sinh^2\omega_b\cosh^2\omega_f
+\cosh^2\omega_b\sinh^2\omega_f-(\mu^0)^2\big)
\Big]G_-H\Big\}.
\end{aligned}
\tag{17}
\]

Equation (17), together with the exact zero contribution in (13)--(14),
is the complete requested selfcorrelator. No momentum or plane pair
has been replaced by a leading small-momentum term.

## 4. Exact polynomial cancellation and coefficient budgets

The full clover strengths have the equivalent symmetric expressions

\[
\begin{aligned}
E&=(w+2)\left[2w-\frac{w^2}{2}
                     +\frac12\sum_j(1-\cos k_j)^2\right],\\
B&=4w-w^2-\sum_j(1-\cos k_j)^2
 +\frac12\left[w\sum_j(1-\cos k_j)^2
                    -\sum_j(1-\cos k_j)^3\right].
\end{aligned}
\tag{18}
\]

Substitute (18), `b=1+m+w`, `cosh omega_b=1+w`,

\[
\cosh\omega_f
=\frac{b^2+1+2w-\sum_j(1-\cos k_j)^2}{2b},
\qquad \sinh^2\omega=\cosh^2\omega-1,
\tag{19}
\]

and (2) into the two square brackets of (17). Their denominators are
respectively

\[
8(1+m)^2b^2,\qquad16(1+m)^2b^3.
\tag{20}
\]

Their complete numerators contain respectively 161 and 259 monomials
in `m,w,sum(1-cos k_j)^2,sum(1-cos k_j)^3`. Giving these four scalar
arguments weights 1, 2, 4 and 6, respectively, their minimum weight is
eight. This is an exact polynomial cancellation, checked term by term.
For a more useful global bound, use

\[
0\le w\le6,\quad
0\le\sum_j(1-\cos k_j)^2\le w^2,\quad
0\le\sum_j(1-\cos k_j)^3\le w^3.
\tag{21}
\]

After replacing the last two arguments by these absolute upper bounds,
the minimum spatial powers for mass powers 0 or 1, 2 or 3, and at least
4 are respectively `w^4,w^3,w^2`. Reduce higher spatial powers using
`w<=6`. The exact sums of absolute coefficients in each mass row are:

| Mass power | First bracket numerator | Second bracket numerator |
|---:|---:|---:|
| 0 | 368128 | 2395520 |
| 1 | 834048 | 5772992 |
| 2 | 3436928 | 27796672 |
| 3 | 785920 | 8776544 |
| 4 | 647744 | 9943904 |
| 5 | 37408 | 1223936 |
| 6 | 2240 | 94000 |
| 7 | 0 | 4832 |
| 8 | 0 | 160 |

At coefficient radius `1/(4N)`, both
`1+m-1/(4N)` and `b-1/(4N)` exceed `1/2`. Thus the full absolute
coefficient series of each inverse denominator in (20) is at most two.
Also `|m|+1/(4N)<1`. The three resulting coefficient budgets, ordered
by spatial powers `w^4,w^3,w^2`, are

\[
(2404352,8445696,1374784),
\qquad(16337024,73146432,22533664).
\tag{22}
\]

Consequently the absolute coefficient series of the first bracket in
(17) is at most

\[
10^7\left[w^4+(|m|+1/(4N))^2w^3
                     +(|m|+1/(4N))^4w^2\right],
\tag{23}
\]

and that of the second bracket is at most the same expression with
`10^8` in place of `10^7`. The table checks every monomial of the exact
rational expressions, including all orders generated by the inverse
denominators through their convergent complete coefficient series.

## 5. Complete mass convolution and spatial sum

The pinned [mass-series theorem](sources/reference_mass_jets.md) and
[scalar convolution theorem](sources/reference_transverse_defect.md)
give, including all temporal contacts,

\[
\sum_{n\ge0}\frac{|\partial_m^nU(t)|}{n!(4N)^n}
\le4e^{-t\omega_f/2},\qquad
\sum_{n\ge0}\frac{|\partial_m^nH(t)|}{n!(4N)^n}
\le16N e^{-t\omega_f/2}.
\tag{24}
\]

The second estimate uses the convolution of the two full spinor
inverses with all gamma signs reversed in one factor; its coincident
contact is indispensable. It does not divide by a small scalar spinor
coefficient. For every nonzero original spatial momentum, both boson
images satisfy

\[
G_+\le\frac{2}{\sinh\omega_b}e^{-t\omega_b},\qquad
|G_-|\le\frac{1}{\sinh\omega_b}e^{-t\omega_b}.
\tag{25}
\]

The periodic denominator is retained: `N omega_b>=2` gives its inverse
at most two. The mass gap in the full free Wilson dispersion is
`omega_f>=|log(1+m)|`. Multiplying the complete coefficient series
in (17), (23)--(25), and using `w<=sinh^2(omega_b)/2`, gives the following
six terms before the common spatial sum, `N^(-3)`, and exponential
`exp[-N|log(1+m)|/6-N omega_b/3]`:

\[
\begin{aligned}
&240000000(|m|+1/(4N))^4\sinh^3\omega_b\\
&+120000000(|m|+1/(4N))^2\sinh^5\omega_b
+60000000\sinh^7\omega_b\\
&+9600000000N(|m|+1/(4N))^4\sinh^4\omega_b\\
&+4800000000N(|m|+1/(4N))^2\sinh^6\omega_b
+2400000000N\sinh^8\omega_b.
\end{aligned}
\tag{26}
\]

The all-grid estimates `sinh omega_b<=2|k|` and
`omega_b>=|k|/pi` are the pinned
[signal-window theorem](sources/reference_signal_mass_window.md),
equation (19). On the full centered grid `k=2 pi n/N`, the max-norm
shell has `24j^2+2` sites, with `j<=|n|<2j`. The complete geometric
shell sums therefore give

\[
\begin{array}{c|r}
r&N^r\sum_{\boldsymbol k\ne0}\sinh^r\omega_b e^{-N\omega_b/3}
\text{ is at most}\\ \hline
3&21252931584\\
4&10061611008000\\
5&5557831965081600\\
6&3508782788121722880\\
7&2492136802948516675584\\
8&1966762164543753604300800.
\end{array}
\tag{27}
\]

For the last two rows the needed exact moments are
`sum j^9(2/3)^j=3021538686` and
`sum j^10(2/3)^j=74520313230`. The lower rows are unchanged prior
moments. The bound for row `r` is exactly
`32^r[24 sum j^(r+2)(2/3)^j+2 sum j^r(2/3)^j]`, using `pi<4`.

Since `N(|m|+1/(4N))<=1+N|m|`, substituting (27) into (26) gives

\[
4720395566034104947782451200000000
<10^{34}
\tag{28}
\]

as the coefficient of
`N^(-10)(1+N|m|)^4 exp[-N|log(1+m)|/6]`. This proves (3) for all
periods in (1). No spatial momentum was dropped from the sum.

## 6. From the full positive norm to the full Gram ratio

The actual physical positive source form passes to the fixed-period
compact reference. Its scalar-shift identity gives exactly

\[
\begin{aligned}
&c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0})-s_{2,0}^2\\
&=c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0+\mu^0\chi,
                                    \partial_0^cS_0+\mu^0\chi})
 -(s_{2,0}+\mu^0c_{2,0})^2\ge0.
\end{aligned}
\tag{29}
\]

This keeps both mixed source terms and every original source coordinate.
Both norms and `c_{2,0}^2-c_{1,0}^2` are nonnegative. Thus the numerator
of (5) is bounded above by the complete shifted norm times `c_{2,0}^3`.
The published current coefficient bound is

\[
N^4\sum_{n\ge0}\frac{|\partial_m^n c_{i,0}|}{n!(4N)^n}
\le4\cdot10^9e^{-N|\log(1+m)|/6}.
\tag{30}
\]

On (4), equations (8), (9) and (39) of the preceding
[reference defect proof](sources/reference_transverse_defect.md) give
the unrounded-in-mass floor

\[
c_{1,0}\partial_0^c c_{1,0}-c_{2,0}\partial_0^c c_{2,0}
\ge\frac{99}{1250000N^9}e^{-N|\log(1+m)|}>0.
\tag{31}
\]

Combining (3), (29)--(31), and
`N|log(1+m)|<=(2592/2591)M`, the ratio is at most

\[
\frac{10^{75}}{9801}\,
\frac{(1+M)^4}{N^4}
 e^{(4/3)N|\log(1+m)|}
\le\frac{2\cdot10^{71}(1+M)^4e^{2M}}{N^4}.
\tag{32}
\]

This proves (5)--(6). Positivity is used only for this value bound,
not for its derivatives.

For the response, use the full coefficient product in (29) instead.
The prior mixed-residual series has bound
`10^18(1+N|m|)^3 N^(-7) exp[-N|log(1+m)|/6]`.
Consequently the complete coefficient series of the numerator of (5)
is at most

\[
\frac{2\cdot10^{63}(1+N|m|)^6}{N^{22}}
 e^{-(2/3)N|\log(1+m)|}.
\tag{33}
\]

For example, the two factors are bounded by
`32*10^18 N^(-8) exp[-N|log(1+m)|/3]` and
`5*10^43(1+N|m|)^6 N^(-14) exp[-N|log(1+m)|/3]`.
The subtracted mixed square remains in this estimate.

The exact current identity expresses each centered current derivative
as one `s_i` plus two `tau_i`. The imported complete mass series then
bounds the Wronskian series by

\[
\frac{10^{25}[1+N|\log(1+m)|]}{N^9}
 e^{-N|\log(1+m)|/3}.
\tag{34}
\]

Its ratio to the real floor (31) is at most
`2*10^29(1+M)e^M`. The ratio of (33) to the square of (31) is at
most `4*10^71(1+M)^6 e^(2M)/N^4`.
For a quotient by the square of the Wronskian, the second derivative
has exactly four terms, with coefficients `1,-4,-2,6` multiplying the
second numerator derivative, the first-first product, the second
Wronskian derivative and the square of its first derivative,
respectively. At radius `1/(4N)` the first and second coefficient prices
are 4 and 32 after division by `N` and `N^2`.
These give precisely (7)--(8). All derivatives of (2), all source
products and all mass-convolution contacts are included.

## 7. The four-power gain is sharp at zero mass

This section uses the existing continuum variables of the pinned
compact-reference theorem: `x` runs over all nonzero vectors of
`2 pi Z^3`, `q=|x|`, and `u=t/N`. At zero scaled mass its kernels are

\[
G=\frac{e^{-qu}+e^{-q(1-u)}}{2q(1-e^{-q})},\quad
H=\frac{e^{-qu}-e^{-q(1-u)}}{2q(1+e^{-q})},\quad
U=-\partial_uH.
\tag{35}
\]

Primes below mean the derivative in `u`. The existing function is
`W_u(x)=q^2(GU-G'H)`. At `u=1/3`, it equals the full image expression
in PR81, equation (2), and has strictly negative derivative for every
nonzero `x`.

The weight-eight parts of the first and second numerator quotients
in (17), at zero mass, are exactly

\[
2\left[w\sum_j(1-\cos k_j)^3
 +2w^2\sum_j(1-\cos k_j)^2+w^4\right],
\]

\[
w\sum_j(1-\cos k_j)^3
-\left[\sum_j(1-\cos k_j)^2\right]^2,
\tag{36}
\]

respectively. The full remaining terms have higher weight; their
global bounds are already in (23)--(27). In the next formulas `(0)`
denotes evaluation at zero bare mass, not time zero. Dominated convergence
of the complete spatial sums gives, at `u=1/3`,

\[
\begin{aligned}
&\lim_{\substack{N\to\infty\\3\mid N}}N^{10}
\ell_2(\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0})(0)\\
&=\frac32\sum_{\boldsymbol x\ne0}\Big[
\left(q^8+2q^4\sum_jx_j^4+q^2\sum_jx_j^6\right)GU
-\left(q^2\sum_jx_j^6-\left(\sum_jx_j^4\right)^2\right)G'H
\Big]>0.
\end{aligned}
\tag{37}
\]

This is also the shifted norm because
`mu^0=0` there. The coefficient of `-G'H` is nonnegative by
Cauchy--Schwarz applied to the complete three spatial coordinates;
`G,U,H>0` and `G'<0`. Every nonzero axial momentum already contributes
a strictly positive first term; the complete sum remains present.
The harmonic norm contribution is exactly zero, as proved above.

To check the subtracted mixed square at this order, the exact formula
for `s_{2,0}` and the same complete image bounds give

\[
N^8|s_{2,0}(0)|
\le12288\cdot3508782788121722880
 +2688\cdot5557831965081600
<5\cdot10^{22}.
\tag{38}
\]

Thus its square does not contribute to the limit of `N^14` times
the bracket in (29). The imported full current limits are

\[
N^4c_{1,0}(0)\longrightarrow0,\quad
N^4c_{2,0}(0)\longrightarrow18+48\sum_{\boldsymbol x\ne0}W_{1/3}(\boldsymbol x),
\]

\[
N^5\partial_0^c c_{2,0}(0)
\longrightarrow48\sum_{\boldsymbol x\ne0}W'_{1/3}(\boldsymbol x)<0.
\tag{39}
\]

Consequently `N^4` times the ratio in (5), at zero mass, converges to
the strictly positive value obtained by multiplying the right side of
(37) by

\[
\frac{18+48\sum_{\boldsymbol x\ne0}W_{1/3}(\boldsymbol x)}
{\left[48\sum_{\boldsymbol x\ne0}W'_{1/3}(\boldsymbol x)\right]^2}.
\tag{40}
\]

All sums converge absolutely by the full exponential majorants.
This is an exact positive limit, not an inference from a numerical fit.

## 8. What this establishes for the B08 route

The reference positive Gram comparison really does gain four powers
relative to the squared reference current signal. Its smallness comes
from the full two-source cancellation (17), including the exact mass
factor and harmonic contribution. The preceding small signed defect
did not imply it. Equations (5)--(8) now give both a value supplier and
two complete real mass responses for this positive reference object.

This remains the complete compact reference at each fixed period.
It does not estimate the interacting source-factor error after either
coarse integration, match a shifted bare critical center to this
reference mass window, or provide endpoint signs and trajectory-domain
control. Products of physical amplitudes retain their independent
complete integrations. The common partition cancels from the original
ratio; no additional quantitative partition lower bound is introduced.
Original RC and fixed-output RC' retain their distinct derivatives.

The calculation uses finite kernels, exact source algebra and summable
reference images. It requires no interacting gap or infinite-volume
clustering. B08 remains open; accepted Wilson score remains 40.

Run `python3 -I -B verify_complete_reference_gram.py --check`.
The exact verifier checks the full plane/spinor/color traces, both
source differences, the full polynomial coefficient inventory,
harmonic cancellation, mass coefficients, shell constants, complete
quotient multiplicities and the positive limiting coefficients.
Imported sources are pinned by commit, path, Git blob, byte count and
SHA-256. A separate internal AI review is required.
