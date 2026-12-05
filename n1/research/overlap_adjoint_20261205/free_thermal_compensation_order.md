# Three physical masses are necessary for a bounded free ultraviolet comparison

Task `overlap-adjoint-20261205`, Issue #305, adjoint overlap C14.
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.
Human operator: Li Botao. Author: OpenAI GPT-6 Astra Pro,
agent `/root/closure_independent`. Date: 5 December 2026 (Asia/Shanghai).

Use the complete identity-link thermal operator and its positive Pfaffian
from [free_anchor.md](free_anchor.md). The physical mass and same-field
products are exactly those in
[compensated_physical_mass.md](compensated_physical_mass.md):
`m=1/N`, `G_2=p_m^2/p_{sqrt(2)m}`, and
`G_3=p_m^3 p_{sqrt(3)m}/p_{sqrt(2)m}^3`. All four lattice extents equal
the even integer `N>=32`. The three spatial directions are periodic and
the temporal direction is antiperiodic. All `12N^4` original spin/color
coordinates are retained.

At the identity-link field the following explicit bounds hold:

\[
\boxed{
 \left|\log\frac{G_2(1)}{p_0(1)}
             -\frac6{\pi^2}\log N\right|\le6\,000\,000,
 \qquad
 0\le\log\frac{G_3(1)}{p_0(1)}\le221\,184.
}
\tag{1}
\]

In particular,

\[
 \lim_{\substack{N\to\infty\\N\ {\rm even}}}
 \frac{\log[G_2(1)/p_0(1)]}{\log N}=\frac6{\pi^2}>0.
\tag{2}
\]

The two-mass comparison already has an unbounded ultraviolet cost on the
original free thermal background. Three masses are the least order in
this binomial family that removes that cost: the one-mass factor also
diverges, since `1+v >= (1+v)^2/(1+2v)` at every `v>=0`, hence
`G_1(1)>=G_2(1)`. These are fixed-field
statements, not bounds on the interacting gauge expectation.

## 1. Uniform control of the complete free symbol

Choose momentum representatives in `[-pi,pi)`, with the temporal
half-spacing shift. Let `u(p)` be the squared overlap singular value in
the free-anchor formula. The exact Wilson norm in that formula gives

\[
 1\le
 \left[-1+\sum_\mu(1-\cos p_\mu)\right]^2
       +\sum_\mu\sin^2p_\mu
 =1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu).
\tag{3}
\]

When `sum_mu(1-cos p_mu)<1`, the free-anchor argument gives
`u(p)>=sum_mu(1-cos p_mu)/2`. Since
`1-cos p_mu>=2p_mu^2/pi^2` on the chosen representatives, this is at
least `|p|^2/pi^2`. In the other case `u(p)>=1/2`, and
`|p|^2<=4pi^2`. Thus the single bound

\[
 u(p)\ge\frac{|p|^2}{8\pi^2}>0
\tag{4}
\]

holds at every thermal momentum. Put `v(p)=N^{-2}(1-u(p))/u(p)`, as
in the original single-mode compensated formula. The temporal seam
implies `|p|>=pi/N`, so `0<=v(p)<=8`.

For `|p|<=1/4` Taylor's formula with its elementary cosine remainder gives

\[
 \frac{|p|^2}{2}-\frac{|p|^4}{24}
 \le\sum_\mu(1-\cos p_\mu)\le\frac{|p|^2}{2}.
\]

The sum of the six pair products in (3) is at most three eighths of
the square of the sum of its four nonnegative entries. Consequently the
square root in (3) lies between `1` and `1+3|p|^4/32`.
Insert both estimates into the exact formula for `u(p)` to obtain

\[
 -\frac{|p|^4}{48}
 \le u(p)-\frac{|p|^2}{4}
 \le\frac{3|p|^4}{64}.
\tag{5}
\]

For clarity, the difference equals one half of
`sum_mu(1-cos p_mu)-|p|^2/2`, plus
one half of `1-sum_mu(1-cos p_mu)` times one minus the inverse square
root in (3). The second term is nonnegative in this small ball and at
most `3|p|^4/64`, proving both sides of (5).
In particular `|p|^2/5<=u(p)<=|p|^2/3`, and elementary subtraction gives

\[
 \left|\frac{[1-u(p)]^2}{u(p)^2}-\frac{16}{|p|^4}\right|
 \le\frac{32}{|p|^2},\qquad |p|\le\frac14.
\tag{6}
\]

One explicit verification uses
`|u(p)-|p|^2/4|<=|p|^4/16`. It bounds
`|u(p)^{-2}-16|p|^{-4}|` by `175/(12|p|^2)` and bounds
`2u(p)^{-1}+1` by `11/|p|^2`; their sum is less than the right side
of (6).

## 2. A bounded logarithmic error without deleting high momenta

The exact two-mass scalar factor is

\[
 \frac{g(u)}u=\frac{(1+v)^2}{1+2v}
             =1+\frac{v^2}{1+2v}.
\]

For `0<=v<=8`, integrating the inequality
`0<=y-log(1+y)<=y^2/2` gives directly

\[
 0\le v^2-\log\left(1+\frac{v^2}{1+2v}\right)
 \le 2v^3+\frac{v^4}{2}\le6v^3.
\tag{7}
\]

The full Pfaffian has exponent three at every momentum, not one. Thus
the difference between `log[G_2(1)/p_0(1)]` and
`3N^{-4}sum_p[1-u(p)]^2/u(p)^2` has absolute value at most
`18sum_p v(p)^3`.

Use the thermal half shift `(0,0,0,1/2)` in the momentum integer lattice.
At radii `2^l`, `l>=0`, the number of shifted lattice points in the ball
is at most

\[
 2^{l+1}(2^{l+1}+1)^3\le54\,2^{4l}.
\]

There are no shifted points of norm less than `1/2`. On the shells
`2^{l-1}<=|n+(0,0,0,1/2)|<2^l`, summing the inverse sixth powers
therefore gives at most

\[
 \sum_{l=0}^{\infty}54\,2^{4l}\,2^{6-6l}=4608.
\tag{8}
\]

Equation (4) now yields `sum_p v(p)^3<=8*4608=36864`, including the
entire Brillouin zone. The error in (7) after the complete mode product
is at most `663552`. For the three-mass factor, the exact integral
identity (3) of the earlier compensated-mass note gives
`0<=log[g(u)/u]<=2v^3`. Its full mode product consequently satisfies
the second bound of (1), since `3*2*36864=221184`.

## 3. The exact four-dimensional logarithmic coefficient

On the small momentum ball the error (6), multiplied by `3N^{-4}` and
summed, is at most six. Indeed the same shells give, for every radius
at least one, an inverse-square sum at most `1152` times its radius
squared. At radius `N/(8pi)` this implies

\[
 N^{-4}\sum_{|p|\le1/4}|p|^{-2}\le\frac9{2\pi^4},
 \qquad
 3\cdot32\cdot\frac9{2\pi^4}<6.
\tag{9}
\]

Outside that ball, (4) bounds the remaining contribution by
`49152pi^4<5000000`, since there are exactly `N^4` momenta. The only
unbounded term left is therefore

\[
 48N^{-4}\sum_{|p|\le1/4}|p|^{-4}
 =\frac3{\pi^4}
   \sum_{|n+(0,0,0,1/2)|\le N/(8\pi)}
          |n+(0,0,0,1/2)|^{-4}.
\tag{10}
\]

Here is an explicit integral comparison for the last sum. Tile Euclidean
four-space by unit cubes centered on the shifted integer lattice. Within
a cube whose center has norm at least two, the distance to the center is
at most one; hence the absolute error between the inverse fourth power
at the center and its cube integral is at most `128` times the inverse
fifth power at the center. The shells used above, restricted to norm at
least two, bound the sum of these inverse fifth powers by `864`.
The resulting total error is at most `110592`.

For `N/(8pi)>=4`, the union of cubes whose centers lie between radii
two and `N/(8pi)` contains the annulus between radii three and
`N/(8pi)-1` and is contained between radii one and `N/(8pi)+1`.
The spherical area is `2pi^2`; integrating the inverse fourth power
over these annuli differs from `2pi^2 log[N/(8pi)]` by at most forty.
The centers of norm less than two contribute at most eight thousand.
For `1<=N/(8pi)<4`, directly bounding the number of centers by `5832`
and their inverse fourth powers by sixteen gives the same conclusion
with room to spare. In both cases,

\[
 \left|
   \sum_{|n+(0,0,0,1/2)|\le N/(8\pi)}
       |n+(0,0,0,1/2)|^{-4}
       -2\pi^2\log\frac{N}{8\pi}
 \right|\le120000.
\tag{11}
\]

The difference between (10) and `(6/pi^2)log N` is consequently at
most `4500`. Adding the three errors already proved gives

\[
 663552+6+5000000+4500=5668058<6000000,
\]

which proves the first bound in (1) and then the exact limit (2).

## Scope

This calculation selects the least compensated mass order compatible with
a cutoff-uniform comparison even before gauge integration. It does not
bound the expectation (12) in
[compensated_mass_sharp_constants.md](compensated_mass_sharp_constants.md).
The original same-field physical expectation remains the missing C14
supplier; C18 still needs the complete scale induction. No milestone
credit is claimed for this fixed-field theorem.

Signed: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
