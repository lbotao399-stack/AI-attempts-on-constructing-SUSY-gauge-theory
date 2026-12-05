# An explicit all-volume free thermal Pfaffian lower bound

Author: GPT-6 Astra Pro, agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

This note concerns only the identity-link background of the complete overlap
regulator defined in this packet. It gives an explicit free volume rate and
a thermal normalization anchor. It is not a bound for the interacting gauge
integral or for any complete refinement history.

Use the literal donor normalization and the orientation fixed in
[measure_and_chiral.md](measure_and_chiral.md). The temporal extent `N_0` is
even and at least two; the spatial extents are at least two. The number of
sites is `|Lambda|`, and `|Lambda|/N_0` is the number of spatial momentum
triples. Momenta and matrices retain the notation of the measure note, with
`p_4` the temporal momentum:

\[
p_j=\frac{2\pi n_j}{N_j}\quad(j=1,2,3),\qquad
p_4=\frac{(2n_4+1)\pi}{N_0}.
\]

## 1. The exact free Wilson norm and overlap singular value

At trivial links the donor's Hermitian Wilson kernel has square

\[
H(p)^2=
\left\{\left[-1+\sum_{\mu=1}^4(1-\cos p_\mu)\right]^2
       +\sum_{\mu=1}^4\sin^2p_\mu\right\}1_4.
\]

Expand every term using
`sin^2 p=2(1-cos p)-(1-cos p)^2`:

\[
\begin{aligned}
&\left[-1+\sum_\mu(1-\cos p_\mu)\right]^2
    +\sum_\mu\sin^2p_\mu\\
&=1-2\sum_\mu(1-\cos p_\mu)
  +\sum_\mu(1-\cos p_\mu)^2
  +2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\\
&\qquad+2\sum_\mu(1-\cos p_\mu)
  -\sum_\mu(1-\cos p_\mu)^2\\
&=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu).
\end{aligned}
\]

There are six unordered pairs and `0<=1-cos p_mu<=2`, hence

\[
1\le H(p)^2\le49
\]

as scalar operator bounds. This free improvement uses commuting translations;
the interacting bound `||H||<=13` is not changed.

The complete overlap matrix obeys

\[
\mathrm{overlap}(p)^\dagger\mathrm{overlap}(p)
=\frac12\left[
1+\frac{-1+\sum_\mu(1-\cos p_\mu)}
 {\sqrt{[-1+\sum_\mu(1-\cos p_\mu)]^2+
                  \sum_\mu\sin^2p_\mu}}
\right]1_4.
\]

If the numerator `-1+sum_mu(1-cos p_mu)` is nonnegative, its scalar value is
at least `1/2`, and therefore at least `sin^2(p_4)/4`.

If the numerator is negative, division by the displayed square root, which
is at least one, increases that numerator. In that case the scalar value
is bounded below by

\[
\begin{aligned}
\frac12\left[1-1+\sum_\mu(1-\cos p_\mu)\right]
&=\frac12\sum_\mu(1-\cos p_\mu)\\
&\ge\frac{1-\cos p_4}{2}\\
&\ge\frac{(1-\cos p_4)(1+\cos p_4)}4
 =\frac{\sin^2p_4}{4}.
\end{aligned}
\]

Thus both cases give the same exact all-momentum estimate:

\[
\boxed{\mathrm{overlap}(p)^\dagger\mathrm{overlap}(p)
       \ge\frac{\sin^2p_4}{4}\,1_4.}
\]

Even temporal extent ensures `sin p_4` is nonzero at each allowed momentum.
This proves strict invertibility at the free thermal field without a mass.

## 2. The complete single-Majorana determinant multiplicity

At each momentum the four-spin overlap eigenvalues are

\[
\frac12\left[
1+\frac{-1+\sum_\mu(1-\cos p_\mu)
       \mathbin{\pm}i\sqrt{\sum_\mu\sin^2p_\mu}}
 {\sqrt{[-1+\sum_\mu(1-\cos p_\mu)]^2+
                  \sum_\mu\sin^2p_\mu}}
\right],
\]

each with multiplicity two. There are three adjoint colors. The conjugate
pair product equals the scalar in the previous displayed `overlap^dagger
overlap` formula; consequently it appears to power six in the determinant
per momentum and to power three in the positive oriented Pfaffian. The
complete Pfaffian is defined by the original matrix polynomial. Its square
identity and the already-proved positive orientation imply

\[
\operatorname{Pf}(C\,\mathrm{overlap}_{U=1})
=\prod_p
\left\{\frac12\left[
1+\frac{-1+\sum_\mu(1-\cos p_\mu)}
 {\sqrt{[-1+\sum_\mu(1-\cos p_\mu)]^2+
                  \sum_\mu\sin^2p_\mu}}
\right]\right\}^{3}.
\]

No new determinant-root convention is introduced by this calculation.
All `12|Lambda|` original modes are counted.

## 3. Exact thermal sine product

For the `N_0/2` roots of `z^(N_0/2)+1`, evaluate the polynomial at `z=1`
and take absolute values. Since their half-angles lie strictly between
zero and pi,

\[
\begin{aligned}
2
&=\prod_{n=0}^{N_0/2-1}
 \left|1-\exp\left[\frac{(2n+1)2\pi i}{N_0}\right]\right|\\
&=2^{N_0/2}
 \prod_{n=0}^{N_0/2-1}
 \sin\left[\frac{(2n+1)\pi}{N_0}\right].
\end{aligned}
\]

The remaining `N_0/2` temporal momenta shift these angles by pi. Their sine
squares repeat those of the first half. Therefore

\[
\begin{aligned}
\prod_{n=0}^{N_0-1}
 \sin^2\left[\frac{(2n+1)\pi}{N_0}\right]
&=\left\{
 \prod_{n=0}^{N_0/2-1}
 \sin\left[\frac{(2n+1)\pi}{N_0}\right]\right\}^{4}\\
&=\left(2^{1-N_0/2}\right)^4
 =2^{4-2N_0}.
\end{aligned}
\]

Combining the exact product with Section 1 gives

\[
\begin{aligned}
\operatorname{Pf}(C\,\mathrm{overlap}_{U=1})
&\ge4^{-3|\Lambda|}
 \left(2^{4-2N_0}\right)^{3|\Lambda|/N_0}\\
&=2^{-6|\Lambda|}
  2^{12|\Lambda|/N_0-6|\Lambda|}\\
&=\boxed{2^{-12|\Lambda|(1-1/N_0)}>0.}
\end{aligned}
\]

This estimate has an explicit exponential-in-volume rate. It avoids the
extra spurious temporal-size loss that would arise by replacing every sine
factor with the smallest sine before taking the product.

## 4. Relation to the coarser donor-norm bound and scope

Keeping only `||H||<=13` in the exact scalar identity gives the weaker bound
`overlap^dagger overlap >= sin^2(p_4)/676`. The same product then yields

\[
\operatorname{Pf}(C\,\mathrm{overlap}_{U=1})
\ge2704^{-3|\Lambda|}\,2^{12|\Lambda|/N_0}>0.
\]

Using the free norm `||H||<=7` alone improves `2704` to `784`. The separate
sign-of-numerator argument above improves it further to `16` and gives the
boxed bound. All three inequalities concern the same operator, the same
measure orientation and the same background.

The point `U=1` has zero product Haar measure. A quantitative lower bound
for the gauge-integrated partition function would additionally require a
specified neighborhood, a lower bound on its actual gauge weight and Haar
volume, and control of the Pfaffian throughout that neighborhood. The
qualitative continuity argument in `measure_and_chiral.md` proves finite
positivity but does not transfer this free rate to the interacting law.
No integrated denominator margin, critical-source bound, or continuum
estimate is claimed by this note.
