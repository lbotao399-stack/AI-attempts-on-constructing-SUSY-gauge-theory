# Uniform thermal Gram bounds and two mass derivatives of the complete retained reference

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro, `/root`.
The exact alias argument was independently supplied by
`/root/b08_direct_ward`; the thermal sums and constants below were derived
by `/root`. Task `cliff40-15`, Issues149 and104, original Wilson–Majorana
B08. Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Prior owned proof packet: `0b83f55fcd615546352215349b2bf361a5dc6a58`.

## 1. Statement and exact scope

Use the original canonical increasing-coordinate forest average on
side-three cells, with all four spinor and three adjoint-color
coordinates. The fine period is three times the retained period. In
this note `N` denotes the retained period; thus the fine period is
`3N`. This explicit change of period label affects no physical source
or mass normalization. The temporal fermion boundary condition remains
antiperiodic and the three spatial boundary conditions remain periodic.
Every mode is retained, including the smallest thermal modes.

Set the real reference links to the identity and keep the original bare
mass interval `|m| <= 1/2592`. The existing fine Wilson operator, forest
average, lifted inverse and retained reference operator obey

\[
 L=D_W(1,m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
 D_{\rm ref}=3(I-QGQ^\dagger),\qquad QQ^\dagger=I.
 \tag{1}
\]

These are the unchanged operators in `complete_compact_quartic.md`;
the actual gauge-integrated density is not replaced by this reference.
All nonconstant gauge coefficients and all original sources remain in
the complete factor multiplying the reference Gaussian. Exact source
pins are in `source_registry.json`.

A Gram bound for a matrix means a representation of each matrix entry
as an inner product of two families of vectors, whose products of
uniform norm bounds are at most the stated constant. The charge matrix
in the source convention acts within each complete spin/color row and
is unitary. The Gram construction below is isotropic on that row, so
this particular multiplication preserves its vector norms. The complete retained covariance
`D_ref^{-1} C_c^{-1}`, its first bare-mass derivative, and its second
bare-mass derivative have, respectively, Gram constants at most

\[
 \boxed{
 \frac13+\sqrt{\frac{2430}{2591}}<\frac43,
 \qquad \frac{7290}{2591}<3,
 \qquad \frac{153}{16}
             \left(\frac{2592}{2591}\right)^{3/2}<10.}
 \tag{2}
\]

All three bounds are independent of the period. They concern the full
reference covariance and its derivatives, not its operator norm and
not an interacting Ward determinant. In particular no bound on
`c_1 tau_2-c_2 tau_1` is asserted here. The companion relative-response
note applies (2) to normalized complete Gaussian saturation and keeps
the additional interacting smallness condition explicit.

## 2. A finite thermal momentum bound, with every mode included

For a thermal momentum `p`, write its centered integer coordinates as

\[
 p_\mu=\frac{2\pi\nu_\mu}{N},\qquad
 \nu_0\in\mathbb Z+\frac12,\qquad
 \nu_1,\nu_2,\nu_3\in\mathbb Z,\qquad
 |\nu_\mu|\le\frac N2.
 \tag{3}
\]

Choose one representative at a boundary when necessary. There are
exactly `N^4` momenta. The bosonic Laplacian symbol evaluated at these
fermionic momenta is denoted by

\[
 \widehat p^{2}=4\sum_{\mu=0}^3\sin^2(p_\mu/2).
 \tag{4}
\]

No zero of (4) occurs because the temporal momentum is antiperiodic.
The concavity inequality `sin x >= 2x/pi` on `[0,pi/2]` gives

\[
 \widehat p^{2}\ge\frac{16}{N^2}
                \sum_{\mu=0}^3\nu_\mu^2.
 \tag{5}
\]

To bound the full sums, enlarge the centered momentum set to the
entire shifted integer cube `|nu_mu| <= N/2`. This only adds positive
summands. At maximum coordinate modulus `k-1/2` its new points number
`2(2k-1)^3`. At maximum coordinate modulus `k` its new points number
`2k[(2k+1)^3-(2k-1)^3]=48k^3+4k`. Dividing by the respective squared
or cubed maximum modulus gives the exact shell bounds

\[
\begin{aligned}
 \frac{2(2k-1)^3}{(k-1/2)^2}
       +\frac{48k^3+4k}{k^2}
   &=64k-8+\frac4k,\\
 \frac{2(2k-1)^3}{(k-1/2)^3}
       +\frac{48k^3+4k}{k^3}
   &=64+\frac4{k^2}.
\end{aligned}
 \tag{6}
\]

The maximum coordinate modulus is bounded above by the Euclidean
modulus, so these are upper bounds for the desired radial sums.

For even `N=2K`, summing (6), using `sum_{k=1}^K 1/k <= K`, gives

\[
\begin{aligned}
 \frac1{N^4}\sum_p\frac1{\widehat p^{2}}
 &\le\frac{32K^2+24K+4\sum_{k=1}^K k^{-1}}{64K^2}
 \le\frac{60K^2}{64K^2}=\frac{15}{16},\\
 \frac1{N^4}\sum_p\frac1{(\widehat p^{2})^{3/2}}
 &\le\frac{64K+4\sum_{k=1}^K k^{-2}}{128K}
 \le\frac{17}{32}.
\end{aligned}
 \tag{7}
\]

For odd `N=2K+1`, the complete integer shells through `K` are followed
by the half-integer shell `K+1/2`. Its two contributions in (6) are
`16K+8` and `16`. For `K>=1`,

\[
\begin{aligned}
 \frac1{N^4}\sum_p\frac1{\widehat p^{2}}
 &\le\frac{32K^2+40K+8+4\sum_{k=1}^K k^{-1}}
              {16(2K+1)^2}
 \le\frac7{12}<\frac{15}{16},\\
 \frac1{N^4}\sum_p\frac1{(\widehat p^{2})^{3/2}}
 &\le\frac{64K+16+4\sum_{k=1}^K k^{-2}}
              {64(2K+1)}
 \le\frac{17}{32}.
\end{aligned}
 \tag{8}
\]

For the first inequality, after replacing the harmonic sum by `K`,
the difference between `7/12` times the denominator and the numerator
is `4(4K-1)(K-1)/3`, which is nonnegative. For the second, the analogous
numerator difference is at least `18`. At `N=1` the actual single
momentum has `widehat p^2=4`; both bounds hold directly.
Finally Cauchy–Schwarz on the normalized counting measure gives

\[
 \boxed{
 \frac1{N^4}\sum_p\frac1{\sqrt{\widehat p^{2}}}
 \le\frac{\sqrt{15}}4,\qquad
 \frac1{N^4}\sum_p\frac1{\widehat p^{2}}\le\frac{15}{16},\qquad
 \frac1{N^4}\sum_p\frac1{(\widehat p^{2})^{3/2}}
 \le\frac{17}{32}.}
 \tag{9}
\]

These estimates hold before any large-period limit.

## 3. Signed-mass Wilson symbol

The full reference Wilson symbol is

\[
 D_W(1,m;p)=
 \left(m+\sum_{\mu=0}^3(1-\cos p_\mu)\right)I
       +i\sum_{\mu=0}^3\gamma_\mu\sin p_\mu.
 \tag{10}
\]

The Hermitian Euclidean Clifford relations show directly that
`D_W^dagger D_W` is scalar in the full spinor and color spaces. Its
scalar value is exactly

\[
\begin{aligned}
 &\sum_\mu\sin^2p_\mu+
       \left(m+\sum_\mu(1-\cos p_\mu)\right)^2\\
 &\quad=m^2+2(1+m)\sum_\mu(1-\cos p_\mu)
       +2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\\
 &\quad\ge\frac{2591}{2592}\widehat p^{2}.
\end{aligned}
 \tag{11}
\]

Thus the original signed mass cap causes no loss of the thermal
reference inverse, and for every positive integer `r`,

\[
 \|D_W(1,m;p)^{-r}\|
 \le\left(\frac{2592}{2591}\right)^{r/2}
                  (\widehat p^{2})^{-r/2}.
 \tag{12}
\]

This uses normality of the complete symbol, not positivity of its
Hermitian part at negative bare mass.

## 4. Exact forest form factor and all 81 aliases

In the identity reference the normalized forest row averages all 81
sites of the side-three cell with coefficient `1/9`. Centering a cell
changes only a unit phase in Fourier space. The squared unnormalized
form factor in the fine-grid normalized sum is

\[
 f(p)=\frac1{81}\prod_{\mu=0}^3(1+2\cos p_\mu)^2.
 \tag{13}
\]

The label `f` here is only a scalar Fourier form factor of the existing
`Q`; it is not an added field or a changed source. A retained momentum
`k` receives every fine alias with `3p=k` modulo `2pi`, and its squared
Fourier weights are `f(p)/81`. In one direction

\[
 (1+2\cos p)^2=3+2e^{ip}+2e^{-ip}+e^{2ip}+e^{-2ip};
\]

summing over its three aliases leaves exactly `9`. Consequently

\[
 \sum_{3p=k} f(p)=81,\qquad
 \sum_{3p=k}\frac{f(p)}{81}=1.
 \tag{14}
\]

The antiperiodic temporal grid is carried to the same antiperiodic
grid by this alias map because the block side is odd. There is no
discarded alias or replacement of the thermal boundary condition.

The elementary identity `sin(3x)=sin x(3-4 sin^2 x)` implies
`|sin(3x)|<=3|sin x|`. Applying it in each direction yields
`widehat k^2<=9 widehat p^2`. Combining this with (12) and (14), the
normalized fine-grid sum obeys

\[
 \frac1{(3N)^4}\sum_p f(p)\|D_W(1,m;p)^{-r}\|
 \le 3^r\left(\frac{2592}{2591}\right)^{r/2}
                 \frac1{N^4}\sum_k(\widehat k^{2})^{-r/2}.
 \tag{15}
\]

For clarity, no inverse of an interacting fixed-link Wilson matrix is
used in (10)–(15).

## 5. Gram factorization and the retained mass derivatives

The exact finite-dimensional inverse identity from (1) is

\[
 D_{\rm ref}^{-1}
   =\frac13\bigl(I+QD_W(1,m)^{-1}Q^\dagger\bigr).
 \tag{16}
\]

The fine reference inverse exists by (11); `L` is invertible by the
original full lifted-gap theorem. The Schur identity therefore also
proves invertibility of `D_ref`. This is a statement about the reference
only; its covariance is not substituted for the physical interacting
inverse.

For each momentum use the polar factorization of the full normal
spinor matrix `D_W^{-r}`. Its modulus is the scalar
`||D_W^{-r}|| I`. The two Gram-vector families consist of the full
Fourier phases, the complete 81 alias weights, the square root of this
modulus and the full polar unitary. Their squared row norms are each
bounded by the left side of (15). This constructs a Gram representation
of `Q D_W^{-r} Q^dagger`, uniformly for every retained spin/color row.
Direct sums add Gram constants, so the identity term in (16) costs
exactly `1/3`. At a fixed retained site the Gram vectors for different
spin/color positions are orthogonal with the same squared norm:
the form factor is scalar, and the modulus of the full normal symbol
is scalar. The fixed cell-diagonal unitary charge matrix therefore
preserves these norms. No general assertion about entrywise Gram
bounds under an arbitrary dense unitary is used.

The canonical forest and original spinor coordinates are independent
of the bare mass. Thus the complete derivatives of (16) are

\[
 \partial_m D_{\rm ref}^{-1}
   =-\frac13 QD_W(1,m)^{-2}Q^\dagger,\qquad
 \partial_m^2 D_{\rm ref}^{-1}
   =\frac23 QD_W(1,m)^{-3}Q^\dagger.
 \tag{17}
\]

There are no moving-row contacts in this canonical reference identity.
If a mass-dependent source dictionary is used, its full derivatives
must separately be retained.

Insert (9) into (15) at `r=1,2,3`, and then into (16)–(17):

\[
\begin{aligned}
 \operatorname{Gram}(D_{\rm ref}^{-1}C_c^{-1})
 &\le\frac13+\sqrt{\frac{2592}{2591}}\frac{\sqrt{15}}4
  =\frac13+\sqrt{\frac{2430}{2591}},\\
 \operatorname{Gram}(\partial_mD_{\rm ref}^{-1}C_c^{-1})
 &\le3\frac{2592}{2591}\frac{15}{16}
  =\frac{7290}{2591},\\
 \operatorname{Gram}(\partial_m^2D_{\rm ref}^{-1}C_c^{-1})
 &\le18\left(\frac{2592}{2591}\right)^{3/2}\frac{17}{32}
  =\frac{153}{16}\left(\frac{2592}{2591}\right)^{3/2}.
\end{aligned}
 \tag{18}
\]

The strict rational comparisons in (2) follow from
`2430<2591`, `7290<3*2591`, and
`153^2*2592^3 < 100*16^2*2591^3`.

## 6. What remains in the interacting problem

The full first-law polynomial is integrated with this reference only
after its exact density and complete sources have been factored. Its
scalar reference factor and every source-independent common multiplier
cancel from the original two-current ratio. Formula (2) makes that
reference saturation compatible with retained coefficient radius two
without an exponential loss in the retained volume. It also supplies
first and second mass derivatives of this saturation map.

A small rooted interaction norm alone still does not imply that the
complete polynomial is close to one in its global norm. Nor does a
Gram bound imply spatial summability of massless covariance lines.
The physical determinant margin and relative interacting response need
their own connected estimates on the prescribed mass/coupling domain.
No conclusion about the complete interacting critical trajectory,
about the tagged October kernel, or about B08 credit follows here.

The identity-reference restriction cannot silently be enlarged to all
flat holonomies. For example, keep all fine spatial links equal to the
identity and set every fine temporal link to
`exp(-i pi sigma_3/(6N))`. The fine temporal holonomy is `-i sigma_3`;
its adjoint charged eigenvalue is `-1`. It cancels the original
antiperiodic temporal sign. A covariantly constant charged spinor then
obeys, without restricting the integrated field space,

\[
 D_W(U,m)\psi=m\psi,\qquad Q^\dagger Q\psi=\psi,\qquad
 3(I-QGQ^\dagger)Q\psi=\frac{3m}{1+m}Q\psi.
 \tag{19}
\]

Every plaquette of this background is the identity, but the retained
reference in (19) has a kernel at `m=0`. The complete original
Berezin polynomial is still defined there. This is a domain check on
the new reference bound, not a deletion of that background and not
a claim about the interacting determinant after gauge integration.
Keeping a single identity reference and putting all background
dependence in the complete multiplying polynomial is algebraically
permitted; its required uniform interacting norm is not supplied by
(2).

## 7. Verification

Run `python3 -I -B verify_thermal_gram_bounds.py --check`.
The verifier checks exact shell counts on complete shifted cubes,
the shell formulas and all rational constants, the full Clifford
symbol identity, and the exact Laurent alias sum. Finite checks
support the displayed analytic proof; they do not replace its
all-period argument. The separate review identifies its actual scope.
No Lean declaration is claimed.
