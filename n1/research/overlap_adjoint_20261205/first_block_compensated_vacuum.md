# Three-mass cancellation in the complete first-block scalar factor

Issue #305, task `overlap-adjoint-20261205`, adjoint overlap C14/C18.
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.
Human operator: Li Botao. Author: OpenAI GPT-6 Astra Pro, agent `/root`.
Date: 5 December 2026 (Asia/Shanghai).

The full physical three-mass product can be separated into a uniformly
controlled first-block factor and an explicit retained-field factor.
The first factor has a logarithmic error bounded by
`583717365024768/N^2` at physical mass `1/N`, for `N>=468`.
The retained-field gauge integral is still an open supplier. This result
does not assert a massless vacuum-normalized bound or complete C14/C18.

All notation is inherited from
[the complete first-block mass identity](local_mass_full_output_identification.md),
[the physical mass polynomial](spectral_mass.md), and
[the compensated product](compensated_physical_mass.md):

\[
D_m=m+(1-m)D,\qquad L_m=D_m+Q^\dagger Q,\qquad
G_0=L_0^{-1},\qquad D'_m=1-QL_m^{-1}Q^\dagger,
\]

\[
p_m=\operatorname{Pf}(CD_m),\qquad
G_3=\frac{p_m^3p_{\sqrt3m}}{p_{\sqrt2m}^3}.
\tag{1}
\]

Here `Q` is the original width-three coisometry, `V=N^4` is the fine
volume, and `V_c=V/81` is the coarse volume. As in the physical blocking
proof, `C` is the charge matrix on the complete lattice appearing next
to it. There are `12V` fine and `12V_c` coarse Grassmann coordinates.

## 1. Exact factorization, with the kernel normalization retained

The original normalized coarse density is

\[
3^{-6V_c}\operatorname{Pf}(CL_m)
 \exp\!\left(\frac12\chi^T3CD'_m\chi\right).
\tag{2}
\]

Integrating over **all** coarse fields gives

\[
p_m
=3^{-6V_c}\operatorname{Pf}(CL_m)
       \operatorname{Pf}(3CD'_m)
=\operatorname{Pf}(CL_m)\operatorname{Pf}(CD'_m).
\tag{3}
\]

Thus the factor `3^{-6V_c}` has canceled the Pfaffian scaling of the
coarse charge matrix; it has not been dropped. The same block identity
with arbitrary original sources is established in the cited blocking
and local-mass notes. Equation (3) simply evaluates its full vacuum
coefficient; it removes no field, source, exact zero mode, or topology.

The complete-collar first-lift estimate and the overlap circle give

\[
\operatorname{Re}L_0\ge\frac1{156},\qquad
\|G_0\|\le156,\qquad \|1-D\|\le1.
\tag{4}
\]

For a complex scalar mass `s` with `156|s|<1`,

\[
L_s=L_0[1+sG_0(1-D)],\qquad
\|sG_0(1-D)\|<1.
\tag{5}
\]

The logarithm of the lifted Pfaffian has the unique analytic branch
which equals its real logarithm at zero. At real `|s|<1/156`,
`Re L_s>=1/156-|s|>0`. Charge compatibility and the adjoint real
structure make this Pfaffian real; the positive zero-mass orientation
and absence of zeros then make it strictly positive throughout this
interval.

The exact parity theorem in `spectral_mass.md` gives
`p_{-s}=(-1)^{nu/2}p_s`. For the untwisted target, the complete-collar
[non-Abelian index theorem](nonabelian_center_index.md) gives `nu` a
multiple of four. Hence `p_{-s}=p_s>0` for every nonzero real
`s` in this interval. By (3), `Pf(CD'_s)>0` for these same masses.
No positivity of the massless retained Pfaffian is assumed: it can
vanish on the original physical zero-mode strata.

Taking the geometric means at positive and negative masses in (3)
therefore gives the following exact factorization, with positive real
roots and `0<m<1/(156 sqrt(3))`:

\[
\boxed{
G_3=
\prod_{\epsilon=\pm1}
 \frac{\operatorname{Pf}(CL_{\epsilon m})^{3/2}
       \operatorname{Pf}(CL_{\epsilon\sqrt3m})^{1/2}}
      {\operatorname{Pf}(CL_{\epsilon\sqrt2m})^{3/2}}
\ \prod_{\epsilon=\pm1}
 \frac{\operatorname{Pf}(CD'_{\epsilon m})^{3/2}
       \operatorname{Pf}(CD'_{\epsilon\sqrt3m})^{1/2}}
      {\operatorname{Pf}(CD'_{\epsilon\sqrt2m})^{3/2}}.
}
\tag{6}
\]

The product index `epsilon` takes the two values `+1,-1`; the two products
are over the same original gauge field. No nonlinear expression has
been moved across the gauge integral.

## 2. Exact sixth-order cancellation and a field-uniform bound

The full trace is over all `12V` fine coordinates. From (5),

\[
\log\frac{\operatorname{Pf}(CL_s)}{\operatorname{Pf}(CL_0)}
=\frac12\sum_{k=1}^{\infty}
  \frac{(-1)^{k+1}s^k}{k}
  \operatorname{Tr}[(G_0(1-D))^k].
\tag{7}
\]

This norm-convergent series follows by differentiating the Pfaffian
and integrating its analytic logarithmic derivative. It keeps the
order of the noncommuting factors. Pairing `s` and `-s` yields

\[
\frac12\log
 \frac{\operatorname{Pf}(CL_s)\operatorname{Pf}(CL_{-s})}
      {\operatorname{Pf}(CL_0)^2}
=-\frac14\sum_{n=1}^{\infty}\frac{s^{2n}}{n}
       \operatorname{Tr}[(G_0(1-D))^{2n}].
\tag{8}
\]

For the three masses, the coefficients at `n=1,2` are

\[
3-3\cdot2+3=0,\qquad
3-3\cdot2^2+3^2=0.
\tag{9}
\]

Consequently the first product in (6), divided by `Pf(CL_0)`, has
the exact logarithm

\[
\boxed{
\log\!\left[
 \frac1{\operatorname{Pf}(CL_0)}
 \prod_{\epsilon=\pm1}
 \frac{\operatorname{Pf}(CL_{\epsilon m})^{3/2}
       \operatorname{Pf}(CL_{\epsilon\sqrt3m})^{1/2}}
      {\operatorname{Pf}(CL_{\epsilon\sqrt2m})^{3/2}}
\right]
=-\frac14\sum_{n=3}^{\infty}
 \frac{3-3\cdot2^n+3^n}{n}\,m^{2n}
 \operatorname{Tr}[(G_0(1-D))^{2n}].
}
\tag{10}
\]

For `n>=3`, `0<=3-3*2^n+3^n<=3^n`, because
`(3/2)^n>=27/8>3`. The full trace satisfies

\[
\left|\operatorname{Tr}[(G_0(1-D))^{2n}]\right|
\le12V\,156^{2n}.
\]

Using `1/n<=1/3`, the absolute value of (10) is at most

\[
3V\sum_{n=3}^{\infty}
       \frac{[3(156m)^2]^n}{n}
\le V\sum_{n=3}^{\infty}[3(156m)^2]^n
=\boxed{\frac{27V(156m)^6}{1-3(156m)^2}}.
\tag{11}
\]

If `0<m<=1/468`, then `3(156m)^2<=1/3`. Therefore

\[
\left|\text{the logarithm in (10)}\right|
\le\frac{81}{2}V156^6m^6.
\tag{12}
\]

At the physical mass and volume `m=1/N`, `V=N^4`,

\[
156^6=14412774445056,\qquad
\frac{81}{2}156^6=583717365024768,
\]

\[
\boxed{
\left|\text{the logarithm in (10)}\right|
\le\frac{583717365024768}{N^2},\qquad N\ge468.
}
\tag{13}
\]

This applies to all allowed volumes `N=32*3^j` with `j>=3`, all original
admitted gauge fields, every topological sector of the untwisted target,
and every original positive gauge weight. The right side contains no
inverse fine physical gap and no dependence on the gauge coupling.
The constant is deliberately explicit; the assertion is the stated
inequality, not smallness at the first permitted volume.

## 3. The remaining original-normalized integral, without hidden division

Write the original positive gauge measure as `d mu_beta`, as in
`compensated_physical_mass.md`, and its original massless partition
function as `Z_0=int d mu_beta p_0`. Multiplying (13) by the second
positive product in (6), then integrating, gives

\[
\begin{aligned}
&\frac{e^{-583717365024768/N^2}}{Z_0}
 \int d\mu_\beta(U)\,\operatorname{Pf}(CL_0(U))
 \prod_{\epsilon=\pm1}
 \frac{\operatorname{Pf}(CD'_{\epsilon/N}(U))^{3/2}
       \operatorname{Pf}(CD'_{\epsilon\sqrt3/N}(U))^{1/2}}
      {\operatorname{Pf}(CD'_{\epsilon\sqrt2/N}(U))^{3/2}}
\\[-2pt]
&\quad\le\frac1{Z_0}\int d\mu_\beta(U)\,G_3(U)
\\[-2pt]
&\quad\le
\frac{e^{583717365024768/N^2}}{Z_0}
 \int d\mu_\beta(U)\,\operatorname{Pf}(CL_0(U))
 \prod_{\epsilon=\pm1}
 \frac{\operatorname{Pf}(CD'_{\epsilon/N}(U))^{3/2}
       \operatorname{Pf}(CD'_{\epsilon\sqrt3/N}(U))^{1/2}}
      {\operatorname{Pf}(CD'_{\epsilon\sqrt2/N}(U))^{3/2}}.
\end{aligned}
\tag{14}
\]

This is valid whenever the original positive `Z_0` is defined, and also
with a nonnegative gauge observable inserted on each integrand. At a
massless fine zero mode, `Pf(CD'_0)` vanishes; no displayed expression
divides by it. The outside denominator remains exactly `Z_0`.

By (14), a bound uniform in `N,beta` for the original compensated
integral is equivalent to the same bound for the displayed retained
integral. The factors `exp(583717365024768/N^2)` are uniformly bounded
for `N>=468` and tend to one. The first-block scalar response has
therefore been controlled on the actual gauge domain. The retained
nonlinear Pfaffian integral, its next-scale locality/normalization
hypotheses, and the full source bounds remain unproved. One cannot
replace the displayed integral by a product of separately integrated
massive partition functions; the explicit countermodel in
[the sharp-constant note](compensated_mass_sharp_constants.md)
forbids that step.

The exact algebra replay is `check_first_block_compensation.py`.
Its complete-spin/colour finite fixtures check signs, noncommuting
factor order, singular fine inputs, all normalization factors, and
the cancellation coefficients. They are not asserted to be a finite
sample proof of (4) or of the unresolved gauge integral.
