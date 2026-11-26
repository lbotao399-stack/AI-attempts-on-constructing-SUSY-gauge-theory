# Complete saturation of the admitted physical current family

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro, coordinating
`/root`. Issue149 / `cliff40-15`, original Wilson–Majorana B08.
Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Parent packet: `ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.

## 1. New application and its exact domain

The earlier relative-Gaussian theorem deliberately applied its
finite-volume normalization result only to the then-admitted
canonical source map. It did not admit the curvature-dependent
physical Ward tags. The companion
[physical-current domain theorem](../connected/physical_current_joint_domain.md)
now provides that missing admission, together with a simultaneous
bare-coupling displacement. This note proves its complete saturated
consequence, including every mass/coupling/coarse coefficient and the
original two-current determinant readout.

The Gaussian contraction, scalar cancellation and shared coefficient
budget argument are prior results from
[relative Gaussian response](sources/relative_gaussian_ward_response.md).
The new assertion is their application to the actually admitted full
physical-current family on the companion's enlarged common domain.
It is a finite-volume conditional theorem. It is not the full coarse
integral, a current-determinant lower bound or an interacting B08 root.

Use the companion's positive radii `r_eta,r_m,r_beta,sigma_coarse` exactly
as stated there. The source radius `r_eta` applies simultaneously to
all twelve colored and all twenty-four physical source components at
every fine site. The physical operators are the original `chi`, all
four `S_mu`, and `T_0`. The mass and bare coupling are the original
parameters; the coarse coordinates are the original Pauli
coordinates. The coupling is `beta=4/g^2`. In particular `r_beta`
does not denote a radius in the output coupling.

Fix an admitted real center with identity coarse connection and
`|m|<=1/2592`. Write `V_c` for the number of retained sites. Keep the
reference retained Gaussian frozen at this real center. The complete
body-normalized exponent beyond it is the prior relative theorem's
`R=log Xi(chi,eta)-log Xi(0,0)`, with every parameter mark retained.
Its full absolute coefficient norm obeys

\[
 \|R\|_{2,r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}\le\frac{bV_c}{2}.
 \tag{1}
\]

This follows by summing its rooted bound over retained roots;
counting a support more than once only increases this upper bound.
The source-independent coefficients removed by body normalization
and every remaining retained/source coefficient have disjoint index
sets. No additional factor two is needed for that subtraction.
The scalar `b`, whitening and real-law domain retain the companion's
parameter ordering.

Assume the additional, explicit finite-volume condition

\[
                    \frac{bV_c}{2}<\log2.                 \tag{2}
\]

## 2. Every retained generator and the original scalar

Let `mathcal Z_conditional(eta)` be the original fine physical source
integral at this fixed coarse gauge field, with every retained
Majorana variable also integrated. It retains the full compact fine
domain, every original source contact and the factor `3^(-6 V_c)`.
The complete reference Gaussian map `mathcal G_m` and exact scalar
`Z_ref` have precisely the definitions of the prior theorem:

\[
 Z_{\rm ref}
 =3^{-6V_c}\frac{\operatorname{Pf}(C_cD_{\rm ref})}
                    {\operatorname{Pf}C_c},\qquad
 \frac{\mathcal Z_{\rm conditional}(\eta)}
      {H_{\rm lift}Z_{\rm ref}}=\mathcal G_m(e^R).
 \tag{3}
\]

Here `H_lift` is the actual body normalizer at the displaced
parameters, while `Z_ref` and `mathcal G_m` are frozen at the real
center. Its full physical parameter dependence is already in `R`.
In particular one must not add a moving-reference derivative a
second time. The prior every-period Gram theorem gives

\[
 \|\mathcal G_m(P)\|_{r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}
                  \le\|P\|_{2,r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}.
 \tag{4}
\]

All commuting coefficient marks pass through this linear map. From
`mathcal G_m(1)=1`, (1), and the complete exponential series,

\[
 \|\mathcal G_m(e^R)-1\|_{r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}
                  \le e^{bV_c/2}-1<1.                    \tag{5}
\]

This is an actual source statement because the companion admits the
physical row map, including its fine-link dependence. Merely applying
(4) to the former canonical map would not have proved (5) for those
physical sources.

## 3. Exact physical normalization on this finite domain

For the algebraic argument only, write `A_0` for the part of
`mathcal G_m(e^R)-1` with no original source label, and `A_+` for its
remaining coefficients. Both contain their complete commuting
parameter series. They have disjoint source-label sets, hence

\[
 \|A_0\|+\|A_+\|\le e^{bV_c/2}-1.
 \tag{6}
\]

The source-empty part is `1+A_0`. Its inverse is the convergent
Banach-algebra series `sum_{j>=0}(-A_0)^j`. The exact normalized
physical source polynomial therefore satisfies

\[
 \frac{\mathcal Z_{\rm conditional}(\eta)}
      {\mathcal Z_{\rm conditional}(0)}-1
          =A_+(1+A_0)^{-1}.
 \tag{7}
\]

For every `0<=u<=e^(b V_c/2)-1<1`, direct subtraction gives

\[
 (e^{bV_c/2}-1)
 -\frac{e^{bV_c/2}-1-u}{1-u}
 =\frac{u(2-e^{bV_c/2})}{1-u}\ge0.
 \tag{8}
\]

Substitute `u=||A_0||` in (6)–(8). The result, in the unchanged
complete source/parameter norm, is

\[
 \boxed{\left\|
 \frac{\mathcal Z_{\rm conditional}(\eta)}
      {\mathcal Z_{\rm conditional}(0)}-1
       \right\|_{r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}
                    \le e^{bV_c/2}-1.}                   \tag{9}
\]

At real admitted parameters the original orientation gives
`H_lift Z_ref>0`. The same argument proves

\[
 \frac{\mathcal Z_{\rm conditional}(0)}{H_{\rm lift}Z_{\rm ref}}
                         \ge2-e^{bV_c/2}>0.              \tag{10}
\]

For complex parameters it proves nonvanishing, rather than an
ordered inequality. Equation (10) is a conclusion on the present
finite conditional domain. It is not a new prerequisite for the
direct physical Ward ratio, whose common partition cancels.

## 4. All original current and parameter readouts

The source polynomial in (9) retains every physical and colored
source degree. Its derivative of mass order `n`, bare-beta order
`k` and coarse multi-index `alpha`, evaluated at the fixed center,
has complete original-source norm at most

\[
 n!k!\alpha!\,r_m^{-n}r_\beta^{-k}\sigma_{\rm coarse}^{-|\alpha|}
                         (e^{bV_c/2}-1).                 \tag{11}
\]

Taylor coefficients include their factorials, which explains the
factor in (11). No differentiation of a pointwise upper bound is
used. At every new admissible real center the construction can be
repeated with that center's stated radii.

For the six original Ward-current channels, take their full
`C` and `C gamma_0` traces and source-left signs exactly as in
Section5 of the prior relative theorem. The source-pair readout norm
is at most `r_eta^(-2)`. The time-centered difference has coefficients
`+1/2,-1/2`, whose absolute sum is one. Spatial sums also have
readout coefficient of modulus at most one on each independent
original source label. Identifying source labels after these
readouts cannot increase the complete coefficient norm.
Thus each conditional version of the six original channels obeys

\[
 |\partial_m^n\partial_\beta^k\partial_{\rm coarse}^{\alpha}
              (\text{conditional original current channel})|
 \le\frac{n!k!\alpha!}{r_\eta^2r_m^nr_\beta^k\sigma_{\rm coarse}^{|\alpha|}}
                         (e^{bV_c/2}-1).                 \tag{12}
\]

For two independent copies use the prior complete symmetrized
determinant readout, of norm at most `r_eta^(-4)`. Its four source
labels all occur in the product of the two nonempty polynomials in
(9); neither vacuum coefficient contributes. Consequently both
conditional determinant polynomials—the original denominator and
the original numerator—obey

\[
 \boxed{\begin{aligned}
 &|\partial_m^n\partial_\beta^k\partial_{\rm coarse}^{\alpha}
               (\text{conditional original determinant})|\\
 &\quad\le
 \frac{n!k!\alpha!}{r_\eta^4r_m^nr_\beta^k\sigma_{\rm coarse}^{|\alpha|}}
                         (e^{bV_c/2}-1)^2 .
 \end{aligned}}                                           \tag{13}
\]

For coarse marks the two copies represent the same coarse argument;
the ordinary Cauchy product is bounded in the same coefficient norm.
The full tensor source space is kept before the determinant readout.
The common parameter derivative includes every Leibniz term.

If the actual output coordinate is independently supplied with
nonzero `partial_beta beta_0`, applying its fixed-output direction
to either conditional determinant gives the explicit upper bound

\[
 \frac{(e^{bV_c/2}-1)^2}{r_\eta^4}
 \left(\frac1{r_m}
 +\left|\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\right|
                                  \frac1{r_\beta}\right).
 \tag{14}
\]

This does not supply that output coordinate, a determinant lower
bound, the sign of the physical slope, or the nonzero denominator
needed before differentiating the Ward mass. Original RC uses the
fixed-bare mass derivative in (12)–(13); RC' is the distinct
fixed-output variant in (14).

## 5. Why the full coarse integral is still a separate calculation

The physical unnormalized current is the integral of its raw
conditional current over every coarse gauge field. Its determinant
therefore contains two independent coarse integrations. Written
with the original raw source integrals, its denominator is exactly

\[
 \iint dH(\bar U)\,dH(\bar U')
 [\widehat c_1(\bar U)\widehat\tau_2(\bar U')
  -\widehat c_2(\bar U)\widehat\tau_1(\bar U')].            \tag{15}
\]

It is not the integral of a single conditional determinant at one
coarse field. Equation (15) uses no physical-partition reciprocal
at any configuration. The present proof bounds the stated common
patch; it has not bounded the entire two-coarse-field integral at
the original current signal scale.

Likewise (2) restricts the volume for the chosen `b`. Choosing a
new `b` for a larger volume changes the whitening/coupling/source
admission. Equations (9)–(14) do not admit the prescribed
`g_N^2=K_0/log N` trajectory by such a change of parameters.

The next physical estimate remains a complete connected comparison
after (15), with its mass/coupling residual and the appropriately
compensated reference. All higher fermion interactions remain in
`e^R` throughout this proof. B08 stays open; Wilson score40 is unchanged.

## 6. Verification

`python3 -I -B verify_physical_current_saturation.py --check` checks
the exact shared-budget inequalities, full spinor determinant
readout coefficients, normalized finite exterior examples, mixed
Taylor multiplication and the two-coarse-integral distinction.
It also checks the immutable and same-packet source identities.
Its finite examples do not certify the analytic source admission;
that theorem is proved and reviewed separately in the companion.
Separate internal AI review is recorded in this directory.
