# Complete terminal polynomials under the actual positive reference

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT
GPT-6 Astra Pro, source agent. **Task:** stage45-energy-rough-20261124.
**Route and gate:** Wilson–Majorana; C14/C15 interface.
**Live task:** [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
child of Issue 72. **Input commit:**
8316bf4e302d1e3c734f433907e174c983628666, tree
14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

The positive terminal reference already has a proved denominator
bound. This note proves its complete energy-weighted polynomial
estimate, including arbitrary fermion degree, all original sources,
and the full saturation coefficient. A bounded scalar multiplier
is allowed only when its bound holds on the entire compact domain.
The final comparison with a generated physical density states the
additional coefficient bound it needs; it does not assume that bound.

## 1. The actual reference and its terminal constants

Use
[terminal_reference_normalization.md](../../stage45_20261124/sources/terminal_reference_normalization.md)
and its strengthened version
[terminal_normalizer_local_upper.md](../../stage45_20261124/sources/terminal_normalizer_local_upper.md).
The terminal torus has periods \(N_\mu\), volume
\(V=\prod_{\mu=0}^3N_\mu\), and \(L=\max_\mu N_\mu\).
The original complete Majorana field has \(12V=2n\) coordinates,
where \(n=6V\); the Haar change-of-variable exponent is \(d=9V+3\).
These are the source's existing finite-dimensional counts.

The scalar reference \(S\) obeys the proved global lower bound and
the local upper bound about the entire flat set. In particular the
actual positive reference \(S_j^+\) in section 8 of the first source
satisfies the stronger global comparison. Its existing nonnegative
tree-gauge energy is \(E(U)\), with constants
\[
 a=\frac{2c_g}{(27V+6)L^4}>0,\qquad B=60C_{\mathrm{good}}V,
 \qquad S(U)\ge aE(U).
 \tag{1}
\]
The full Haar variables and all holonomies are retained in this
representation. The explicit \(t,s\in(0,1)\) selected in the
local-upper-bound theorem satisfy, for the original full Haar
integrals,
\[
\begin{split}
Z_g&=\int e^{-S(U)/g^2}\,dU,\\
Z_g&\ge s^d\int e^{-S(U)/(2g^2)}\,dU,\\
\mathbb P_{S,g}(\text{the stated temporal event})&\ge t^d,\\
\mathbb E_{S,g}E^{1/4}
&\le s^{-d}\left(\frac{g^2}{2ea}\right)^{1/4}.
\end{split}
\tag{2}
\]
The probability and expectation in (2) use the positive density
\(e^{-S/g^2}/Z_g\). They are not conditional probabilities for
independent ultraviolet cells.

Keep the entire covariant physical terminal operator
\(D_j^{\mathrm{cov}}+m\), its original charge matrix \(C\), and its
full source convention. The terminal reference theorem proves
\[
\begin{split}
|m|&\le\frac1{54N_0^2},\qquad
\|D_j^{\mathrm{cov}}(U)+m\|\le M,\\
w(U)&=
\frac{\operatorname{Pf}\!\left(C(D_j^{\mathrm{cov}}(U)+m)\right)}
     {\operatorname{Pf}C}\\
&\ge
p_{\mathrm{flat}}\,
  1_{\{\text{the stated temporal event}\}}
                    -H_{\mathrm{Pf}}E(U)^{1/4}.
\end{split}
\tag{3}
\]
Here \(M=9+4S_0(e^{-\sigma})\), \(p_{\mathrm{flat}}=
(54N_0^2)^{-n}\), and \(H_{\mathrm{Pf}}\) are exactly its displayed
constants; \(\sigma=(2^{21}\pi^2)^{-1}\).
This is a bound for the complete physical Pfaffian. Its proof
retains the zeros on the flat set and every spinor and color.
It does not divide by \(w(U)\).

For later comparison define the same sufficient constants as that
reference theorem:
\[
 z=\frac12p_{\mathrm{flat}}t^d,\qquad
 g_*=\sqrt{2ea}
 \left[\frac{p_{\mathrm{flat}}(ts)^d}{2H_{\mathrm{Pf}}}\right]^2.
 \tag{4}
\]
Its reference partition function obeys
\(\int e^{-S/g^2}w\,dU\ge zZ_g>0\) when \(0<g\le g_*\).

## 2. An exact energy moment with a quadratic exponential

Let \(0\le\kappa<a/2\) and let \(\alpha>0\) be a real number.
By the global lower bound (1),
\[
\begin{split}
&E^\alpha
\exp\!\left[-\frac{S}{g^2}+\frac{\kappa E}{g^2}\right]\\
&\qquad\le
\exp\!\left[-\frac{S}{2g^2}\right]
\sup_{x\ge0}\left\{
x^\alpha\exp\!\left[-\frac{(a/2-\kappa)x}{g^2}\right]\right\}\\
&\qquad=
\exp\!\left[-\frac{S}{2g^2}\right]
\left[\frac{\alpha g^2}{e(a/2-\kappa)}\right]^\alpha.
\end{split}
\tag{5}
\]
The maximum occurs at \(x=\alpha g^2/(a/2-\kappa)\).
Integrating and applying (2) proves
\[
 \boxed{
 \mathbb E_{S,g}\!\left[
 (E/g^2)^\alpha e^{\kappa E/g^2}\right]
 \le s^{-d}
 \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha.
 }
 \tag{6}
\]
For \(\alpha=0\), the right side is \(s^{-d}\), by the same
argument with the maximum equal to one. Formula (6) controls, in
particular, the square-root and quarter-root moments by taking
\(\alpha=1/2\) and \(\alpha=1/4\). At \(\kappa=0\), multiplication
by \(g^{1/2}\) recovers the last line of (2).

There is a single factor \(s^{-d}\) for the whole fixed terminal
volume. It is not assigned once per rough collar, cell, source, or
scale. Nothing in (6) supplies the local rough charges required by
the compact connected-integration theorem.

## 3. A bounded multiplier requires its actual whole-domain bound

Suppose a specified real scalar function \(f(U)\), appearing in the
exact density, satisfies
\[
                         |f(U)|\le K
 \quad\hbox{for every compact terminal field }U,
 \qquad K\ge0.
 \tag{7}
\]
The symbol \(K\) in this section denotes this scalar bound, not the
curvature constant with the same letter in other reference notes.
For the actual positive terminal reference itself take \(f=0\) and
\(K=0\). No hypothesis (7) is inferred from values on the flat set.

Write \(Z_{g,f}=\int e^{-S/g^2+f}\,dU\) and
\(Z_{\mathrm{ref},f}=\int e^{-S/g^2+f}w\,dU\).
Applying (3) before normalizing gives
\[
\begin{split}
Z_{\mathrm{ref},f}
&\ge
 Z_g\left[
 e^{-K}p_{\mathrm{flat}}t^d
 -e^K H_{\mathrm{Pf}}s^{-d}
                   \left(\frac{g^2}{2ea}\right)^{1/4}
 \right].
\end{split}
\tag{8}
\]
For \(0<g\le e^{-4K}g_*\), the second term in the brackets is at
most half the first term. Since \(Z_{g,f}\le e^K Z_g\),
\[
 \boxed{
 Z_{\mathrm{ref},f}\ge e^{-K}z Z_g>0,\qquad
 \frac{Z_{\mathrm{ref},f}}{Z_{g,f}}\ge e^{-2K}z .
 }
 \tag{9}
\]
The power \(e^{-4K}\) in the coupling condition follows by
squaring the factor \(e^{-2K}\) in the bound for \(g^{1/2}\).
No positivity of the physical Pfaffian at every field is assumed.

The accumulated flat Gaussian variation in
[gaussian_holonomy_factor.md](gaussian_holonomy_factor.md), equation
(11), is proved only for flat histories. It cannot be substituted
for \(K\) in (7) without an additional estimate on the entire compact
terminal domain. In particular this note does not define a new
field map to extend that flat function.

## 4. Every source coefficient and every terminal degree

Use exactly the projective exterior norm and source weights of
[complete_terminal_source_interface.md](../../stage45_20261124/sources/complete_terminal_source_interface.md),
with fermion radius \(h=M^{-1/2}\). The notation
\(\|P(U,\lambda,\eta)\|_{h,\eta}\) denotes its complete polynomial
norm, including all original source labels and any specified
commuting coefficient marks at their fixed radii.
Every mark-dependent part of the original measure must first be
included, with its exact coefficients, in \(P\). The positive
reference measure in (2) is fixed while these coefficients are
taken.

For every full polynomial \(P\), the complementary-Pfaffian estimate
from that source is
\[
\left\|
 \int d_C\lambda\,
  e^{-\lambda^TC(D_j^{\mathrm{cov}}+m)\lambda/2}
                        P(U,\lambda,\eta)
\right\|_\eta
\le M^n\|P(U,\lambda,\eta)\|_{h,\eta}.
\tag{10}
\]
For a fermion degree \(r\), its complementary Pfaffian has bound
\(M^{n-r/2}\); odd complementary size gives zero. At \(r=2n\)
the complementary Pfaffian is exactly one. Thus (10) also covers
complete saturation when the physical scalar Pfaffian vanishes.
It uses neither a physical inverse nor a normalized Gaussian at a
singular operator.

Suppose the actual complete coefficient envelope has the bound
\[
\|P(U,\lambda,\eta)\|_{h,\eta}
\le e^{\kappa E(U)/g^2}
       \sum_\alpha B_\alpha\big(E(U)/g^2\big)^\alpha,
\qquad B_\alpha\ge0,
\quad 0\le\kappa<a/2,
\tag{11}
\]
where the specified finite or countable set of exponents is
nonnegative and the right side below is summable. The numbers
\(B_\alpha\) already bound the sum of all source and commuting
coefficients; they are not coefficientwise estimates missing an
eventual source sum.

Combining (6), (7), (9), and (10), in that order before source
normalization, gives
\[
\boxed{
\frac{
\left\|
 \int dU\,d_C\lambda\,
  e^{-S/g^2+f-\lambda^TC(D_j^{\mathrm{cov}}+m)\lambda/2}
                         P(U,\lambda,\eta)
\right\|_\eta}
{Z_{\mathrm{ref},f}}
\le
\frac{e^{2K}M^n}{z\,s^d}
\sum_\alpha B_\alpha
 \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha .
}
\tag{12}
\]
The term for \(\alpha=0\) in this formula means \(B_0\).
Nonnegative summability justifies the entire coefficient and
exponent sums. There is no source-degree cutoff in (12).

An arbitrary bounded gauge spectator of compact supremum at most
one may multiply \(P\) before the integral; the same bound then
applies. Thus (12), when its actual envelope has been proved,
also controls that supremum-only spectator class. It is not
restricted to time-slice observables or merely to linear canonical
fermion sources.

## 5. The exact physical-density comparison and its missing input

Consider an actual unnormalized terminal density written by exact
factorization as
\[
 e^v
 e^{-S/g^2+f-\lambda^TC(D_j^{\mathrm{cov}}+m)\lambda/2}
                         R(U,\lambda,\eta).
 \tag{13}
\]
Here \(e^v\) is only a field-independent, source-independent scalar
vacuum factor. Its exact value, including all instances of (5)
and (12) in the companion Gaussian note, is retained in (13).
All other factors remain in the complete polynomial \(R\):
original and retained sources, contact terms, signed mass terms,
reference compensators, the original scalar compensation divided
by \(g^2\), and all higher retained degrees.
On the real physical domain \(v\) is real and
\(Z_{\mathrm{phys}}(0)\) is real in the original Majorana
orientation. The lifted reference and scalar vacuum factors in
(13) are positive. These real-domain statements are used for the
ordered inequality (15); for a complex deformation the same norm
argument gives a disk avoiding zero instead.

Suppose (11) has actually been established for
\(R(U,\lambda,0)-1\), with coefficients \(B_{\alpha,0}\), and for
the entire \(R(U,\lambda,\eta)\), with coefficients \(B_\alpha\).
For simplicity use the same \(\kappa<a/2\), enlarging it within
that interval if necessary. If
\[
 \frac{e^{2K}M^n}{z\,s^d}
 \sum_\alpha B_{\alpha,0}
   \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha
                       \le\frac12,
 \tag{14}
\]
then (12) applied to the exact empty-source difference proves
\[
 Z_{\mathrm{phys}}(0)
              \ge\frac12 e^v Z_{\mathrm{ref},f}>0.
 \tag{15}
\]
The complete normalized physical generating polynomial consequently
obeys
\[
 \left\|
       \frac{Z_{\mathrm{phys}}(\eta)}{Z_{\mathrm{phys}}(0)}
 \right\|_\eta
 \le
 \frac{2e^{2K}M^n}{z\,s^d}
 \sum_\alpha B_\alpha
   \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha.
 \tag{16}
\]
The exact \(e^v\) cancels only at this last ratio. Its value has
not been set to one in any preceding identity.

For example, a complete scalar coefficient bound
\(\|Q\|\le\lambda E\), \(0\le\lambda<a/2\), gives
\[
\|e^{-Q/g^2}-1\|
\le\lambda(E/g^2)e^{\lambda E/g^2}.
\tag{17}
\]
Its contribution to the left side of (14) is at most
\[
              \frac{e^{2K}M^n}{z\,s^d}
                         \frac{\lambda}{e(a/2-\lambda)}.
\tag{18}
\]
There is no additional power of \(g\) in (18).
Small coupling alone does not make a fixed uncompensated classical
quadratic coefficient small. Constant and linear coefficients
that do not obey the stated energy bound remain in the exact
remainder and require their own estimate.

Equations (6), (9), and (12) are proved estimates for the stated
actual positive reference and every complete polynomial satisfying
the displayed envelope. Equations (14)–(16) are a sufficient
physical comparison, not a claim that the generated \(R\) satisfies
(11) or (14). The complete off-flat Gaussian envelope, nonlinear
output bounds, common physical source radii, and membership of the
actual critical mass trajectory remain separate obligations.
Neither C14 nor C15 receives completion credit from this note.

## 6. Conversion to the unchanged C10 density

The integrated bound (16) can be converted to the actual C10
reference, provided the full coefficient-energy estimate is also
proved at its required fermion radius. Let \(H\ge2\) be that fixed
radius, and let \(B_{\alpha,H}\) be the coefficients in (11) for
the complete \(R(U,\lambda,\eta)\) at radius \(H\).
No smaller radius is silently substituted for \(H\).
For the actual physical mean-source family, the radius and the
entire contact translation are exactly (14)–(17) of
[complete_terminal_source_interface.md](../../stage45_20261124/sources/complete_terminal_source_interface.md).
Additional original insertions require their complete transported
polynomial, including every induced contact, in the same estimate.

The source's local-upper-bound proof has
\[
 E_{\max}=12V+12,\qquad
 u_{\mathrm{good}}=
 \min\left\{\frac14,\frac2\pi
               \sqrt{\frac{e_{\mathrm{good}}}{E_{\max}}}\right\},
 \qquad
 Z_g\ge
 u_{\mathrm{good}}^d
 \exp\!\left[-\frac{B\pi^2u_{\mathrm{good}}^2E_{\max}}{4g^2}\right].
 \tag{19}
\]
Here \(e_{\mathrm{good}}\) is the actual energy neighborhood on
which the upper comparison for \(S\) holds. The same maximization
as (5), now without an integral, gives
\[
 \sup_U\|R(U,\lambda,\eta)\|_{H,\eta}
 \le
 e^{aE_{\max}/(2g^2)}
 \sum_\alpha B_{\alpha,H}
      \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha .
 \tag{20}
\]
Thus no pointwise field cutoff is used to obtain this compact bound.

The unchanged C10 reference is
\(\pi_j(U)dU\,d\gamma_0(\lambda)\), with
\[
 d\gamma_0(\lambda)=2^{-n}d_C\lambda\,
                         e^{-\lambda^TC\lambda},\qquad
 \pi_j(U)\ge e^{-32V/g_{\mathrm{last}}^2}.
 \tag{21}
\]
The lower bound is the exact last normalized-kernel bound from
the source; \(g_{\mathrm{last}}>0\) is its original last width.
The exterior norm of the complete remaining quadratic exponential
is at most \(e^{nH^2(M+2)}\). Combining (9), (14), (19)–(21) gives
for the normalized density in precisely that reference
\[
\boxed{\begin{split}
\|\rho_{\mathrm{phys}}/Z_{\mathrm{phys}}(0)\|_{H,\eta}
\le{}&
\frac{2^{n+1}e^{2K}}{z\,u_{\mathrm{good}}^d}
\exp\!\left[
 nH^2(M+2)+\frac{32V}{g_{\mathrm{last}}^2}
 +\left(\frac{B\pi^2u_{\mathrm{good}}^2}{4}
                         +\frac a2\right)\frac{E_{\max}}{g^2}
 \right]\\
&\quad\times
 \sum_\alpha B_{\alpha,H}
      \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha .
\end{split}}
\tag{22}
\]
The original scalar vacuum \(e^v\) cancels exactly between the
density and its scalar partition function in this formula.
All coefficient sums have the same aggregation as in the stated
complete envelope; an integrated source estimate alone is not
substituted for that envelope.

At fixed terminal geometry, physical resolution, source weights,
positive \(g\), and positive last width, (22) is independent of
ultraviolet depth if its displayed \(B_{\alpha,H}\) budget is.
It is a quantitative conversion to the existing joint norm,
with no alteration of sources. Establishing that actual budget,
and the scalar smallness condition (14), remains necessary.

