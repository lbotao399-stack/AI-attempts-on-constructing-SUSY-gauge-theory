# A signed terminal normalization theorem, including flat holonomy zero modes

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/terminal_normalization`. Date: 25 November 2026, America/Los_Angeles.
Task: [Cliff40 18, Issue #152][task], parent [W7, Issue #121][parent].
Route: Wilson–Majorana. Main input:
`8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Frozen milestone: C18. This is a terminal theorem on an explicitly admitted
endpoint class. It does not establish admission of the tuned histories, C18,
or a score change. No Lean theorem or formal verification is claimed.

The first missing estimate was a lower bound for the *signed* terminal
Berezin integral, uniform in the ultraviolet cutoff at fixed physical period.
The antiperiodic free gap alone does not give it: a flat gauge holonomy can
cancel the spin boundary condition. We prove that obstruction, an explicit
reference-based good/complement criterion, and a nonempty interacting
endpoint class for which the criterion is replaced by a direct, quantitative
all-field argument.

## 1. Terminal geometry, orientation, scalar factors and sources

Keep the October route's terminal lattice
\(\Lambda_0=(\mathbb Z/L_p\mathbb Z)^4\), with fixed physical period label
\(p\) and fixed integer terminal side \(L_p\ge1\). Spatial fermions are
periodic; temporal fermions are antiperiodic; gauge links are periodic.
The ultraviolet cutoff is indexed by \(N\). The number of terminal sites
\(V=L_p^4\), and the number of internal Grassmann generators \(12V\),
do not depend on \(N\). All four spinor and all three adjoint-colour entries
are retained. The analytic formulas apply to every positive integer
\(L_p\). For physical use in the October schedule one imposes
\(4\mid L_p\), as required by its [`Schedule.period_four`][scale]; odd blocking
ratios do not make the terminal period odd.

Use the original unitary charge-conjugation matrix \(C\) on the full
site, spinor and colour space, with the original Berezin orientation
\[
 \int d\chi\,e^{-\chi^{\mathsf T}CA\chi/2}=\operatorname{Pf}(CA).
 \tag{1}
\]
The canonical Wilson measure is \(d_C\chi=d\chi/\operatorname{Pf}(C)\).
The raw October convention and this convention differ by exactly that
displayed constant; \(|\operatorname{Pf}(C)|=1\). It is never replaced by
the sign of a determinant.

The original quaternionic matrix \(B=C\gamma_5\) obeys
\(B^TCB=C\), \(\det B=1\), and \(B\overline B=-I\), as proved with
the full source algebra in [W2, Sections 1–3][reality]. For the real
operators used here, \(\overline D=BDB^{-1}\) and \((CD)^T=-CD\).
Consequently their normalized Pfaffians are real. Strict accretivity,
when invoked below, fixes the sign by a homotopy; it is a separate step.

Let \(v_{N,p}\) be a **given** real, source-independent scalar accumulated
by exact blocking, including every scalar Jacobian and Gaussian factor
assigned to that vacuum coordinate. Write the actual terminal density as
\[
 \mathcal Z_{N,p,0}(U,\chi,\eta)
 =e^{v_{N,p}}\widehat\rho_{N,p}(U)
   e^{-\chi^{\mathsf T}CD(U)\chi/2-W(U,\chi,\eta)}.
 \tag{2}
\]
Here \(\widehat\rho_{N,p}\ge0\) is the actual remaining body. The physical
external sources are denoted by the original \(\eta\): every retained tag,
its support, its radius, and every contact term are kept. At zero sources
\(W\) has zero scalar coefficient. If a scalar has not been extracted in
the input density, take \(v_{N,p}=0\); do not determine it from the unknown
signed partition. Source-only scalar terms stay in \(W(U,\chi,\eta)\).

Define only the explicitly vacuum-subtracted terminal integral
\[
 \widehat Z_{N,p}(\eta)
 =\int dU\,\widehat\rho_{N,p}(U)
       \int d_C\chi\,
       e^{-\chi^{\mathsf T}CD(U)\chi/2-W(U,\chi,\eta)}.
 \tag{3}
\]
Here \(Z_{N,p}\) denotes integration with the raw \(d\chi\) convention.
The canonical physical integral with \(d_C\chi\) is exactly
\(e^{v_{N,p}}\widehat Z_{N,p}\). The exact raw and normalized source identities are
\[
 Z_{N,p}(\eta)=e^{v_{N,p}}\operatorname{Pf}(C)\widehat Z_{N,p}(\eta),
 \qquad
 \frac{Z_{N,p}(\eta)}{Z_{N,p}(0)}
 =\frac{\widehat Z_{N,p}(\eta)}{\widehat Z_{N,p}(0)}.
 \tag{4}
\]
No assertion about \(v_{N,p}\), the original hopping-field rescaling,
or admission of an actual history is hidden in (4).

## 2. The entire antiperiodic free reference and its exact Pfaffian

Take precisely the full family \(D_{0,1}\) of [W4, equation (4)][free],
with \(a=1\), and its thermal periodization proved in the
[free-reference bridge, equation (22)][bridge]. Write \(q\) for a momentum
on the complete terminal grid:
\[
 q_0=\frac{(2r_0+1)\pi}{L_p},\qquad
 q_i=\frac{2r_i\pi}{L_p}\quad(i=1,2,3),
 \qquad r_\nu\in\mathbb Z/L_p\mathbb Z,
 \tag{5}
\]
with each coordinate represented in \([-\pi,\pi]\). Thus
\(\lvert q\rvert\ge\pi/L_p\). The full covariance is
\[
 D_{0,1}(q)^{-1}
 =\frac12 I
 +\sum_{n\in\mathbb Z^4}
 \prod_{\nu=0}^3
 \left[\frac{2\sin(q_\nu/2)}{q_\nu+2\pi n_\nu}\right]^2
 \left[i\gamma_\nu(q_\nu+2\pi n_\nu)\right]^{-1}.
 \tag{6}
\]
Repeated \(\nu\) in the last bracket means its full four-direction Clifford
contraction. Removable quotients have the W4 value. Every continuum image,
every spinor entry and the three-colour identity are included. W4's positive
weights sum to one, so the absolutely convergent sum gives
\[
 \|D_{0,1}^{-1}\|\le\frac12+\frac{L_p}{\pi},
 \qquad
 \sigma_{\min}(D_{0,1})\ge
        \left(\frac12+\frac{L_p}{\pi}\right)^{-1}.
 \tag{7}
\]
This is a singular-value gap. Since every nonconstant summand in (6) is
anti-Hermitian, the distinct accretivity estimate is
\[
 \operatorname{Re}D_{0,1}
 =\frac12D_{0,1}^{\dagger}D_{0,1}
 \ge\frac12\left(\frac12+\frac{L_p}{\pi}\right)^{-2}I,
 \qquad \|D_{0,1}\|\le2.
 \tag{8}
\]
The equality follows by multiplying
\(D_{0,1}^{-1}+D_{0,1}^{-\dagger}=I\) on the left by
\(D_{0,1}^{\dagger}\) and on the right by \(D_{0,1}\).

For an exact scalar formula, define the real four-vector appearing in the
entire Clifford term by
\[
 b_\nu(q)=
 \sum_{n\in\mathbb Z^4}
 \prod_{\rho=0}^3
 \left[\frac{2\sin(q_\rho/2)}{q_\rho+2\pi n_\rho}\right]^2
 \frac{q_\nu+2\pi n_\nu}{|q+2\pi n|^2}.
 \tag{9}
\]
Then \(D_{0,1}^{-1}=I/2-i\gamma_\nu b_\nu\). Clifford multiplication gives
the determinant of the complete operator at each momentum, and the physical
Pfaffian is
\[
 \boxed{
 \frac{\operatorname{Pf}(CD_{0,1})}{\operatorname{Pf}(C)}
 =\prod_{q\ \mathrm{in}\ (5)}
       \left(\frac14+\sum_{\nu=0}^3 b_\nu(q)^2\right)^{-3}
 \ge\left(\frac12+\frac{L_p}{\pi}\right)^{-6V}>0.}
 \tag{10}
\]
The exponent three includes the three adjoint colours; the full determinant
has exponent six. The sign in (10) is fixed independently of the square:
the original quaternionic reality makes the normalized Pfaffian real, and
the homotopy \((1-t)I+tD_{0,1}\) is strictly accretive by (8). Its Pfaffian
never vanishes and equals one at \(t=0\). This proves the positive sign.

For use in the complete connected-log theorem [W5, equations (19)–(25)][log],
set \(\Gamma^2=1/2+L_p/\pi\), \(h=2\Gamma\), and use its original rooted
coefficient norm at \(\alpha=0\). In the next display the symbol
\(q\) has W5's meaning of convergence majorant; the momentum in (5) is
no longer an argument of that inequality. The full covariance obeys
\[
 \| (CD_{0,1})^{-1}\|_{1,0}
 \le\sqrt{12V}\left(\frac12+\frac{L_p}{\pi}\right),
 \qquad
 q\le2\varepsilon\sqrt{12V}.
 \tag{11}
\]
The first inequality is Cauchy–Schwarz on every complete row.
In particular \(\varepsilon\le1/(4\sqrt{12V})\) gives \(q\le1/2\),
and the real complete soul satisfies
\[
 e^{-2V\varepsilon}
 \le\langle e^{-W}\rangle_{D_{0,1}}
 \le e^{2V\varepsilon}.
 \tag{12}
\]
The logarithm, its vacuum term, all fermion degrees and all source contacts
are those of W5; the complete source norm is a separate input when sources
are present. Equations (7)–(12) involve no ultraviolet cutoff.

## 3. A flat holonomy cancels the antiperiodic gap

Set every spatial link to the identity and every temporal fundamental link
to
\[
 U_0=\exp\!\left(\frac{i\pi\sigma_3}{2L_p}\right).
 \tag{13}
\]
All plaquettes are the identity, while the temporal Polyakov loop equals
\(i\sigma_3\). Its adjoint action has eigenvalues \(1,-1,-1\).
The corresponding one-link adjoint phases on the two charged colour
directions are \(e^{i\pi/L_p}\) and \(e^{-i\pi/L_p}\). Multiplying a charged
colour eigenvector by the antiperiodic temporal wave with the opposite phase
makes its covariant temporal translation exactly one. Spatial translations
are also one. Consequently, for the full bare Wilson operator at mass zero,
\[
 D_W(0;U)\chi=0
 \tag{14}
\]
on two charged-colour zero modes for **each** of the four spinor entries:
eight independent internal zero modes. The neutral colour retains the
antiperiodic condition. No spinor or colour field has been deleted in this
calculation.

This works at every \(L_p\), including every allowed \(4\)-divisible
terminal period. It proves that a plaquette-only healthy
condition, even with all plaquettes exactly one, cannot supply a strictly
positive uniform terminal Dirac gap. Periodic-supertrace positivity is not
being invoked. The retained-source polynomial can have nonzero coefficients
that saturate these eight zero modes even though its vacuum Pfaffian is zero.
Dividing those coefficients by a pointwise Pfaffian would lose them.

## 4. An inverse-free bound for every terminal source coefficient

Let \(I\) denote any canonical subset of the full \(12V\) internal labels,
and let \(\chi_I\) be its ordered monomial. This labels the complete exterior
basis; it does not restrict the physical field. Direct Berezin integration
gives
\[
 \int d_C\chi\,e^{-\chi^{\mathsf T}CD\chi/2}\chi_I
 =\begin{cases}
   \displaystyle\frac{\epsilon(I)}{\operatorname{Pf}(C)}
      \operatorname{Pf}[(CD)_{I^c,I^c}],& |I|\text{ even},\\
   0,&|I|\text{ odd},
  \end{cases}
 \tag{15}
\]
where \(\epsilon(I)\in\{1,-1\}\) is fixed by the original ordered
Berezin convention, including the sign from the negative Gaussian exponent.
The companion verifier calculates this sign by two independent procedures
for every subset in its complete twelve-generator fixtures.
This reproduces the inverse-free complete-minor mechanism already present
in [the physical normalization packet, Section 2][transfer]. Its use below
in a global norm for the entire nonlinear soul and source algebra is the
additional endpoint statement.

Every principal submatrix of \(CD\) has norm at most \(\|D\|\). Squaring its
Pfaffian and bounding its determinant by its singular values therefore gives
\[
 \left|\int d_C\chi\,e^{-\chi^{\mathsf T}CD\chi/2}\chi_I\right|
 \le\|D\|^{6V-|I|/2}.
 \tag{16}
\]
For an empty complement the right side is one, also when \(D=0\).
For a nonempty complement and \(D=0\) it is zero. Thus no inverse is taken
at any rough-field, holonomy or near-zero configuration.

For the complete joint polynomial or absolutely summable source series
\(F(U,\chi,\eta)=\sum_{I,K}F_{I,K}(U)\chi_I\eta_K\), apply (16) to every
coefficient before summing. With the original product source radius
\(|\eta_K|_{\rm src}\),
\[
 \left\|\int d_C\chi\,e^{-\chi^{\mathsf T}CD\chi/2}F\right\|_{\rm src}
 \le\sum_{I,K}|F_{I,K}|\,|\eta_K|_{\rm src}
                       \|D\|^{6V-|I|/2}.
 \tag{17}
\]
Odd-complement terms vanish. Including their nonnegative majorants is
harmless. Every coincident contact and every saturated coefficient remains.

For any \(R>0\) with \(\|D\|\le R\), this can equivalently be written as
\[
 \left\|\int d_C\chi\,e^{-\chi^{\mathsf T}CD\chi/2}F\right\|_{\rm src}
 \le R^{6V}\sum_{I,K}|F_{I,K}|R^{-|I|/2}|\eta_K|_{\rm src}.
 \tag{18}
\]
The sum on the right is a **global** coefficient norm, not W5's rooted norm.
Its submultiplicativity follows directly by retaining the Grassmann signs
in multiplication and then applying the triangle inequality. This norm
distinction is essential.

## 5. A reference-based signed good/complement criterion

Let \(\mathcal G_{N,p}\) be a measurable set of the actual compact gauge
domain. On this set perform an exact change of Gaussian reference:
\[
 \frac12\chi^{\mathsf T}CD(U)\chi+W(U,\chi,\eta)
 =\frac12\chi^{\mathsf T}CD_{0,1}\chi
 +\left\{\frac12\chi^{\mathsf T}C[D(U)-D_{0,1}]\chi
                 +W(U,\chi,\eta)\right\}.
 \tag{18a}
\]
Assume that, after a gauge transformation if needed, the **entire expression
in braces** has the real W5 rooted norm at zero sources bounded by
\(\varepsilon_p\le1/(4\sqrt{12V})\). On the complement, (20) continues
to use the original \(D(U)\) and \(W\) from (2). This is a change of
reference for the same density; no physical term is removed.
A gauge transformation acts
on all adjoint fields and original sources; its determinant on the Grassmann
space is one. No gauge Jacobian is introduced by this pointwise estimate.

Suppose the following **unnormalized body and absolute-complement inputs**
are supplied uniformly in \(N\):
\[
 \int_{\mathcal G_{N,p}}dU\,\widehat\rho_{N,p}(U)\ge b_p>0,
 \tag{19}
\]
\[
 \int_{\mathcal G_{N,p}^{c}}dU\,\widehat\rho_{N,p}(U)
 \sum_I\left|(e^{-W(U,\chi,0)})_I\right|
                \|D(U)\|^{6V-|I|/2}
 \le\frac{b_p}{2}
 \frac{\operatorname{Pf}(CD_{0,1})}{\operatorname{Pf}(C)}
 e^{-2V\varepsilon_p}.
 \tag{20}
\]
These are bounds on the actual body and finite coefficient polynomials;
they do not divide by the unknown signed partition. On the good set the
integrand has the positive sign proved in (10) and (12). On the complement
its full absolute value is paid by (17). Therefore
\[
 \boxed{
 |\widehat Z_{N,p}(0)|\ge
 \frac{b_p}{2}
 \frac{\operatorname{Pf}(CD_{0,1})}{\operatorname{Pf}(C)}
 e^{-2V\varepsilon_p}
 \ge\frac{b_p}{2}
 \left(\frac12+\frac{L_p}{\pi}\right)^{-6V}
 e^{-2V\varepsilon_p}>0.}
 \tag{21}
\]
For a real terminal density the absolute values can be removed and the
vacuum-subtracted partition is positive. All gauge configurations are still
integrated. In particular, (20) is an actual supplier obligation; neither
antiperiodicity nor positivity of the body proves it.

## 6. A nonempty interacting compact-gauge endpoint class with explicit constant

There is also an all-field mechanism that proves terminal normalization
without requiring (20) for the unperturbed endpoint. It uses the ordinary
Wilson action, the full compact gauge domain, and the original massless
Wilson–Majorana operator. It is an endpoint witness, not a claim that the
interacting renormalized soft mass has already been tuned.

Write the dimensionless gauge action without its coupling as
\[
 S_{\rm g}(U)=\sum_{x,\,\mu<\nu}
       \left(1-\frac12\operatorname{Re}\operatorname{tr}_{2}U_{x,\mu\nu}\right),
 \qquad 0\le\beta\le\overline\beta_p<\infty.
 \tag{22}
\]
Thus the original gauge weight is \(e^{-\beta S_{\rm g}}\), with six
plaquettes and four independently Haar-distributed oriented positive links
per site. This equals the canonical convention \(S_W/g^2\) with
\(\beta=4/g^2\); only the placement of the displayed coupling has changed.

Let \(T_\nu(U)\) be the complete adjoint covariant translation including the
temporal seam. It is unitary for every compact field. The exact massless
Wilson operator obeys
\[
 \operatorname{Re}D_W(0;U)
 =\frac12\sum_{\nu=0}^3(I-T_\nu)^{\dagger}(I-T_\nu)\ge0,
 \qquad \|D_W(0;U)\|\le8.
 \tag{23}
\]
For the norm, the operator
\(\tfrac12[(I-\gamma_\nu)T_\nu+(I+\gamma_\nu)T_\nu^{\dagger}]\)
is unitary, by \(\gamma_\nu^2=I\) and commutation of spin and translations.
Each directional Wilson summand consequently has norm at most two.
The thermal sign has modulus one and changes none of these facts.

For every real \(m>0\), \(D_W(0;U)+mI\) is strictly accretive, has the
original quaternionic reality, and its \(C\)-multiple is antisymmetric.
The homotopy to the identity proves its normalized Pfaffian positive.
Polynomial continuity at \(m\downarrow0\) gives the all-field statement
\[
 \frac{\operatorname{Pf}(CD_W(0;U))}{\operatorname{Pf}(C)}\ge0
 \quad\text{for every compact }U.
 \tag{24}
\]
Zeros are allowed, including (13). The proof does not infer a Pfaffian sign
from a positive determinant.

At the identity field the exact full Wilson symbol gives
\[
 \sigma_{\min}(D_W(0;1))
 =2\sin\frac{\pi}{2L_p}.
 \tag{25}
\]
Indeed the squared singular value is
\[
 2\sum_\nu(1-\cos q_\nu)
 +2\sum_{\nu<\rho}(1-\cos q_\nu)(1-\cos q_\rho),
 \tag{26}
\]
whose minimum is attained at \((q_0,q_1,q_2,q_3)=(\pi/L_p,0,0,0)\).

Set, for the following explicit neighborhood calculation,
\[
 s_p=\sin\frac{\pi}{2L_p},\qquad r_p=\frac{s_p}{16},\qquad
 H_p=\frac{r_p-\sin r_p\cos r_p}{\pi}>0.
 \tag{27}
\]
Require each fundamental link to have class angle at most \(r_p\).
Its adjoint link differs from one by at most \(2\sin r_p\le2r_p\).
All eight hopping terms together therefore give
\[
 \|D_W(0;U)-D_W(0;1)\|\le16r_p=s_p,
 \qquad \sigma_{\min}(D_W(0;U))\ge s_p.
 \tag{28}
\]
The normalized Pfaffian on this neighborhood is at least \(s_p^{6V}\)
by (24) and the product of all singular values. For probability Haar measure
on \(SU(2)\), the class-angle density is \(2\sin^2\theta/\pi\), so the
one-link neighborhood has exact measure \(H_p\). Its four-link-per-site
product measure is \(H_p^{4V}\). Every plaquette there satisfies
\(\|I-U_{x,\mu\nu}\|\le4r_p\), whence
\[
 1-\tfrac12\operatorname{Re}\operatorname{tr}_2 U_{x,\mu\nu}
 =\tfrac12\|I-U_{x,\mu\nu}\|^2\le8r_p^2,
 \qquad S_{\rm g}(U)\le48r_p^2V.
 \tag{29}
\]
The complement contributes nonnegatively by (24). Consequently the actual
compact, interacting Wilson–Majorana partition has the explicit lower bound
\[
 \boxed{
 \int dU\,e^{-\beta S_{\rm g}(U)}
       \frac{\operatorname{Pf}(CD_W(0;U))}{\operatorname{Pf}(C)}
 \ge c_{p,0}:=
 e^{-48\overline\beta_p r_p^2V}\,H_p^{4V}s_p^{6V}>0.}
 \tag{30}
\]
This integrates the whole compact domain, including all rough fields and
flat holonomies. Its gauge coupling and link-dependent gluino operator
remain interacting. No external concentration weight is used.

Now allow an arbitrary cutoff-indexed complete, jointly even, real,
gauge-invariant soul \(W_{N,p}(U,\chi,\eta)\), and the exact scalar
\(e^{v_{N,p}}\), with \(0\le\beta_{N,p}\le\overline\beta_p\). At zero
sources require only the global coefficient bound
\[
 \sup_U\sum_I
       |(W_{N,p}(U,\chi,0))_I|\,8^{-|I|/2}
 \le\delta_p,
 \qquad
 \delta_p\le
 \log\!\left(1+\frac{c_{p,0}}{2\,8^{6V}}\right).
 \tag{31}
\]
All induced quadratic and higher terms are permitted. The internal field
radius of this global norm is \(1/\sqrt8\); it is **not** the \(h\) of
the connected logarithm in (11). Submultiplicativity and (18), with
\(R=8\), give the fully nonlinear, inverse-free difference estimate
\[
 \left|\widehat Z_{N,p}(0)
 -\int dU\,e^{-\beta_{N,p}S_{\rm g}(U)}
       \frac{\operatorname{Pf}(CD_W(0;U))}{\operatorname{Pf}(C)}\right|
 \le8^{6V}(e^{\delta_p}-1)\le\frac{c_{p,0}}2.
 \tag{32}
\]
Here \(e^{-\beta S_{\rm g}}\le1\) and the compact product Haar mass is one.
No reference inverse was used on the complement. Therefore the
interacting endpoint class (31), which contains the strict-inequality open
neighborhood, satisfies
\[
 \boxed{\widehat Z_{N,p}(0)\ge c_p:=\frac{c_{p,0}}2>0
          \quad\text{for every }N.}
 \tag{33}
\]

For the smallest period allowed by `period_four`, \(L_p=4\), these constants
are completely explicit:
\[
 V=256,\quad s_p=\frac{\sqrt{2-\sqrt2}}2,\quad
 r_p=\frac{\sqrt{2-\sqrt2}}{32},\quad
 c_p=\frac12 e^{-12\overline\beta_p(2-\sqrt2)}
 \left[\frac{r_p-\sin r_p\cos r_p}{\pi}\right]^{1024}
 \left(\frac{2-\sqrt2}{4}\right)^{768}.
 \tag{33a}
\]

The class is nonempty with genuinely nonzero higher interactions. For
example the local, gauge-invariant, real quartic
\[
 W_{N,p}=t\sum_{x\in\Lambda_0}
       (\chi_x^{\mathsf T}C_{\rm site}\chi_x)^2,
 \qquad 0<|t|\le\frac{8\delta_p}{15V},
 \tag{34}
\]
has global norm \(15V|t|/8\) in (31), in the original canonical charge
basis used by the exact verifier. The calculation keeps every colour and
spinor: the bilinear has six independent antisymmetric pairs, its square
has fifteen degree-four terms of coefficient magnitude eight, and
\(15\cdot8\cdot8^{-2}=15/8\) at each site. Reality follows because the
original mass bilinear is real in the W1 involution; gauge invariance follows
from preservation of the colour inner product. This witness does not claim
that a tuned history generates exactly (34).

## 7. All original terminal sources and the remaining induction obligation

If the **complete original source family** also obeys the global norm
\[
 \sup_U\sum_{I,K}|(W_{N,p})_{I,K}(U)|
      8^{-|I|/2}|\eta_K|_{\rm src}\le M_p<\infty,
 \tag{35}
\]
then (18) applied to the full exponential, followed by (33), proves
\[
 \left\|\frac{\widehat Z_{N,p}(\eta)}
                    {\widehat Z_{N,p}(0)}\right\|_{\rm src}
 \le\frac{2\,8^{6V}e^{M_p}}{c_{p,0}}.
 \tag{36}
\]
Linear physical source couplings are included in \(W_{N,p}\), as in W5.
Additional insertion polynomials may instead be kept outside its exponential
and bounded by (18) coefficient by coefficient. Arbitrarily many time-labelled
tags are allowed when the displayed original weighted coefficient sum is
finite. Neither (31) nor a source-free gap implies (35).

Equations (30)–(36) are uniform in ultraviolet cutoff because the terminal
dimension, \(\overline\beta_p\), \(\delta_p\), and \(M_p\) are fixed for
the stated physical period. Their potentially large dependence on \(p\)
and on physical volume is fully displayed. They do not prove the later
infinite-volume limit or control source transport through all blocking
levels. In particular, task 18's endpoint acceptance does not by itself
satisfy the full C18 induction criterion.

### A stronger signed-mass endpoint using the existing physical-transfer bound

The repository already proves, in the same normalized unfluxed thermal
Wilson–Majorana theory,
\[
 Z_m\ge(1+m)^{6V}Z_{\rm gauge},\qquad m>-1,
 \qquad Z_{\rm gauge}=\int dU\,e^{-\beta S_{\rm g}(U)}.
 \tag{37}
\]
This is the **imported** [coupling-independent physical-transfer theorem,
equations (7), (10)][transfer], not a new conclusion of this note. It holds
even at signed masses where a background Pfaffian is negative. The new
consequence below is its complete nonlinear soul and source extension at
the fixed terminal dimension. Equations (23)–(36) also provide a separate
direct proof of a nonempty mass-zero class without importing (37).

Keep exactly the canonical interval \(|m|\le1/2592\). Its full operator
bound is \(\|D_W(m;U)\|\le20737/2592\). Require the global norm of the
complete zero-source soul at internal radius \(\sqrt{2592/20737}\) to obey
\[
 \sup_U\sum_I |W_I(U)|
        \left(\frac{2592}{20737}\right)^{|I|/2}
 \le\log\!\left[1+\frac12
             \left(\frac{2591}{20737}\right)^{6V}\right].
 \tag{38}
\]
Using (18), the complete exponential difference is bounded by
\(\tfrac12(2591/2592)^{6V}Z_{\rm gauge}\). Subtracting it from (37)
proves the signed, interacting endpoint bound
\[
 \boxed{
 \widehat Z_{N,p}(0)
 \ge\frac12\left(\frac{2591}{2592}\right)^{6V}Z_{\rm gauge}
 \ge\frac12\left(\frac{2591}{2592}\right)^{6V}
             e^{-12\overline\beta_p V}>0.}
 \tag{39}
\]
The last inequality uses all \(6V\) plaquettes and their action bound two.
The first bound and the allowed soul radius (38) do not depend on the gauge
coupling. Their retained \(Z_{\rm gauge}\) is the actual integral at the
same \(\beta\); it is not set to one.

If the full original source coefficient norm at that same internal radius
is at most \(M_p\), the **same** pure-gauge integral appears in the numerator
bound from (18) and cancels in the physical ratio. Therefore
\[
 \boxed{
 \left\|\frac{\widehat Z_{N,p}(\eta)}
                   {\widehat Z_{N,p}(0)}\right\|_{\rm src}
 \le2\left(\frac{20737}{2591}\right)^{6V}e^{M_p}.}
 \tag{40}
\]
All powers of the interaction and every source degree are retained.
The scalar factor in (4) cancels exactly, and no additional
\(e^{\beta V}\) numerator/denominator loss is introduced. The displayed
physical-volume dependence is still explicit. The small global radius
(38) must be supplied for the actual endpoint; the positive transfer of
the unperturbed Wilson action does not make an arbitrary effective soul
satisfy it. The signed mass interval is a bare coordinate interval, not
an established zero-soft-mass trajectory.

The exact remaining supplier is now concrete: show that the same tuned
Wilson–Majorana histories deliver (2), with the actual accumulated scalar,
and either (19)–(20) relative to the complete \(D_{0,1}\) reference, or an
endpoint perturbation budget of the form (31) or (38), together with the
corresponding complete source bound at the
unchanged original source radii. The coupled trajectory, its critical mass
condition, and admission to either endpoint class remain open.

## 8. Executable finite evidence

`verify_terminal_normalization.py` checks exact rational Clifford and reality
identities; complete twelve-generator Pfaffian/minor identities against a
separate exterior-exponential computation; the actual one-site thermal
Wilson operator at the identity, flat cancelling holonomy, rational
noncentral holonomy and positive masses; all saturated source coefficients;
the complete-colour quartic norm; and symbolic normalization-budget identities.
Its negative controls reject an all-background antiperiodic gap, pointwise
division at a zero Pfaffian, deletion of Pfaffian orientation, positivity
deduced only from the body, and omission of the complement contribution.
It also applies the literal forward/backward Wilson stencil with the
temporal seam to all eight zero-mode vectors on the full \(4^4\) terminal
lattice, checking all 24,576 resulting internal entries. The one-site
fixtures are auxiliary exact algebra checks outside the `period_four`
subfamily; this separate \(4^4\) calculation is inside it.

`terminal_coefficients.json` records every one of the 4,096 internal-moment
coefficients and all 4,096 original odd-source coefficients for each of six
fixtures, including zeros and the singular holonomy fixture. The ordering
and signs are recorded in that file; these are complete finite results.

The finite certificate is separate from the analytic all-period proof above.
No sampling, floating-point quadrature, or finite-order replacement of the
interaction is used. The Pfaffian at singular configurations is evaluated
polynomially, and every internal exterior-basis label is checked.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/152
[parent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/121
[free]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f/n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md
[bridge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge.md
[log]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md
[reality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md
[scale]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
