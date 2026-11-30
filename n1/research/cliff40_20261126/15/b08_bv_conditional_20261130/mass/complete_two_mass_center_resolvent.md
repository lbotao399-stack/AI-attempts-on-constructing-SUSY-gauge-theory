# Complete two-mass resolvent comparison of the joint-center numerator

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/mass_difference.
Input PR #239: 68306a29bb3d471f80a9a26ea6eef71748582087;
tree 861cfa68c2399b576c5045c969661a8b6559d950.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.

This calculation compares the complete signed numerator at two masses
before estimating. Its resolvent difference retains the change of the
oriented Pfaffian density; the complete coefficient has a polynomial
continuation on every singular chart. The exact joint-center difference
and the actual-current denominator difference are both retained. Their
signed integral has not been bounded. No actual endpoint, determinant
margin, or admissible small-ratio sequence is certified. The reviewed
score remains \(1011/25=40.44\).

## 1. The original endpoint laws

Retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
-1/2592\le m_-<m_+\le1/2592,\quad
g_N^2=1/\log N,\quad\beta_N=4\log N,\quad
J=\lceil64\log N\rceil-2.
\tag{1}
\]

The endpoints are arbitrary admissible masses, not required to be the
ends of the cap. Each endpoint uses its own complete original
partition function and source readouts, at the same \(N,t,\beta_N\).
Arguments \((U,m)\) denote the inherited complete unnormalized Berezin
source polynomials before Haar integration. Without \(U\), a hat denotes
the complete Wilson-weighted Haar integral. In particular
\(\widehat c_2(m)=Z_N(m)c_2(m)>0\).
The two histories \(U,V\) remain independent throughout.

In the next equation \(\Phi\) is the inherited original source argument,
with its complete probe, not a replacement source. The
[complete mass response][response] and [original current][ward] give

\[
D_W(m)=D_W(0)+mI,\qquad
\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x,\qquad
\partial_m\widehat\Phi=-\widehat\Phi^\Sigma.
\tag{2}
\]

Here \(\Phi\) is an original mass-independent source polynomial,
including its complete probe; a superscript \(\Sigma^r\) inserts the
whole original scalar polynomial \(r\) times, with its order and every
coincident contact retained. The complete \(B_0\) is mass independent
because \(X_{e,a}D_W\) has zero mass derivative. This includes its
point-split cubic term, not merely its linear part.

## 2. Resolvent difference of the complete two-gluino coefficient

On a chart where both original matrices are invertible, their exact
resolvent difference is

\[
\frac{D_W(m_+)^{-1}-D_W(m_-)^{-1}}{m_+-m_-}
 =-D_W(m_+)^{-1}D_W(m_-)^{-1}.
\tag{3}
\]

The product is the full matrix product over every original site,
color, and spinor position. It includes the source sites and the probe.
No many-time propagator norm or pointwise inverse estimate is used.

The object multiplying each original two-gluino source row is the
complete oriented coefficient
\(\operatorname{Pf}(CD_W(m))D_W(m)^{-1}/\operatorname{Pf}(C)\).
Its difference is **not** the Pfaffian times (3). Exact polarization
gives

\[
\boxed{\begin{aligned}
&\frac{
 \operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}
 -\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}}
 {(m_+-m_-)\operatorname{Pf}(C)}\\
&=\frac1{2\operatorname{Pf}(C)}
\Bigg\{
\frac{\operatorname{Pf}(CD_W(m_+))-\operatorname{Pf}(CD_W(m_-))}
 {m_+-m_-}
 [D_W(m_+)^{-1}+D_W(m_-)^{-1}]\\
&\hspace{29mm}
-[\operatorname{Pf}(CD_W(m_+))+\operatorname{Pf}(CD_W(m_-))]
 D_W(m_+)^{-1}D_W(m_-)^{-1}
\Bigg\}.
\end{aligned}}
\tag{4}
\]

The first term is the complete density difference; the second is the
propagated scalar mass insertion. To obtain a readout difference,
substitute the whole right side of (4) for the complete
Pfaffian-times-propagator factor in the original source contraction.
For example the difference of \(\widehat c_i(U,m)\) is the original
\(\ell_i\) of

\[
\begin{aligned}
\sum_{\vec x,j,k}
\gamma(F^j(t,\vec x))
\Bigg[
&\frac{
 \operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}
 -\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}}
 {(m_+-m_-)\operatorname{Pf}(C)}
\Bigg]^{jk}_{(t,\vec x),0}
\gamma(F^k(0))^\dagger C^{-1}.
\end{aligned}
\tag{5}
\]

For \(\widehat\tau_i\), the sink row in (5) is the complete centered
difference

\[
\begin{aligned}
\frac12\sum_{\vec x,j,k}\sum_{\mu=1}^3
\Bigg\{&
\gamma_\mu F^j_{0\mu}(t+1,\vec x)
\left[
\frac{
\operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}
-\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}}
{(m_+-m_-)\operatorname{Pf}(C)}
\right]^{jk}_{(t+1,\vec x),0}\\
&-\gamma_\mu F^j_{0\mu}(t-1,\vec x)
\left[
\frac{
\operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}
-\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}}
{(m_+-m_-)\operatorname{Pf}(C)}
\right]^{jk}_{(t-1,\vec x),0}
\Bigg\}\gamma(F^k(0))^\dagger C^{-1}.
\end{aligned}
\tag{6}
\]

Both boundary pieces and the full four-spinor matrix are retained.
The original
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\) and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\)
are applied only after these complete contractions. The magnetic
differences remain
\(\partial_0^c\widehat c_1-\widehat\tau_2\) and
\(\partial_0^c\widehat c_2-\widehat\tau_1\), with the complete probe.

### Polynomial continuation, including endpoint kernels

The two summands in braces in (4) need not have separate continuations.
Their **combined** value is the difference of two complete Pfaffian
cofactors. The globally valid computation uses the original
Grassmann exponential:

\[
\boxed{\begin{aligned}
\widehat\Phi(U,m_+)
&=\sum_{r=0}^{6N^4}
 \frac{[-(m_+-m_-)]^r}{r!}\,
 \widehat\Phi^{\Sigma^r}(U,m_-),\\
\frac{\widehat\Phi(U,m_+)-\widehat\Phi(U,m_-)}{m_+-m_-}
&=-\sum_{r=1}^{6N^4}
 \frac{[-(m_+-m_-)]^{r-1}}{r!}\,
 \widehat\Phi^{\Sigma^r}(U,m_-).
\end{aligned}}
\tag{7}
\]

The bound \(6N^4\) is the number of possible scalar factors in the
original \(12N^4\)-generator Majorana algebra. Terms above the actual
source degree vanish by Grassmann nilpotence. Equation (7) is a finite
identity, not a mass expansion with a remainder or an increased
character cutoff. It is valid for the vacuum, the complete two-gluino
rows, and every four- and six-gluino term generated by \(B_0\) and its
scalar contacts. It therefore defines (4) on all singular charts
without dividing by a background Pfaffian.

For completeness, the resolvent identity itself also has the
denominator-free coefficient form

\[
\begin{aligned}
&\operatorname{Pf}(CD_W(m_-))
 [\operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}]\\
&\quad-\operatorname{Pf}(CD_W(m_+))
 [\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}]\\
&=-(m_+-m_-)
 [\operatorname{Pf}(CD_W(m_+))D_W(m_+)^{-1}]
 [\operatorname{Pf}(CD_W(m_-))D_W(m_-)^{-1}].
\end{aligned}
\tag{8}
\]

Each bracket means the complete cofactor polynomial, with its
polynomial value on a singular chart; thus (8) is a polynomial
identity. It is not solved by division by either Pfaffian. Equations
(4), (7), and (8) agree on the nonsingular charts, and their complete
coefficient identities extend to every original gauge field.

## 3. The complete endpoint difference after joint center pairing

Use exactly the two-slice center involution in the
[inherited longitudinal pairing][center]: all spatial links at
\(t-1,t+1\) change sign in one whole history. The complete adjoint
matrix, all scalar insertions, and the complete probe are unchanged.
The electric rows are odd and the magnetic rows are even, at
**both** masses. Thus center pairing commutes with (7).

The inherited numerator is equation (5) of [that pairing][center].
The following is its exact endpoint difference. All plaquettes outside
or inside the displayed slab union retain their original Wilson
weight, and \(x_p=\operatorname{tr}_{\mathbf2}(U_p)/2\) is the
inherited plaquette variable:

\[
\boxed{\begin{aligned}
\frac{P(m_+)-P(m_-)}{m_+-m_-}
={}&\frac14\int dU\,dV\,
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\ \times\sinh\!\left(
\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\ \times\Bigg\{
\frac{\widehat\tau_1(U,m_+)-\widehat\tau_1(U,m_-)}{m_+-m_-}\\
&\qquad\cdot[
\partial_0^c\widehat c_1(V,m_+)-\widehat\tau_2(V,m_+)
+\partial_0^c\widehat c_1(V,m_-)-\widehat\tau_2(V,m_-)]\\
&\qquad+[\widehat\tau_1(U,m_+)+\widehat\tau_1(U,m_-)]\\
&\qquad\cdot
\frac{\partial_0^c\widehat c_1(V,m_+)-\widehat\tau_2(V,m_+)
-\partial_0^c\widehat c_1(V,m_-)+\widehat\tau_2(V,m_-)}
 {m_+-m_-}\\
&\qquad-
\frac{\widehat\tau_2(U,m_+)-\widehat\tau_2(U,m_-)}{m_+-m_-}\\
&\qquad\cdot[
\partial_0^c\widehat c_2(V,m_+)-\widehat\tau_1(V,m_+)
+\partial_0^c\widehat c_2(V,m_-)-\widehat\tau_1(V,m_-)]\\
&\qquad-[\widehat\tau_2(U,m_+)+\widehat\tau_2(U,m_-)]\\
&\qquad\cdot
\frac{\partial_0^c\widehat c_2(V,m_+)-\widehat\tau_1(V,m_+)
-\partial_0^c\widehat c_2(V,m_-)+\widehat\tau_1(V,m_-)}
 {m_+-m_-}\\
&\qquad-
\frac{\widehat\tau_1(V,m_+)-\widehat\tau_1(V,m_-)}{m_+-m_-}\\
&\qquad\cdot[
\partial_0^c\widehat c_1(U,m_+)-\widehat\tau_2(U,m_+)
+\partial_0^c\widehat c_1(U,m_-)-\widehat\tau_2(U,m_-)]\\
&\qquad-[\widehat\tau_1(V,m_+)+\widehat\tau_1(V,m_-)]\\
&\qquad\cdot
\frac{\partial_0^c\widehat c_1(U,m_+)-\widehat\tau_2(U,m_+)
-\partial_0^c\widehat c_1(U,m_-)+\widehat\tau_2(U,m_-)}
 {m_+-m_-}\\
&\qquad+
\frac{\widehat\tau_2(V,m_+)-\widehat\tau_2(V,m_-)}{m_+-m_-}\\
&\qquad\cdot[
\partial_0^c\widehat c_2(U,m_+)-\widehat\tau_1(U,m_+)
+\partial_0^c\widehat c_2(U,m_-)-\widehat\tau_1(U,m_-)]\\
&\qquad+[\widehat\tau_2(V,m_+)+\widehat\tau_2(V,m_-)]\\
&\qquad\cdot
\frac{\partial_0^c\widehat c_2(U,m_+)-\widehat\tau_1(U,m_+)
-\partial_0^c\widehat c_2(U,m_-)+\widehat\tau_1(U,m_-)}
 {m_+-m_-}
\Bigg\}.
\end{aligned}}
\tag{9}
\]

Every difference in (9) is evaluated by (4) on invertible charts
and by the same complete polynomial (7) everywhere. The factor
\(1/4\) is the inherited center factor \(1/2\) times the exact
symmetric product-difference factor \(1/2\). Each of the four
original source products contributes both possible mass responses;
none is omitted.

Cross-mass source factors in this telescoping identity are auxiliary
algebraic products. Both physical endpoint numerators still have one
common mass in each of their two independent histories. There is
no change of the physical family to a mass varying between slices.

No summation over spatial momenta or transfer states was altered:
the formula is established in the complete spacetime integral
before the exact transfer reconstruction. In particular the
gamma-zero-weighted two-history gap-square difference from
[the inherited spectral calculation][spectral] remains at each
endpoint with its own mass-dependent transfer and current marks.
A \(P=0\) relation does not remove that weighted term. No same-gap
spatial parity channel is identified with its adjoint partner.

## 4. Exact comparison at the actual current signal

The numerator comparison alone is not a comparison of normalized
physical amplitudes. Since \(\widehat c_2(m_\pm)>0\), direct cross
multiplication gives

\[
\boxed{\begin{aligned}
&\frac1{m_+-m_-}
\left[
\frac{P(m_+)}{\widehat c_2(m_+)^2}
-\frac{P(m_-)}{\widehat c_2(m_-)^2}
\right]\\
&=\frac{\widehat c_2(m_+)^2+\widehat c_2(m_-)^2}
 {2\widehat c_2(m_+)^2\widehat c_2(m_-)^2}
\frac{P(m_+)-P(m_-)}{m_+-m_-}\\
&\quad-
\frac{P(m_+)+P(m_-)}
 {2\widehat c_2(m_+)^2\widehat c_2(m_-)^2}
[\widehat c_2(m_+)+\widehat c_2(m_-)]
\frac{\widehat c_2(m_+)-\widehat c_2(m_-)}{m_+-m_-}.
\end{aligned}}
\tag{10}
\]

The final difference is again the complete source difference (4)--(7),
now for the original current. In particular its Pfaffian density
part survives. The \(Z_N\) factors have canceled only because the
ratio is precisely \(P/(Z_Nc_2)^2\); neither endpoint's actual
\(c_2\) response has canceled.

There is also an exactly equivalent same-mass form that displays
which integrated signed pairing would need a relative bound. By
(2), the fundamental theorem of calculus gives

\[
\boxed{\begin{aligned}
&\frac1{m_+-m_-}
\left[
\frac{P(m_+)}{(Z_N(m_+)c_2(m_+))^2}
-\frac{P(m_-)}{(Z_N(m_-)c_2(m_-))^2}
\right]\\
&=-\frac1{m_+-m_-}\int_{m_-}^{m_+}dm\,
\Bigg\{
\frac{
(\partial_0^c\widehat c_1^\Sigma)\widehat\tau_1+
(\partial_0^c\widehat c_1)\widehat\tau_1^\Sigma-
(\partial_0^c\widehat c_2^\Sigma)\widehat\tau_2-
(\partial_0^c\widehat c_2)\widehat\tau_2^\Sigma}
 {(Z_Nc_2)^2}
-\frac{2P\,\widehat c_2^\Sigma}{(Z_Nc_2)^3}
\Bigg\}.
\end{aligned}}
\tag{11}
\]

All factors inside the integral are evaluated at that same \(m\).
Each product contains two independent complete physical histories;
the full scalar insertion lies in the indicated history. The last
term is the actual-current normalization contact. At a numerator
zero only that final term vanishes. The four signed scalar-inserted
source products stay, with their original gamma-zero readouts and
both arcs. Equation (11) is a signed source-covariance target at the
actual signal, not an absolute insertion-norm estimate.

## 5. Finite Ward contacts and the surviving sign problem

The [complete scalar Ward contact][contact] is, after the complete
gauge and fermion integration,

\[
\widehat s_i^{\Sigma^r}+\widehat b_i^{\Sigma^r}
+m_-\widehat c_i^{\Sigma^r}
=r\widehat c_i^{\Sigma^{r-1}}\quad(r\ge1),
\tag{12}
\]

with the homogeneous original Ward identity at \(r=0\).
It is not asserted as a fixed-\(U\) Ward identity.
Multiplying (12) by \([-(m_+-m_-)]^r/r!\) and summing all
Grassmann powers gives exactly

\[
\begin{aligned}
&\widehat s_i(m_+)+\widehat b_i(m_+)
 +m_-\widehat c_i(m_+)\\
&=\sum_{r=1}^{6N^4}
\frac{[-(m_+-m_-)]^r}{(r-1)!}
 \widehat c_i^{\Sigma^{r-1}}(m_-)\\
&=-(m_+-m_-)\widehat c_i(m_+).
\end{aligned}
\tag{13}
\]

The last equality includes the vanishing top terms of the
two-gluino source. This is precisely the original homogeneous Ward
row at mass \(m_+\), including every scalar contact and the complete
cubic \(B_0\). Its infinitesimal limit is the inherited cancellation
of the explicit \(W\) term in \(\partial_mP\), leaving exactly the
four terms in (11). There is no positive bare-mass slope to restore.

The inherited [canonical thermal response][thermal] uses its
kinetic-centered convention \(T_m=K^{1/2}vF_m^{\rm can}K^{1/2}\),
with its complete corresponding source dictionary, and gives

\[
\begin{gathered}
B_m=(1+m)I+W_s,\qquad
F_m^{\rm can}
=e^{-c^TA_{\rm can}c/2}
 \det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2},\\
0\le\partial_mF_m^{\rm can}
\le\frac{6N^3}{1+m}F_m^{\rm can},\qquad
T_m=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
0\le\partial_mT_m\le\frac{6N^3}{1+m}T_m.
\end{gathered}
\tag{14}
\]

The middle factor is the product of all unoccupied-mode eigenvalues
on every full occupation state, including the empty product. Since
the pairing factors are mass independent, this proves the stated
local order. It does not sign (9) or (11). An inserted thermal word
in this convention must use that convention's complete source map.
The marked-current transfer in the other inherited convention has
the density half factors on the outside. Passing between the two
representations uses a mass-dependent equivalence; the inequality
in (14) is not transported by differentiating that equivalence as
if it were constant. An inserted thermal word
contains ordered transfer factors on both sides of the full source,
and their mass differences retain every insertion location. The
original source map is not multiplicative at coincident times;
the [exact source theorem][source] reconstructs the complete
Berezin coefficient, including the contacts in (7), (12), and (13).
Neither the positive density order nor the positive scalar
\(\sinh(z)/z\) in the center identity signs those complete ordered
source products.

The unresolved signed pairing is explicitly (9), or equivalently
the braces in (11) with the complete current normalization. It
contains the density difference and the propagated mass insertion
together, rather than an uncontrolled absolute bound for each.
A future signed estimate of this difference still needs an actual
absolute endpoint anchor to prove a sign bracket. A positive
mass difference alone permits both endpoint values to have the
same sign.

At any resulting actual numerator zero, the independent inherited
determinant condition remains

\[
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+},
\qquad G_+=-\partial_0^cc_2>0.
\tag{15}
\]

No nonzero signed bound for \(A+C\) has been obtained here.
Accordingly neither actual endpoint signs with determinant
exclusion nor the original regular-set condition
\(N|P/\widehat\delta|\to0\) follows. Direct Ward files, the original
family, and the milestone ledger are unchanged.

## 6. Exact replay and scope

The companion verifier performs one joined exact algebra group.
It constructs a complete eight-generator Grassmann pencil, evaluates
every even source monomial, and checks the entire polynomial mass
shift including the real kernel chart. It independently checks the
Pfaffian-cofactor resolvent identity, the full eight-term center-product
telescoping, the current denominator difference, and the finite scalar
Ward-contact sum. The fixture is an algebra check; it does not replace
the original lattice, use a physical subset of modes, or establish
an interacting mass sign.

The deterministic receipt is read and compared by default; only the
explicit write-receipt flag writes it. Every inherited source is
checked against the input tree and its Git blob, byte length, and
SHA-256 in source_provenance.json. One joined exact method group is
recorded; all endpoint, normalized physical margin, determinant, and
admissible-sequence flags are false.

[response]: ../../b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md
[ward]: ../../b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md
[center]: ../../b08_bv_longitudinal_20261130/haar/complete_joint_center_longitudinal_pairing.md
[spectral]: ../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[contact]: ../../b08_bv_electric_row_20261129/signed/complete_longitudinal_mass_contact.md
[thermal]: ../../b08_bv_electric_row_20261129/signed/inputs/thermal_response.md
[source]: ../../b08_bv_variational_20261130/trial/inputs/source_transfer_theorem.md

