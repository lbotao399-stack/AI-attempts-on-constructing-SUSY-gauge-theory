# Joint center antisymmetry of the complete longitudinal numerator

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/center_character`.
Input PR #239: `af8a1738822ea8644907c49dd702af12c2b6bfbd`;
tree `79076ace0d981f7d9a7781f6158e2f14146f4d9a`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

The complete original numerator has an exact joint Haar formula with
a strictly positive scalar divided difference and a fully retained
antisymmetric electric–magnetic source product. Both histories occur
before any estimate. A change of one entire history proves that the
source-symmetric center contribution equals the source-antisymmetric
one; neither contribution is discarded. The remaining source ordering
has no established sign at the actual current signal. No numerator
endpoint, determinant margin, or admissible small-ratio sequence is
certified here. The reviewed score remains `1011/25 = 40.44`.

## 1. Original source identities before Haar integration

Keep the exact family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

All readouts, the two independent histories, and the normalizing
partition function have this same mass and these same parameters.
The hatted readouts with arguments \((U,m)\) are the complete original
Berezin source polynomials before Wilson-weighted Haar integration,
as in the [inherited electric center identity][center]. A hatted
readout without \(U\) is its complete Wilson-weighted Haar integral.
In particular \(\widehat c_2=Z_Nc_2>0\). The hats do not mean a
fermion inverse, an absolute Pfaffian, or a change of source.

The [original condition][condition] and [full current][ward] give

\[
\begin{gathered}
\chi=\chi^E+\chi^B,\qquad T_0=\gamma_0\chi^E,\qquad
S_0=\gamma_0\chi-2T_0,\qquad \gamma_0^2=1,\\
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\qquad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G),\\
\widehat s_1(U,m)=\partial_0^c\widehat c_2(U,m)-2\widehat\tau_1(U,m),\qquad
\widehat s_2(U,m)=\partial_0^c\widehat c_1(U,m)-2\widehat\tau_2(U,m).
\end{gathered}
\tag{2}
\]

Thus \(\widehat\tau_1(U,m)\) is exactly the second original readout
of \(\partial_0^c\chi^E\), and \(\widehat\tau_2(U,m)\) is exactly
the first original readout of \(\partial_0^c\chi^E\).
Consequently
\(\partial_0^c\widehat c_1(U,m)-\widehat\tau_2(U,m)\) and
\(\partial_0^c\widehat c_2(U,m)-\widehat\tau_1(U,m)\) are exactly
the first and second original readouts of \(\partial_0^c\chi^B\).
Their probe remains the complete \(\chi(0)\); the probe has not been
replaced by its electric or magnetic part. Both centered-difference
halves have their original coefficients \(1/2,-1/2\).

For the original numerator, (2) and exchange of the two complete
independent histories give

\[
\begin{aligned}
P
&=(\partial_0^c\widehat c_1)\widehat\tau_1
 -(\partial_0^c\widehat c_2)\widehat\tau_2\\
&=\int dU\,dV\,w(U)w(V)\Big\{
\widehat\tau_1(U,m)
 [\partial_0^c\widehat c_1(V,m)-\widehat\tau_2(V,m)]\\
&\hspace{114pt}-\widehat\tau_2(U,m)
 [\partial_0^c\widehat c_2(V,m)-\widehat\tau_1(V,m)]\Big\}.
\end{aligned}
\tag{3}
\]

Here \(w\) is the original full Wilson weight. The extra two products
in the last line integrate to
\(-\widehat\tau_1\widehat\tau_2+
\widehat\tau_2\widehat\tau_1=0\). This is exchange of two scalar
integrals at the same mass. It identifies no links, momenta, states,
or thermal arcs between the independent physical histories.
Equation (2) is a full-source linear identity and remains valid on
every singular Pfaffian chart.

## 2. Complete center geometry and the source parities

In either history, multiply every spatial link on slices \(t-1\)
and \(t+1\) by \(-I_2\); leave every temporal link unchanged. This
is exactly the involution in [the inherited center proof][center].
It changes \(6N^3\) links and reverses precisely the \(12N^3\)
temporal plaquettes in
\(\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)\).
Every spatial plaquette, adjoint transport, temporal spin-structure
sign, and full matrix \(CD_W(m)\) remains unchanged. Every one of
the four electric leaves at each sink slice reverses. Every magnetic
sink clover and the entire probe at zero remain unchanged.

It follows at the full source-polynomial level that
\(\widehat\tau_1(U,m),\widehat\tau_2(U,m)\) are odd under this
change, whereas the two displayed magnetic combinations in (3)
are even. This includes all spatial, color, and spinor contractions,
all Pfaffian coefficients, and both electric boundary pieces. The
original complete density and source map in [the transfer source
theorem][source] are unchanged; no independently mapped coincident
source product is substituted for its Berezin coefficient.

Write \(x_p(U)=\operatorname{tr}_{\mathbf2}(U_p)/2\), the original
Wilson plaquette variable. The complete first-history center average
in (3) contributes
\(\sinh(\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p(U))\);
the second-history center average contributes the corresponding
\(\cosh\) with argument \(V\). Their common factor is exactly

\[
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right].
\tag{4}
\]

The constant \(12N^4\) counts all plaquettes in both complete
histories. In particular the factor \(e^{-24\beta_NN^3}\) from
the two sets of flipped slabs is present in (4). No intervening
gauge or fermion integration is removed.

## 3. Exact divided-difference pairing, at the actual signal

First exchange the histories in half of (3), and then perform their
independent center changes. The hyperbolic product identity splits
the result into a term with the sum of the two slab arguments
times the symmetric source product and a term with their difference
times the antisymmetric source product. Each has coefficient \(1/4\).

Now change the first complete history by the same center involution.
The common factor (4) is unchanged. The sum of slab arguments becomes
minus their difference. The symmetric source product becomes minus
the antisymmetric source product: the first electric row is odd,
and the first magnetic row is even. Hence the complete two integrals
are equal. Their sum is twice either one. This gives the exact
original-current-normalized identity

\[
\boxed{\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\frac1{2(Z_Nc_2)^2}\int dU\,dV\,
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\quad\times\sinh\!\left(
\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\quad\times\Big\{
\widehat\tau_1(U,m)
 [\partial_0^c\widehat c_1(V,m)-\widehat\tau_2(V,m)]\\
&\qquad-\widehat\tau_2(U,m)
 [\partial_0^c\widehat c_2(V,m)-\widehat\tau_1(V,m)]\\
&\qquad-\widehat\tau_1(V,m)
 [\partial_0^c\widehat c_1(U,m)-\widehat\tau_2(U,m)]\\
&\qquad+\widehat\tau_2(V,m)
 [\partial_0^c\widehat c_2(U,m)-\widehat\tau_1(U,m)]
\Big\}.
\end{aligned}}
\tag{5}
\]

No unweighted Haar cancellation has been applied to a weighted
physical source. The Wilson sinh in (5) remains in the physical
integral, with both of its center-related histories.

The scalar divided difference in this formula is strictly positive:

\[
\begin{aligned}
&\frac{\sinh\!\left(
\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)}
{\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]}\\
&\quad=
\sum_{j=0}^{\infty}\frac1{(2j+1)!}
\left(\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)^{2j}\ \ge 1.
\end{aligned}
\tag{6}
\]

Its value at equal slab sums is the continuous value \(1\).
To sign (5), one must therefore control the full source brace in
(5) against the difference of the two slab sums under exactly the
remaining joint adjoint Haar integral. The source brace is not a
known increasing function of that difference. It depends on the
complete original Pfaffian polynomial and both magnetic and electric
curvatures, in each history, with their full probe. Positivity of
(6) supplies no ordering of those source coefficients.

Equivalently, dividing the sinh in (5) by the two positive cosh
factors gives the difference of the two original scalar tanh
values. This expresses the same joint signed pairing under the even
Wilson center weight. That positive scalar weight does not turn
the full Pfaffian source into a positive probability density on
the whole mass window. In particular it cannot replace
\((Z_Nc_2)^2\) by a vacuum or character normalization.

## 4. Exact joint character resolution and variance removal

The same history and center operations apply to the complete
finite-character weight, with the original \(k_J\) and fixed \(J\)
in (1). In the unnormalized version of (5), replace its scalar
weight and coefficient \(1/2\) together by

\[
\begin{aligned}
\frac14&\prod_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
k_J(x_p(U))k_J(x_p(V))\\
\times\Bigg[&
\prod_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
k_J(x_p(U))k_J(-x_p(V))\\
&-
\prod_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
k_J(-x_p(U))k_J(x_p(V))
\Bigg].
\end{aligned}
\tag{7}
\]

The entire source brace in (5) is unchanged. This is an exact
character contraction identity; it is not an assertion that its
value equals \(P\). Subtraction of (7) from the original Wilson
weight in (5) keeps both cross-history products with their displayed
signs. It supplies no independent cancellation of the weighted mixed
source product and no error estimate at the current signal.

The exact unmarked selected-staple integration in [the inherited
variance removal][vacuum] can be performed first, separately in
each history. Its unmarked signs change none of the readouts in
(3). Its vacuum factor is unchanged by the two-slice center change,
whose changed plaquettes are all in the retained marked slabs.
Hence amplitude-first integration commutes with (3)–(7). If a squared
remainder is subsequently evaluated, the complete three terms
\(w^2-2ww_J+w_J^2\) and every cross-source product stay. The complete
source/staple coefficient contraction is the one in [the inherited
tensor contraction][contraction]. No diagonal-only Gram or independent
coefficient assignment is made here.

All Haar derivatives commute with the central link involution.
When the Ward representation of the same numerator is used, the
full transformed source contact and cubic defect are evaluated
before and after that change. No parity is assigned separately
to the complete Ward defect. In particular a character force keeps
both exact boundaries

\[
-e^{-\beta_N}(X_{e,a}x_p)
\left[
I_{J+1}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{(J+1)/2}(U_p)
+I_{J+2}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{J/2}(U_p)
\right]\prod_{p'\ne p}k_J(x_{p'}),
\tag{8}
\]

with their opposite transformed parities. The full density, Wilson
force, source variation and cubic contacts in [the original Ward
identity][ward] are retained. Equations (5)–(7) are direct changes of
the original current numerator and do not assert an uncorrected
finite-character Ward identity.

## 5. The transfer-history mismatch is still present

The scalar slab argument in (5) is not a transfer eigenvalue gap.
In the inherited [polynomial trial numerator][polynomial], the exact
full-current history-exchange term is

\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\
                         \lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\
                         \lambda_{r_2}>\lambda_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2}
\sinh E_{r_1s_1}\,\sinh E_{r_2s_2}\\
&\quad\times
\sinh\!\left(\frac t2E_{r_1s_1}\right)
\cosh\!\left(\frac t2E_{r_2s_2}\right)
e^{-80N^3}\left[(\lambda_{r_2}-\lambda_{s_2})^2
      -(\lambda_{r_1}-\lambda_{s_1})^2\right]\\
&\quad\times
\|\langle r_1|T_\chi|s_1\rangle\|^2
\left[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right].
\end{aligned}
\tag{9}
\]

Here \(r_i,s_i,p_i,\lambda_r\) are the inherited full physical
transfer states, momenta and eigenvalues, and
\(E_{rs}=\log(\lambda_r/\lambda_s)\). Both momentum sums remain
independent. Equal eigenvalue sectors retain their full original
contribution to \(c_2\), although their centered derivative is zero.
The gamma-zero factor in (9) has not been replaced by a current norm.
The original equation \(P=0\) does not annihilate (9).

In the full-current residual (9), each gap-square factor means the
complete ordered insertion
\(T^2T_{\chi_a}-2TT_{\chi_a}T+T_{\chi_a}T^2\) in its affected
history. The original electric trial direction instead contains
\(T^2T_{\chi^E_a}-2TT_{\chi^E_a}T+T_{\chi^E_a}T^2\).
In either case the exact Haar realization has two extra original transfer factors
in the affected history, as established in [the complete interference
calculation][interference]. It keeps the original \(\beta_N,m,Z_N\).
One therefore cannot multiply (5) by a guessed scalar function of
the fixed original links to represent (9). The two surviving ordered
commutators in [the complete contact identity][contact] and [the
propagated contact theorem][commutators] remain in such a calculation;
the contact cancellation has only its proved differentiated or
filtered scope.

## 6. Exact missing signed estimate

Equation (5) identifies a complete signed source pairing at the
required physical scale. A same-mass endpoint bracket requires its
right-hand side to have opposite strict signs at two actual masses
in (1), with all terms evaluated together. The determinant still
requires the original margin for \((A+C)/G_+\) on the resulting
possible-zero set. The separately inherited identity

\[
\frac{2P}{Z_N^2}=mW+
(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2
\tag{10}
\]

keeps the entire longitudinal Ward defect. No sign of it follows
from the positivity of (6). The bare-mass derivative does not remove
its scalar contact. Neither that bracket, the determinant margin,
nor the original admissible small-ratio sequence has been proved.

The joined verifier checks the full source-row linear transformation,
the complete two-history center orbit, every temporal and spatial
clover parity, the exact coefficients in (5) and (7), and all copied
input hashes. It evaluates no interacting Pfaffian integral and does
not certify a physical endpoint or a normalized covariance bound.
This component contains one primary algebraic scientific group and
zero physical sign certificates. Direct Ward and the canonical
ledger are unchanged.

[condition]: inputs/original_condition.md
[ward]: inputs/current_and_ward.md
[source]: inputs/source_transfer_theorem.md
[center]: inputs/complete_electric_center_pairing.md
[vacuum]: inputs/complete_vacuum_mean_integration.md
[contraction]: inputs/complete_electric_center_contraction.md
[polynomial]: inputs/complete_polynomial_trial_signed_search.md
[interference]: inputs/complete_filtered_signed_interference.md
[contact]: inputs/complete_electric_magnetic_contact.md
[commutators]: inputs/full_density_propagated_commutators.md
