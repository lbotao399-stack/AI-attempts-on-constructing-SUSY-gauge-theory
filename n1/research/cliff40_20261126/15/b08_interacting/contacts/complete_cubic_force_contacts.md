# Complete interacting cubic source, compact force contacts, and ordered signal coefficient

27 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, task /root/b08_interacting_contacts.
Issue149, scope /15/ under Issue104; original Wilson–Majorana B08.
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40, PR166.
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

## 1. Exact interacting result

All expectations in Sections 1–5 use the **complete original compact
Wilson integral**, with every original Majorana generator and the
antiperiodic temporal spin structure. The action, force and cubic
source are exactly those of
[current_and_ward.md](sources/current_and_ward.md), equations (1),
(2), (7), and (19). In particular,
\[
S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),\qquad
e^{-\beta S_W/4},\qquad \beta=4/g^2,
\tag{1}
\]
\[
E_\mu^a(x)=-\frac12
\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ac}
X_{(x-\mu,\mu),c}
\right]S_W ,
\tag{2}
\]
and
\[
B_{\rm cubic}(x)=\frac1\beta\sum_{\mu,a}
\gamma_\mu\lambda_x^a
\left[
\lambda^TC
\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ac}
X_{(x-\mu,\mu),c}
\right]D_W(m)\lambda
\right].
\tag{3}
\]
Every adjoint color index in (2)–(3) runs through all three colors;
the output spinor in (3) has all four entries. Repeated internal
color indices are summed as in the original definitions.
The derivatives act on all links and all incoming transport
coefficients to their right. The original matrices
\(D_W,C,\gamma_\mu\) are unchanged.

For \(\beta>0\), \(|m|\le1/2592\), and periodic temporal distance
between \(x\) and \(y\) at least two,
\[
\boxed{
\left\langle B_{\rm cubic}(x)B_{\rm cubic}(y)^T\right\rangle_{\beta,m}
=
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle_{\beta,m}.}
\tag{4}
\]
This is an equality after the complete integration; the two
polynomials are not equal before integration. It includes every
six-field contraction on its left. No background physical inverse
occurs in the proof.

The same equality holds for every first and second **normalized
local scalar-mass response**, including coincident insertion sites.
Its complete original beta response is given in (15) below.
The equality therefore reduces this interacting cubic self-source
and its response to the original gauge force with its
equation-of-motion cancellations retained.

A second consequence, proved in Section 6, is the exact ordered
coefficient identity
\[
\begin{aligned}
&\lim_{\beta\to\infty}\beta^2\partial_m^j
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle_{\beta,m}\\
&\hspace{12mm}=
\partial_m^j
\left\langle
[\beta B_{\rm cubic}(1;x)]
[\beta B_{\rm cubic}(1;y)]^T
\right\rangle_{\rm Gaussian,m},
\qquad j=0,1,2 .
\end{aligned}
\tag{5}
\]
The limit is taken at fixed \(N\), locally uniformly in the stated
real mass interval. The right side uses the complete identity-link
Gaussian and the original cubic polynomial (3); its bracket is
independent of \(\beta\). All momenta and both thermal images
remain. Formula (5) is an ordered coefficient supplier, not a
uniform remainder estimate on \(\beta=4\log N/K_0\).

## 2. The full first-source identity

The incoming vector field in (2) is the right-invariant derivative
on its incoming link, expressed in left-invariant coordinates.
Its Haar divergence is zero:
\[
\sum_c X_{(x-\mu,\mu),c}
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ac}=0 .
\tag{6}
\]
The outgoing derivative is left-invariant and also has divergence
zero. The factor \(\gamma_\mu\lambda_x^a\) is independent of all
gauge coordinates. Haar integration by parts, with the complete
ordered polynomial \(O\) of the original Ward identity, therefore
gives
\[
\begin{aligned}
\left\langle B_{\rm cubic}(x)O\right\rangle
={}&
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)O
\right\rangle\\
&+\frac2\beta\sum_{\mu,a}
\left\langle\gamma_\mu\lambda_x^a
\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ac}
X_{(x-\mu,\mu),c}
\right]O\right\rangle .
\end{aligned}
\tag{7}
\]
Indeed the derivative of the fermion action is one half of the
bracketed quadratic in (3), whereas the gauge-action derivative
contributes \(-\beta/4\). Multiplying their integrated relation by
\(2/\beta\) gives exactly the plus sign and coefficient in (7).

Equation (7) first holds for the unnormalized Haar–Berezin
integrals, coefficientwise in every external source and local mass.
It remains polynomial through all physical kernel strata.
Normalization uses the original positive finite thermal partition
function on the original signed mass cap; no quantitative lower
bound is added. Gauge dependence of \(O\), including each curvature,
transported row and averaging path, is differentiated in full.

## 3. Two sources and every compact contact

Apply (7) at \(x\) with \(O=B_{\rm cubic}(y)^T\). In its first term,
move the odd \(B_{\rm cubic}(y)\) past the odd force spinor at \(x\),
apply (7) at \(y\), and restore the order \(x,y\). This second
reordering restores a plus sign for the derivative of the force
at \(x\). The result is
\[
\begin{aligned}
&\left\langle B_{\rm cubic}(x)B_{\rm cubic}(y)^T\right\rangle\\
={}&
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle\\
&-\frac1\beta
\sum_{\mu,a,\nu,b}
\left\langle
(\gamma_\mu\lambda_x^a)(\gamma_\nu\lambda_y^b)^T
\left[
X_{(y,\nu),b}
+(\operatorname{Ad}U_{y-\nu,\nu}^{-1})^{bc}
X_{(y-\nu,\nu),c}
\right]
\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ad}
X_{(x-\mu,\mu),d}
\right]S_W
\right\rangle\\
&+\frac2{\beta^2}
\sum_{\mu,a,\nu,b}
\left\langle
(\gamma_\mu\lambda_x^a)(\gamma_\nu\lambda_y^b)^T
\lambda^TC
\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ac}
X_{(x-\mu,\mu),c}
\right]
\left[
X_{(y,\nu),b}
+(\operatorname{Ad}U_{y-\nu,\nu}^{-1})^{bd}
X_{(y-\nu,\nu),d}
\right]D_W\,\lambda
\right\rangle .
\end{aligned}
\tag{8}
\]
The first contact has derivative order **\(y,x\)** and coefficient
\(-1/\beta\). The second has derivative order **\(x,y\)** and
coefficient \(2/\beta^2\). The incoming coefficients inside both
ordered products are differentiated. The two orders have not been
interchanged at coincident links. Equation (8) is valid also when
\(x=y\).

The fermion contact can be nonzero only when the two endpoint
stars contain a common original hopping link. A derivative of
\(D_W\) is supported on that link and its two hopping orientations;
differentiating an incoming coefficient also requires that same
link. Thus the corresponding site centers are equal or nearest
neighbors.

For the gauge contact, \(S_W\) is a sum of the original elementary
plaquettes. Its second derivative can be nonzero only if both
stars meet a common plaquette. Each endpoint of an edge of a
plaquette is a vertex of that same plaquette. Consequently the
site centers must be vertices of a common original plaquette.
Their periodic temporal distance is at most one. This statement
includes the terms differentiating an incoming adjoint coefficient.

For period \(N\ge4\), temporal distances \(2,\ldots,N-2\) therefore
make **both complete contacts in (8) zero**. This proves (4).
At the original separated time \(t=N/3\), it applies for
\(3\mid N\), \(N\ge6\). The temporal seam signs in \(D_W\) multiply
the original hopping rows and do not enlarge these supports.

No estimate takes absolute values of the force and Hessian
separately. Their cancellation is part of the exact equality.

## 4. Complete local mass and original beta responses

Give the original scalar mass an independent increment at every
original fine site. The only action change is
\[
\frac12\sum_z\delta m(z)\lambda_z^TC\lambda_z .
\tag{9}
\]
It has no gauge derivative. Hence (7)–(8), including every contact,
hold as unnormalized identities for arbitrary local increments.
In particular the endpoint derivative in (3) annihilates the
scalar mass term of \(D_W\). Both source polynomials in (4)
therefore have no explicit local-mass dependence; their responses
come from the complete measure and its normalization.
Near any constant real mass in the original cap, the finite
physical partition is nonzero by continuity and its original
positive value. Division and differentiation in this finite
neighborhood are legitimate. No common cutoff-independent
neighborhood is asserted.

For the original even ordered polynomial \(O\), independent of
these increments, its first normalized local response is
\[
\frac{\partial}{\partial m(z)}\langle O\rangle
=
-\left\langle O\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
+\langle O\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle .
\tag{10}
\]
Its complete second response is
\[
\begin{aligned}
\frac{\partial^2}{\partial m(z)\partial m(w)}\langle O\rangle
={}&
\left\langle O
\frac{\lambda_z^TC\lambda_z}{2}
\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&-\left\langle O\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
\left\langle\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&-\left\langle O\frac{\lambda_w^TC\lambda_w}{2}\right\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle\\
&-\langle O\rangle
\left\langle
\frac{\lambda_z^TC\lambda_z}{2}
\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&+2\langle O\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
\left\langle\frac{\lambda_w^TC\lambda_w}{2}\right\rangle .
\end{aligned}
\tag{11}
\]
The products include all twelve generators at each mass site.
They retain \(z=w\), \(z=x\), \(w=y\), and every other coincidence.

At separated \(x,y\), insert respectively the two original even
polynomials on the two sides of (4) for \(O\) in (10)–(11).
The resulting complete expressions are equal. This follows by
differentiating the full normalized identity for (9), and therefore
includes the vacuum subtraction terms before any mass-site sum.
Summing (10) over \(z\), and (11) over \(z,w\), gives the first two
constant-mass derivatives of (4).

For the original bare beta derivative, the exact rule is
\[
\partial_\beta\langle O\rangle
=
\langle\partial_\beta O\rangle
-\frac14\left[
\langle O S_W\rangle-\langle O\rangle\langle S_W\rangle
\right].
\tag{12}
\]
There is no change of mass variable in (12). The cubic pair has
the explicit derivative
\[
\partial_\beta
[B_{\rm cubic}(x)B_{\rm cubic}(y)^T]
=-\frac2\beta B_{\rm cubic}(x)B_{\rm cubic}(y)^T ,
\tag{13}
\]
while the original force pair in (4) has no explicit beta
dependence. Combining (4), (12), and (13) gives
\[
\begin{aligned}
&\left\langle B_{\rm cubic}(x)B_{\rm cubic}(y)^T S_W\right\rangle
-\left\langle B_{\rm cubic}(x)B_{\rm cubic}(y)^T\right\rangle
\langle S_W\rangle\\
={}&
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T S_W
\right\rangle\\
&-
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle\langle S_W\rangle\\
&-\frac8\beta
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle .
\end{aligned}
\tag{14}
\]
In particular the full derivatives satisfy
\[
\boxed{
\partial_\beta\left\langle
B_{\rm cubic}(x)B_{\rm cubic}(y)^T
\right\rangle
=
-\frac14\left[
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T S_W
\right\rangle
-
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle\langle S_W\rangle
\right].}
\tag{15}
\]
Differentiating (14) by (10)–(11) gives the complete mixed local
mass/beta responses. In particular the \(-8/\beta\) term also
receives the same normalized local mass marks. It cannot be
omitted or replaced by the derivative of \(\beta^{-2}\) in a
fixed reference Gaussian.

The subsequent derivative along \(\beta_0=\bar\beta\) still needs
the original trajectory response. Equation (15) is a bare-beta
identity and does not identify these directions.

## 5. Complete coarse integration and saturation

The proof above integrates the actual fine fields first.
The exact blocking identities and the source-inclusive derivative
formula in [source_link_derivative.md](sources/source_link_derivative.md),
equations (2), (6), (7), and (9), permit the order to be reversed:
the original source coefficient is the sum of all complete
conditional coefficients followed by the entire coarse Berezin
and compact-gauge integrations. The differentiated conditional
coefficient contains the scalar weight, each original source row,
every averaging path, and the two additional Majorana positions
inserted by the differentiated action.

A gauge derivative at a fixed retained field also differentiates
its blocking kernels. Normalization removes these derivatives only
after their full retained integration. Consequently (4), (8),
and (10)–(15) are not claimed as conditional identities at a fixed
coarse field. Every generated degree and the final Berezin
saturation remain.

For a product of two complete source expectations, apply the
identity in each independent original integral separately. Fubini
then gives two independent complete coarse integrations. Neither
copy is set equal to the other; no common retained-field
replacement is made. The original common physical partition
cancels from the current ratio as before.

## 6. The complete weak-coupling coefficient at the signal scale

The established
[compact central-residue theorem](sources/compact_central_residue.md),
Section 2, equations (2)–(3), applies to every smooth,
gauge-invariant, center-invariant amplitude with a common central
value. After subtracting that value, its pure compact gauge
integral is bounded by the nonlogarithmic normalization at fixed
\(N\); the full pure gauge integral has the strictly positive
central logarithmic residue. It follows that its normalized pure
gauge average tends to the common central value. The same
conclusion holds for a fixed finite family of parameter
derivatives whose compact-chart derivatives are bounded. This
uses the full compact measure theorem from that source; none of
its other source choices is adopted here.

For the present numerator, integrate the original full Majorana
exponential against
\[
[\beta B_{\rm cubic}(x)][\beta B_{\rm cubic}(y)]^T .
\tag{16}
\]
Its entries are complete sums of complementary six-position
Pfaffian minors. They are smooth polynomials in the full Wilson
matrix, the original endpoint rows and their link derivatives.
They extend through all background kernels without division by
a physical determinant. The vacuum coefficient and their first
two mass derivatives have the same smoothness.

The original source (3) is gauge invariant and uses only adjoint
transports, so these numerator entries and the vacuum weight are
also center invariant. At every central flat orbit all adjoint
transports are related by an original site gauge change to the
identity links. The antiperiodic spin structure stays unchanged.
Thus the complete central numerator is the full free Pfaffian
times the complete Gaussian expectation on the right of (5);
the central vacuum coefficient is that same Pfaffian.

For every real mass in the stated signed cap, the identity-link
Dirac matrix is nonsingular. Its complete Fourier singular
values have squares
\[
\left[m+\sum_{\mu=0}^3(1-\cos k_\mu)\right]^2
+\sum_{\mu=0}^3\sin^2 k_\mu
=
m^2+2(1+m)\sum_\mu(1-\cos k_\mu)
+2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)>0 .
\tag{17}
\]
The temporal momenta are the original antiperiodic ones, and
\(m>-1\). At fixed \(N\) the positive central vacuum coefficient
therefore has a positive minimum on any compact subinterval of
the stated cap. This is a statement about the explicit central
free matrix, not an additional physical-partition bound.

Apply the complete central-residue theorem to the numerator,
vacuum, and their first two mass derivatives. The ordinary
quotient rule at their nonzero central limits proves convergence
of the normalized ratio and its first two mass derivatives.
Equation (4) then proves (5). The same finite-family argument
works for any fixed finite list of local mass marks (9).

In particular the potential separated order-\(\beta^{-1}\)
force term cancels exactly:
\[
\lim_{\beta\to\infty}\beta\,\partial_m^j
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle_{\beta,m}=0,
\qquad j=0,1,2.
\tag{18}
\]
The surviving ordered coefficient is the full cubic coefficient,
not a sum of absolute independent force bounds.

Now use the complete two-endpoint-difference theorem
[local_cubic_difference_response.md](sources/local_cubic_difference_response.md),
equation (2), with its unchanged source coefficient.
For
\[
3\mid N,\quad N\ge12,\quad t=N/3,\quad
|m|\le1/2592,\quad N|m|\le M,\quad M\ge0,
\tag{19}
\]
it gives the explicit signal-scale bound
\[
\boxed{\begin{aligned}
&N^{8-j}\sum_{\boldsymbol x}
\left\|
\lim_{\beta\to\infty}\beta^2\partial_m^j
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(t,\boldsymbol x)
\lambda_{t,\boldsymbol x}^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(0)\lambda_0^b\right)^T
\right\rangle_{\beta,m}
\right\|_{\rm coefficients}\\
&\qquad\le
41917575375528270794695093411381248\,
j!4^j(1+M)^2
e^{-N|\log(1+m)|/4},
\qquad j=0,1,2.
\end{aligned}}
\tag{20}
\]
The coefficient norm sums all sixteen output entries and bounds
either original charge trace. The constant is exactly
\[
1344^2(138204703232)^2(1214932)
=41917575375528270794695093411381248 .
\tag{21}
\]
The imported proof retains both placements of its two differences
among all three crossing lines, all spatial momenta, the
spatial-zero thermal mode and both images. At \(m=0\), the
exponential in (20) equals one. No physical decay rate has been
introduced.

This is a bound uniform in \(N\) for an **ordered coefficient**.
The fixed-\(N\) central-residue passage supplies no cutoff-uniform
rate of convergence. It also does not justify differentiation of
(5) in beta. The exact finite-beta statement remains (14)–(15).

## 7. What this supplies and what remains

The new cancellation (8) is a complete interacting
Schwinger–Dyson identity for the original cubic source.
At the original separated sources its two contact terms vanish
by their exact local supports. Formula (14) retains the full
Wilson-action score, and (10)–(11) retain all normalized local
mass contacts. Formula (20) identifies and bounds the first
possible separated force coefficient at the inherited
two-difference scale.

The missing estimate is still a cutoff-uniform remainder and
its relative mass/coupling response along the prescribed
interacting trajectory, at the original current-determinant
signal scale. The other terms of the full \(B_0\), their cross
terms, the physical determinant margin, endpoint signs, and
trajectory-domain bounds are not proved by this cubic identity.
No physical spectral gap or infinite-volume exponential
clustering hypothesis enters. Original B08 remains open;
accepted Wilson score: 40.

## 8. Exact verification and limitations of finite fixtures

Run
\[
\texttt{python3 -I -B verify_complete_cubic_force_contacts.py --check}.
\]
The verifier pins every imported source byte. It checks the
left/right endpoint conversion, zero incoming Haar divergence,
all three adjoint colors, full force normalization, exact
compact Haar moment coefficients, all four spinor outputs, every
six-field Wick pairing in full 24-Majorana auxiliary fixtures,
the contact supports on all six plaquette planes, normalized
first and second local mass insertions and the beta-score contact.

The two-site, one-link fixture contains all twelve Majorana
coordinates at each endpoint and the full Wilson hopping matrix
for each of the four directions in turn. Its scalar onsite
values are \((3,5)\) and \((4,4)\). A separate contact-sign
negative control uses the same full hopping matrix and replaces
the two scalar onsite matrices by
\(3+\gamma_0\gamma_1\gamma_2\gamma_3/2\) and
\(5+\gamma_0\gamma_1\gamma_2\gamma_3/2\), each tensored with
the full three-color identity. The original scalar-only fixture
has zero cubic pair entries; the last auxiliary matrix makes the
fermion-Hessian contact nonzero and checks its factor and sign.
This auxiliary chiral onsite term is used only in that exact
negative control. It is absent from the physical action in
(1)–(21), the imported Gaussian supplier and every claimed B08
quantity. No field coordinate is removed in either fixture.

The written compact integration-by-parts and support proofs
establish the arbitrary-volume physical identities. The finite
fixtures check signs, factors and complete source ordering.
They are auxiliary exact algebra, not a finite-lattice
substitution for the original theory or a proof of its missing
uniform interacting bound. A separately attributed internal AI
review and read-only certificate replay are required.
