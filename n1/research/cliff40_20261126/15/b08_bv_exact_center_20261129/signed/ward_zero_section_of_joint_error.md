# The determinant on the possible Ward-zero set of a signed joint enclosure

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, internal agent
`/root/signed_orientation_38`. Issue 149, task `cliff40-15`.
Input: PR #225, `478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.

**Bounded certification calculation. No physical signed center or tuned mass
is obtained here.** The calculation retains the signed off-diagonal entry
of the inherited joint error matrix and gives its exact section at a
possible zero of the original Ward numerator. It can certify a determinant
on that set even when the unrestricted determinant error interval contains
zero. Its hypotheses still require actual integrated centers and an error
matrix at the same original bare mass. No completion credit follows.

## 1. Original physical data and the required joint enclosure

Keep the original Wilson--Majorana integral, all spinor outputs, the
antiperiodic temporal condition, both independent histories, and

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

The original current normalization and the two original signed quantities
are

\[
\widehat c_2=Z_Nc_2>0,\qquad
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2,\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
  \widehat c_2\widehat\tau_1.
\tag{2}
\]

The subscript `center` below means a supplied real numerical center for
the **entire displayed normalized quantity**. Thus
\((P/\widehat c_2^2)_{\mathrm{center}}\) is not a fixed-field value,
a finite Ward sum, or a same-history product. A center produced using an
approximate normalization must already have the complete normalization
error included in its certified enclosure.

The superscript `error` on the inherited two-by-two Gram notation denotes
a supplied positive-semidefinite bound for the joint error, with every
scalar error prefactor included. The hypothesis is precisely

\[
\begin{pmatrix}
P/\widehat c_2^2-(P/\widehat c_2^2)_{\mathrm{center}}\\
\widehat\delta/\widehat c_2^2-
  (\widehat\delta/\widehat c_2^2)_{\mathrm{center}}
\end{pmatrix}
\begin{pmatrix}
P/\widehat c_2^2-(P/\widehat c_2^2)_{\mathrm{center}}&
\widehat\delta/\widehat c_2^2-
  (\widehat\delta/\widehat c_2^2)_{\mathrm{center}}
\end{pmatrix}
\preceq\mathcal K^{\mathrm{error}}.
\tag{3}
\]

For the inherited finite fine-block evaluation, equation (28) of
[the shared signed estimate](inputs/shared_signed_current_error.md)
supplies this matrix by multiplying its complete target Gram by its
explicit positive prefactor. Its center still contains all remaining
gauge integrations. An exact fine factorization makes that fine-block
error zero; it does not make the remaining signed gauge error zero.
Any latter error used in (3) must be established for the same complete
normalized outputs. Separate bounds on matrix entries do not authorize
choosing an unproved signed off-diagonal entry.

All operations below concern the two scalar readouts in (2). They do
not alter a physical operator, a source, the Pfaffian orientation, or
either thermal history. No underlying field or spinor space is reduced.

## 2. Exact section at a possible zero of the Ward numerator

Assume first that \(\mathcal K^{\mathrm{error}}_{11}>0\).
A zero of the actual \(P\) is compatible with (3) only if

\[
\left(P/\widehat c_2^2\right)_{\mathrm{center}}^2
\le\mathcal K^{\mathrm{error}}_{11}.
\tag{4}
\]

At such a zero the complete, sharp determinant enclosure furnished by
(3) is

\[
\boxed{
\left|
\frac{\widehat\delta}{\widehat c_2^2}
-\left[
\left(\frac{\widehat\delta}{\widehat c_2^2}\right)_{\mathrm{center}}
-\frac{\mathcal K^{\mathrm{error}}_{12}}
       {\mathcal K^{\mathrm{error}}_{11}}
 \left(\frac P{\widehat c_2^2}\right)_{\mathrm{center}}
\right]\right|
\le
\frac{\sqrt{
 \det\mathcal K^{\mathrm{error}}
 \left[\mathcal K^{\mathrm{error}}_{11}
       -(P/\widehat c_2^2)_{\mathrm{center}}^2\right]}}
 {\mathcal K^{\mathrm{error}}_{11}}.}
\tag{5}
\]

Here `sharp` means that both endpoints occur among the real two-entry
vectors allowed by (3), not that every such vector is realized by the
Wilson measure.

For completeness, expand the determinant of the right side of (3)
minus its left side after setting \(P=0\). Completing its ordinary
scalar square gives

\[
\begin{aligned}
&\det\mathcal K^{\mathrm{error}}
 \left[1-
 \frac{(P/\widehat c_2^2)_{\mathrm{center}}^2}
      {\mathcal K^{\mathrm{error}}_{11}}\right]\\
&\quad-
\mathcal K^{\mathrm{error}}_{11}
\left[
\frac{\widehat\delta}{\widehat c_2^2}
-\left(\frac{\widehat\delta}{\widehat c_2^2}\right)_{\mathrm{center}}
+\frac{\mathcal K^{\mathrm{error}}_{12}}
       {\mathcal K^{\mathrm{error}}_{11}}
 \left(\frac P{\widehat c_2^2}\right)_{\mathrm{center}}
\right]^2.
\end{aligned}
\tag{6}
\]

Its nonnegativity, together with (4), is equivalent to (3) on this
section. When (4) is strict, this is the ordinary two-by-two
positive-semidefinite criterion using its positive first diagonal.
When equality holds in (4), equation (6) forces the off-diagonal of
the matrix difference to vanish; its remaining diagonal equals
\(\det\mathcal K^{\mathrm{error}}/
\mathcal K^{\mathrm{error}}_{11}\ge0\). This proves the equivalence
also at the endpoint, without dividing by the vanishing first
diagonal of the difference.

The determinant is consequently excluded from zero at every possible
Ward zero for which the strict, square-root-free inequality

\[
\boxed{
\left[
\mathcal K^{\mathrm{error}}_{11}
\left(\frac{\widehat\delta}{\widehat c_2^2}\right)_{\mathrm{center}}
-\mathcal K^{\mathrm{error}}_{12}
 \left(\frac P{\widehat c_2^2}\right)_{\mathrm{center}}
\right]^2
>
\det\mathcal K^{\mathrm{error}}
\left[
\mathcal K^{\mathrm{error}}_{11}
 -(P/\widehat c_2^2)_{\mathrm{center}}^2
\right]}
\tag{7}
\]

has been certified. The determinant's sign there is the sign of the
bracket on the left before squaring. Its quantitative absolute lower
bound is the absolute shifted center in (5) minus the radius in (5).
All these bounds use the original divisor \((Z_Nc_2)^2\).

The singular cases require no inversion or change of probe:

| Certified error matrix and center | Exact section at \(P=0\) |
|---|---|
| \(\mathcal K^{\mathrm{error}}_{11}>0\), \(\det\mathcal K^{\mathrm{error}}=0\), and (4) | The singleton given by the shifted center in (5) |
| \(\mathcal K^{\mathrm{error}}_{11}>0\) and equality in (4) | The same singleton, even when the error matrix has positive determinant |
| \(\mathcal K^{\mathrm{error}}_{11}=0\) and \((P/\widehat c_2^2)_{\mathrm{center}}\ne0\) | Empty |
| \(\mathcal K^{\mathrm{error}}_{11}=0\) and \((P/\widehat c_2^2)_{\mathrm{center}}=0\) | \(\left|\widehat\delta/\widehat c_2^2-(\widehat\delta/\widehat c_2^2)_{\mathrm{center}}\right|\le\sqrt{\mathcal K^{\mathrm{error}}_{22}}\) |

In the last two rows, positivity forces
\(\mathcal K^{\mathrm{error}}_{12}=0\). In the last row determinant
exclusion is exactly
\((\widehat\delta/\widehat c_2^2)_{\mathrm{center}}^2>
\mathcal K^{\mathrm{error}}_{22}\).

## 3. What correlation adds to the original bracket criterion

The inherited common-zero theorem already identifies
\(P=\widehat\delta=0\) with simultaneous vanishing of the two complete
electric responses. It also gives quantitative inverse bounds and the
nearby regular-residual alternatives. None of those results is claimed
again here. The additional calculation in (5) retains two pieces of
actual joint error information that two separate error bars discard:

1. The signed shift
   \(-\mathcal K^{\mathrm{error}}_{12}
   (P/\widehat c_2^2)_{\mathrm{center}}/
   \mathcal K^{\mathrm{error}}_{11}\).
2. The conditional radius in (5), with both
   \(\det\mathcal K^{\mathrm{error}}\) and the distance to the boundary
   of (4), instead of the unrestricted radius
   \(\sqrt{\mathcal K^{\mathrm{error}}_{22}}\).

For an exact auxiliary arithmetic example, take supplied normalized
centers \(4/5,-4/5\), and the joint error matrix

\[
\begin{pmatrix}1&3/5\\3/5&1\end{pmatrix}.
\tag{8}
\]

Its determinant is \(16/25\). The unrestricted determinant interval is
\([-9/5,1/5]\), which contains zero. At a possible Ward zero, (5) instead
gives

\[
-\frac45-\frac35\frac45=-\frac{32}{25},\qquad
\sqrt{\frac{16}{25}\left(1-\frac{16}{25}\right)}
=\frac{12}{25},
\]

\[
\boxed{-\frac{44}{25}\le
\frac{\widehat\delta}{\widehat c_2^2}
\le-\frac45.}
\tag{9}
\]

Changing the off-diagonal in (8) to \(-3/5\) gives the section
\([-4/5,4/25]\), which contains zero. Thus its sign is indispensable.
This is an enclosure calculation, **not a Wilson center**, a mass
bracket, or an endpoint result at any physical period.

Applied to the original mass interval, the sufficient bracket proof is
now precise. Certify a negative normalized numerator enclosure at one
admissible mass and a positive one at another. On every mass between
them where (4) is compatible with a zero, certify (7), or the appropriate
singular-case exclusion above. The original numerator is continuous,
and \(\widehat c_2>0\), so a numerator zero occurs between the endpoints;
the section estimate excludes its original response determinant from
zero. Data at a finite mass grid do not establish the required intervening
enclosures without their own mass-variation control.

This is a sufficient certification procedure for an already supplied
physical center family. To obtain the original asymptotic construction,
its hypotheses must hold on the required unbounded family with the
actual \(\beta_N=4\log N\). They have not been verified even for one
physical period in this packet.

## 4. Exact small-ratio alternative from the same matrix

At a single mass, suppose the supplied determinant center obeys

\[
\left(\widehat\delta/\widehat c_2^2\right)_{\mathrm{center}}^2
>\mathcal K^{\mathrm{error}}_{22}.
\tag{10}
\]

Then every output in (3) has a nonzero determinant, and the allowed
values of the original ratio \(\mathfrak m=P/\widehat\delta\) form
the closed interval whose endpoints solve

\[
\begin{aligned}
0={}&
\left[
 (\widehat\delta/\widehat c_2^2)_{\mathrm{center}}^2
 -\mathcal K^{\mathrm{error}}_{22}\right]\mathfrak m^2\\
&-2\left[
 (P/\widehat c_2^2)_{\mathrm{center}}
 (\widehat\delta/\widehat c_2^2)_{\mathrm{center}}
 -\mathcal K^{\mathrm{error}}_{12}\right]\mathfrak m\\
&+(P/\widehat c_2^2)_{\mathrm{center}}^2
 -\mathcal K^{\mathrm{error}}_{11}.
\end{aligned}
\tag{11}
\]

To verify (11), a line through the origin of the two normalized outputs
with this ratio meets the error ellipse precisely when

\[
\begin{aligned}
\left[
 (P/\widehat c_2^2)_{\mathrm{center}}
 -\mathfrak m
 (\widehat\delta/\widehat c_2^2)_{\mathrm{center}}
\right]^2
\le
\mathcal K^{\mathrm{error}}_{11}
-2\mathfrak m\mathcal K^{\mathrm{error}}_{12}
+\mathfrak m^2\mathcal K^{\mathrm{error}}_{22}.
\end{aligned}
\tag{12}
\]

This is the exact support interval of that linear functional on (3),
including a singular error matrix. Expanding gives the quadratic (11).
Its leading coefficient is positive by (10). Its roots are real because
the nonempty ellipse contains its center and the continuous ratio has
a compact interval as its image. A zero error matrix gives the repeated
root equal to the exact ratio.

For example, normalized centers \(0,2\) and error matrix (8) give

\[
3\mathfrak m^2+\frac65\mathfrak m-1=0,
\qquad
\boxed{
\frac{-3-2\sqrt{21}}{15}
\le\mathfrak m\le
\frac{-3+2\sqrt{21}}{15}.}
\tag{13}
\]

Again this is exact auxiliary arithmetic, not physical data. At actual
masses, a certified sequence whose absolute interval endpoints times
\(N\) tend to zero would prove the original small-ratio condition.
No such sequence has been evaluated.

## 5. The actual orientation attempts and their remaining input

The accepted full-current identities and strict Wronskian give

\[
\begin{aligned}
\bigl(c_1\partial_0^cc_1-c_2\partial_0^cc_2\bigr)\tau_1
 &=c_1P/Z_N^2+(\partial_0^cc_2)\widehat\delta/Z_N^2,\\
\bigl(c_1\partial_0^cc_1-c_2\partial_0^cc_2\bigr)\tau_2
 &=c_2P/Z_N^2+(\partial_0^cc_1)\widehat\delta/Z_N^2.
\end{aligned}
\tag{14}
\]

They are imported from [the common-zero theorem](inputs/original_ward_common_zero_geometry.md),
not a new lower bound on the complete electric response.
The actual strictly positive electric/magnetic derivative Gram also
does not supply that missing response: its existing proof explicitly
allows \(\tau_1=0\) with a strictly positive derivative Gram determinant,
and does not exclude \(\tau_1=\tau_2=0\). See
[its equations (24)--(28)](inputs/original_electric_magnetic_derivative_gram.md).

The exact source identity

\[
S_0=\gamma_0(\chi^B-\chi^E),\qquad T_0=\gamma_0\chi^E
\tag{15}
\]

cancels the electric-electric antisymmetric product before taking
norms. The surviving product is the signed electric-magnetic pairing
in the shared input, equation (11). Spatial inversion makes both
\(\chi^E\) and \(\chi^B\) transform by the same full matrix
\(i\gamma_0\); both original scalar readouts are even. The accepted
[spatial-parity calculation](inputs/spatial_parity_nonelimination.md)
therefore supplies no cancellation of this surviving pairing.

The companion [exact center-sign calculation](../haar/exact_center_sign_and_local_haar.md)
retains the link-center sum rather than replacing it by a positive
gauge probability. Its local center-dressed curvature has zero mean,
but its exact contraction with an adjoint transport is a nonzero real
antisymmetric matrix. A real antisymmetric matrix has zero quadratic
form on two identical real vectors, whereas exchanging two distinct
vectors reverses their bilinear contraction. The local Haar identity
thus cannot orient the two distinct full source contractions. Its
conditional zero electric/magnetic cross moment likewise does not
factor through the full Pfaffian, the retained source minors, or the
unequal thermal arcs. Those correlations remain in the same original
integral.

The linear \(c_i,s_i,\tau_i\) sources obey the center-parity calculation
directly. The cubic term of the complete \(B_0\) carries its explicit
\(1/\beta\) coefficient. No common positive-power order in \(\beta\)
is assigned separately to every breaking-source term: its full
Haar/Berezin integration by parts and all normalization contacts remain
required. The complete Ward sum is still an identity, not a center.

## 6. Verification and unproved acceptance input

`verify_ward_zero_section.py` checks four exact method groups: the
completed-square criterion; singular sections and boundary values;
the signed correlation example and the loss under sign reversal; and
the exact ratio polynomial and its endpoints. Source byte and Git-blob
verification are separate. These are finite algebra checks, not
evaluations of the interacting Wilson integral.

The input tree and four byte-exact inherited sources are pinned in
`source_provenance.json`. An independently attributed AI review is
required before treating this calculation as reviewed; a replay by
the author is not such a review.

Proved here: the exact section (5), its full singular cases, the
square-root-free exclusion (7), and the correlated ratio test (11).
Their physical application remains conditional on actual centers and
joint errors. Unproved: a physical numerator sign bracket, a nonzero
determinant margin at a tuned mass, a regular residual satisfying the
prescribed asymptotic limit, and the requested increment from 40.44.
No scoring ledger, direct Ward packet, or parallel branch is changed.
