# Complete coarse Taylor responses from the original normalized kernel

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, hierarchical-source/extraction agent.**
The original-variable kernel-ratio route was proposed by the root agent.
The coefficient and support estimates below are supplied here.

The scope and the explicit-corollary constants are independently
checked in
[coarse_response_scope_review.md](../compact/coarse_response_scope_review.md),
including its final addendum.

This is an additional theorem about the complete compact output.
It gives a positive coarse Taylor radius and a connected bound for every
mixed coarse, retained-fermion, and original-source response. It does
not identify the resulting patchwise coefficients with global local
functions of the real coarse base field.

## 1. Keep the integration variables and the real center fixed

Choose any real coarse field in the already proved intrinsic domain.
Denote this fixed center by \(\bar U_0\). All forest coordinates,
the stationary coordinate \(v\), the finite matrix \(T_N\), the good
indicators, and the complete compact hard domain are chosen at
\(\bar U_0\), and remain fixed throughout the following Taylor expansion.

In the original physical fine Haar integral, the next coarse field
occurs in the numerator of the normalized auxiliary gauge kernel.
The original fine Wilson action, full lifted Pfaffian, original
fermion block, and all original site-source factors depend on the
fine variables. The denominator of the gauge kernel depends on the
complete fine-path average, not on its coarse argument.

For an oriented coarse edge, let \(M_e(U)\) be its actual average over
all 81 prescribed fine transports. Then \(\|M_e(U)\|\le1\) on every
real compact fine configuration. The corresponding kernel has the
coarse dependence

\[
 K_g(\bar U_e\mid U)
   =\frac{\exp[(4/g^2)\operatorname{Tr}(\bar U_e^{-1}M_e(U))/2]}
           {\text{the exact fine-field-dependent normalization}}.
                                                               \tag{1}
\]

Only the dependence needed for the following ratio is displayed;
all field-independent factors and the exact denominator are retained
in the complete density.

Write a coarse increment with all three Pauli coordinates as
\(\bar U_e=\bar U_{0,e}\exp(i a_e\cdot\sigma/2)\). The exact ratio is

\[
 \frac{K_g(\bar U_e\mid U)}{K_g(\bar U_{0,e}\mid U)}
  =\exp\left[
   \frac4{g^2}\,
   \frac{\operatorname{Tr}
    \{[\exp(-i a_e\cdot\sigma/2)-\mathbf1]
                         \bar U_{0,e}^{-1}M_e(U)\}}2
       \right].
                                                               \tag{2}
\]

The dot in this expression means the existing Pauli-coordinate
matrix exponential, not a deletion or restriction of its directions.
The complete fine integral is unchanged at zero increment.

Equation (2) is valid on the original compact fine integration domain.
There is no need to continue the mean, whitening matrix, Haar indicator,
or principal logarithm in the coarse variables. No integration contour
is moved. The exponential in (2) is entire in the coarse coordinates.
For every real fluctuation vector, including points outside a hard
indicator, the exponential fine coordinates are still compact SU(2)
matrices. Hence the complete bound below is also valid as the global
weak-factor supremum required by the connected-log theorem.

## 2. The complete analytic majorant and its actual response support

At common coarse component radius \(\sigma_{\rm coarse}>0\), the full
absolute coefficient norm of the exponent in (2) is at most

\[
       \frac4{g^2}\left(e^{3\sigma_{\rm coarse}/2}-1\right).
                                                               \tag{3}
\]

Indeed every Pauli generator has operator norm one, each coordinate
comes with the factor \(1/2\), and the ordered exponential series
has complete coefficient majorant \(e^{3\sigma_{\rm coarse}/2}\).
The constant term is subtracted exactly.
The normalized trace satisfies
\(|\operatorname{Tr}(AM_e)/2|\le\|A\|\|M_e\|\le\|A\|\).
This proof controls the sum of all Taylor coefficients, not merely
the supremum of the analytic function.

Each original averaging support has at most 162 fine sites. After the
fixed finite-range change its declared support contains at most
\(162v_N\) coarse cells, where \(v_N=(2R_N+5)^4\) is the constant
already used in the one-step parameter note. Include the actual
coarse-edge mark and both its endpoints in that support. A fixed
transformed cell can be charged to at most \(81v_N\) fine roots,
and at most eight original kernel supports meet each such root.
Thus the response-label rooted count is bounded by \(648v_N\).

Define the explicit finite geometry factor

\[
       B_{\rm response}=648v_N\,e^{486b v_N}.               \tag{4}
\]

The exponent is \(3b\) times the upper support size \(162v_N\).
All fine paths, including seam crossings and windings on a periodic
quotient, retain their full support. Periodic identification only
reduces the cell counts.

Choose the strictly positive radius

\[
 \boxed{\displaystyle
 \sigma_{\rm coarse}(g)
  =\frac23\log\!\left[
       1+\frac{g^2}{4}
          \min\left\{\frac12,\frac{b}{16B_{\rm response}}\right\}
                   \right].}                              \tag{5}
\]

At this radius (3) is exactly
\(\min\{1/2,b/(16B_{\rm response})\}\).
For a complete coefficient potential of norm at most \(1/2\),
its Mayer factor has norm at most twice that potential norm.
Equations (3)--(5) therefore give the complete weak-response bound

\[
 \sup_x\sum_{\text{response supports }X\ni x}
     e^{3b|X|}\|w_X^{\rm response}\|
                      \le b/8.                            \tag{6}
\]

Every coarse Taylor degree is retained. The radius depends on the
coupling by the exact formula (5), and is independent of the volume.

## 3. The entire mixed logarithm

The actual one-step choice in
[one_copy_parameter_selection.md](../quartic/one_copy_parameter_selection.md)
bounds all previous elementary bad-block and weak factors by \(b/4\).
Adding the response factors (2) gives a total elementary norm at most
\(3b/8\).

The two tree inductions in
[one_copy_connected_logarithm.md](one_copy_connected_logarithm.md),
equations (9) and (10), only require that this norm be at most \(b\).
Their stated \(b/4\) sufficient hypothesis leaves unused margin.
Applying the same displayed inequalities with \(3b/8\le b\) therefore
proves, without any change of supports or radii,

\[
 \boxed{\displaystyle
 \sup_x\sum_{P\ni x}e^{b|P|}
   \sum_{I,\alpha,\beta}
      |[(\log\Xi)_P]_{I,\alpha,\beta}|\,
      2^{|I|}\prod_l\rho_l^{\alpha_l}
                        \sigma_{\rm coarse}^{|\beta|}
            \le\frac{3b}{8}.}                             \tag{7}
\]

Here \(\beta\) records the complete nonnegative powers of all coarse
Pauli-coordinate increments. The coefficients are Taylor coefficients,
with their usual factorials already included. The definitions of the
retained index \(I\), original marks \(\alpha\), and positive original
radii \(\rho_l\) are exactly those of the logarithm theorem.

The representation of each term contains every coarse-response
endpoint and every actual integration/source support joining those
endpoints. Its connectedness follows from the same two graph
constructions. In particular the proof supplies an all-order
coarse-response estimate, not an inference from a two-response
covariance bound.

The external retained Gaussian and every exact scalar factor remain
frozen at \(\bar U_0\). All dependence on the changed coarse field is
contained in the new weak factors and their logarithm. The exact
unnormalized density is their full integral multiplied by those
unchanged factors. At fixed coarse increment, the complete normalized
source expression is obtained by subtracting that same logarithm at
zero retained/original sources. The full retained Majorana integral
is still required for the physical normalization.

The convergent scalar logarithm in (7) fixes a nonzero complex
normalizer on the displayed coarse polydisc. It is not justified by
a hypothetical lower bound on a complex integral: it follows from
the convergent hard-core logarithm itself.

## 4. The support conclusion that is, and is not, proved

For a fixed base field \(\bar U_0\), equation (7) is a local analytic
series in the coarse increments. Its coefficients are uniformly
bounded over all allowed real centers, and all coarse-response
endpoints occur in the connected support. This is a substantive
extension beyond a theorem only at real zero coarse increment.

The elementary block measures nevertheless use
\(v(\bar U_0)\) and \(T_N(\bar U_0)\). Their coefficient values can
depend on distant links of the base field. The response expansion
does not supply a single intrinsic representation in which the
coefficient assigned to \(P\) is a function only of the actual
base-field links in \(P\), valid throughout the coarse family.
In particular, the zero-increment coefficients are not localized
merely by assigning a support to nonzero Taylor marks.

That stronger requirement is explicit in
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md),
section 1: a coefficient assigned a connected support depends only
on its links. The C11 joint norm in
[curved_operator_extension.md](../../stage35_followup_20261124/gauge/curved_operator_extension.md),
section 1, imports the common connected-mean/inverse analytic domain
and that support norm. The present patchwise response theorem does
not silently replace it by a uniform-center seminorm.

A proof localizing the actual base dependence of the compact
bad-block measures, or an exact equivalent construction with that
dependence already local, is still needed for full C13 acceptance.
The actual forest symmetry transformation and the complete operator
normal-form requirement also remain unchanged.
