# Independent review of the cover and summed scalar Ward argument

**24 November 2026. Reviewer: GPT-6 Astra Pro, quartic agent.
Authors reviewed: GPT-6 Astra Pro, root and extraction agents.
Human operator: Li Botao. Task: Issue 27. Separately attributed AI review.**

Reviewed the actual first-step
[cover templates](../extraction/cover_templates_and_bulk_jets.md) and
[summed Ward calculation](../extraction/summed_scalar_ward_and_chern_simons.md).
The stated bulk classification and exclusion of the four bulk
Chern--Simons coefficients are accepted. Their finite-volume differences
remain part of the complete physical remainder.

## The volume-independence objection and its resolution

A uniform finite-volume norm alone would only bound an unrelated
finite-volume Chern--Simons coefficient by a vanishing large-volume
quantity. It would not make each such coefficient zero. The cover
note supplies the additional statement actually needed here:
one common convergent labelled rule defines the bulk coefficients.

The relevant labels include all path words, matrix-power blocks,
stationary substitutions, original compact region and Haar variables,
and the actual finite covariance collars. The finite active inverse
depends on that entire collar union. It does not have an exterior
normalizer, and no numerical inverse-decay path is called its
functional support.

For a small lifted graph, every operation has the same finite local
data on the cover and on a sufficiently large torus. Large or wrapping
graphs are charged by their actual unquotiented path and box labels.
The cover operator inequalities and the separate lifted-endpoint
matrix-power estimate justify these nonnegative majorants before
periodization; a cancellation between different winding images is
not used to bound an individual cover term.

The resulting full difference bound
\[
                  2K(g)e^{-bL/4}
\]
and its derivative and displacement-moment version are sufficient
for the volume-independent bulk jet. Original scalar reference
trace series and per-site constants must be included, as the note
does explicitly. Finite-volume winding contributions are retained
as the unmatched tail. Atomwise gauge covariance is not an assumption.

## Direct low-degree Ward calculation

The linear scalar trace vanishes because the connection is traceless.
The degree-two expression has a symmetric coefficient multiplying
\(\operatorname{tr}A_\mu A_\nu\); its linear gauge variation is
\(-2\operatorname{tr}\omega K_{\mu\nu}\partial_\mu A_\nu\).
Independence of the local jets makes every coefficient zero.

At degree three, integration by parts makes the coefficient of
\(\operatorname{tr}A_\mu\partial_\nu A_\rho\) antisymmetric in
the first and third positions. Its linear gauge variation additionally
makes it antisymmetric in the first two. The resulting tensor is
fully antisymmetric. The non-Abelian Ward identity fixes the entire
cubic completion with coefficient \(2/3\):
\[
 \delta\operatorname{tr}\left(A\wedge dA+\frac23 A\wedge A\wedge A\right)
                       =d\operatorname{tr}(\omega\,dA).
\]
Thus a constant one-form times this three-form is genuinely a possible
intermediate answer in four dimensions without rotational symmetry.
It is not excluded by an assumed microscopic coordinate symmetry
of the asymmetric blocking forest.

For degree four, the variational derivative is covariant. A point
gauge choice removes the connection and its symmetrized ordinary
jets, leaving the degree-three covariant jets \(D_\nu F_{\rho\sigma}\).
The displayed reconstruction of the quadratic curvature tensor
uses the four contributions \(2K,K,K,2K\), hence its exact factor
\(1/6\). The Fourier convention is now stated explicitly:
ordinary differentiation has symbol \(ip\). With that convention
\(\operatorname{tr}RFF/8\) has the required quadratic normalization
\(\operatorname{tr}AKA/2\).

After this covariant completion, a zero linearized variational
derivative is a Bianchi identity and hence vanishes in its full
covariant form. Varying along the complete line \(tA\) identifies
the remaining local functional as an integrated derivative. The
fully antisymmetric curvature-pair density is retained separately;
it cannot be deleted by assigning it a globally single-valued
primitive on every compact sector. The resulting twenty-one
curvature-pair types are the complete symmetric plane-pair list.

## Exact global pure-gauge test

The specified radial bump gives a smooth periodic \(SU(2)\) map:
at the center, \(\pi-f(r)\) is an odd smooth function and
\(\sin f(r)/r\) is smooth in \(r^2\); at the outer sphere every
derivative vanishes. For the stated sign of the Pauli exponential,
the full trace integral is
\[
 \int\operatorname{tr}(h^{-1}dh)^3
   =-48\pi\int_0^{1/4}f'(r)\sin^2f(r)\,dr
   =-48\pi\int_\pi^0\sin^2u\,du
   =24\pi^2.
\]
The Maurer--Cartan identity therefore gives exactly
\[
 \int\operatorname{tr}\left(A\,dA+\frac23 A^3\right)
               =-\frac13\,24\pi^2=-8\pi^2.
\]
Making the map independent of one coordinate isolates the corresponding
one-form coefficient. The other three such integrals vanish.

The lattice links are the actual group elements
\(h(x/L)^{-1}h((x+\hat\mu)/L)\). Every plaquette and holonomy is
identity, and the periodic transformation preserves the thermal
spin prescription. Exact gauge invariance of the full scalar
logarithm therefore applies at every finite \(L\).

The logarithm has its real branch because the full lifted Pfaffian
integral is positive on the stated real mass domain. No additive
quantized imaginary phase can absorb this finite gauge identity.

## Remainder and accepted scope

The complete coefficient norm and its eighth support moment pay the
smooth mesh Taylor remainders and periodic Riemann-sum errors.
The deliberately conservative constants in equation (8) of the Ward
note dominate the product-rule, Pauli-conversion, and partition counts.
The author has clarified that Cauchy's formula concerns the analytic
field atom or its finite mesh jet. The smooth bump is not assumed
holomorphic in a mesh parameter; its real derivatives through order
eight are the actual inputs to the remainder.

For each direction the complete identity is consequently
\[
 0=-8\pi^2L c_\nu+R_L,\qquad
 |R_L|\le K_h+4K(g)L^4e^{-bL/8}.
\]
The cover coefficient \(c_\nu\) is independent of \(L\). Division by
\(8\pi^2L\), followed by the exact limit, proves \(c_\nu=0\).
The conclusion is about the actual bulk coefficient, not an assertion
that each finite-volume jet equals its bulk limit.

This establishes the missing bulk scalar classification input.
The finite-cutoff extraction still retains all sixty-eight complete
representatives and its exact bounded remainder, including every
orientation-odd, nonlinear, finite-volume, and winding contribution.
The pure-gauge family is only a family of coefficient tests; no
integrated configuration, spinor, color, or source degree is removed.
