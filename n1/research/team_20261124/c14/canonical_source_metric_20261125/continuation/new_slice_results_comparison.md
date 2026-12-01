# Scope comparison with the signed magnetic and electric results

Human operator: **Li Botao**. Source and implication check: **ChatGPT, GPT-6 Astra Pro**, worker `/root/quartic_full_space_review`. Date: **24 November 2026, Pacific date**. This checks compatibility and consequences; it is not an independent revalidation of the complete two new proof packets. No remote branch was changed.

Inspected immutable proofs:

- [PR86 magnetic contact and equal-time entropy][magnetic], head `374981d89e6b3d8f507ba6155529a9525410190b`, proof blob `0abbd3a91a4703fc628123cb4ee857b5f7d7bd21`; its source review has blob `ecd30bf168e58e6752ac4cb4964b40ae01fe49da`.
- [PR89 electric flux and signed temporal plaquette][electric], head `c1d537708042d4b96cd1ae297a070bdf06e07c67`, proof blob `a05dd65782d515e86dafe15a0d18e70575f8b251`.

Both address the actual Wilson theory at every common period \(N\ge3\), \(0<g\le1\), and both mass signs in \(|m|\le1/2592\), with the physical antiperiodic thermal seam. This parameter domain is substantially broader than the small-coupling, fixed-reference-volume signed-normalization theorem in the present continuation.

## What is added

PR86 proves spatial-clover second-moment and small-value control, joint magnetic distribution entropy bounds on one spatial slice, and the exact magnetic-gluino Dirac-equation contact. It also obtains the positive equal-time anticommutator of the individually realized magnetic-gluino insertion. Its equation (8) uses the same exact canonical source Gram matrix as PR80; the new pressure argument supplies the nontrivial normalized magnetic expectation. Thus it does settle a particular source/composite estimate on both mass signs. A statement that no composite control exists would now be too broad.

There is a direct time-separated consequence for the self-adjoint physical odd insertion \(X\) already defined in PR86 section 5, where \(X^2=A_B\). Let \(T\) be that source's positive physical transfer and let \(n\) be an integer temporal separation. Its existing pressure constant is
\[
D=\log[9^6e^{18}(1-1/2592)^{-6}].
\]
For \(0\le n\le N\), positivity and the weighted arithmetic--geometric mean inequality in the spectral trace give
\[
\boxed{
0\le
\frac{\operatorname{Tr}(T^{N-n}XT^nX)}
{g^2\operatorname{Tr}T^N}
\le\frac{\langle A_B\rangle_m}{g^2}
\le\frac{12(D+\tfrac32\log2)}{1+m}.}
\tag{1}
\]
For the middle inequality, each product of two transfer eigenvalues to powers \(N-n\) and \(n\) is at most the weighted sum of their \(N\)th powers; the squared matrix elements of self-adjoint \(X\) are symmetric. Summation gives \(\operatorname{Tr}(T^NX^2)\). The last inequality is exactly PR86 equations (6) and (8), summed over its three spatial planes. Time-separated insertions use the original single-insertion transfer map. The endpoint Hilbert products in (1) do not replace the original coincident Berezin contact polynomial. This is a uniform lattice insertion bound at scale \(1/g\); physical spacing rescalings and the full renormalized composite hierarchy require their own estimates.

PR89 adds a positive one-link electric representation law with an entropy bound and the signed temporal-plaquette first moment. In its notation \(\beta=4/g^2\), its exact estimates include
\[
D_{\rm KL}(Q\Vert p_\beta)\le3(D+9\log11),
\qquad
-(4+2D/\log2)\le
\beta\left\langle1-\operatorname{tr}_{\mathbf2}U_p/2\right\rangle_m
\le2.
\tag{2}
\]
The second statement is an oriented spacetime expectation, not a positive probability estimate for every temporal plaquette event. It does not provide the temporal-clover square with gluino insertions.

## What still does not transfer automatically

The physical pressure comparison in the new packets gives, for the unrestricted full-history absolute Pfaffian comparison, only the immediate consequence
\[
\frac{Z_{\rm abs}}{Z_m}\le e^{DN^4}.
\tag{3}
\]
Equation (3) is the available comparison from their displayed numerator and denominator bounds, not a lower bound on the actual ratio. Their local tilt and entropy arguments cancel this extensive pressure cost by the number of translated observables. That cancellation does not supply all coefficients of an arbitrary Grassmann source polynomial or all joint spacetime spectators.

The gauge-invariant magnetic insertion in (1) stays in the physical Hilbert space. Its estimate supplies no comparison for charged intermediate spaces. Neither packet bounds the static-to-physical thermal ratio required by a general charged time word, proves an ultraviolet-uniform complete original-source/composite dictionary, or proves the prescribed-terminal scalar body of the retained-fermion density is nonzero. Entropy at fixed source tuple size does not by itself control every higher composite moment at its prescribed physical radius.

The new packets concern the actual original Wilson transfer. The complete covariant repeated-free reference at positive blocking depth has no transfer theorem supplied by those results. Therefore they do not replace the present signed reference and full-history estimates. They are complementary physical-observable inputs; C14, C15, the tuned critical mass, and the complete next-input theorem remain open under their unchanged criteria.

[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/374981d89e6b3d8f507ba6155529a9525410190b/n1/research/wilson_signed_magnetic_contact/README.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c1d537708042d4b96cd1ae297a070bdf06e07c67/n1/research/wilson_signed_electric_flux/README.md
