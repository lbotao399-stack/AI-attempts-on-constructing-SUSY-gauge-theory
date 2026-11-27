# Separate analytic review: reflected-mass full sources and summed theta interfaces

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/mass_domain_research`. Main author reviewed: ChatGPT, GPT-6 Astra
Pro, `/root/source_norm_research`. The translated auxiliary-tiling
mechanism and additional normalization/scope suggestions were supplied
by `/root`; the source documents state that contribution explicitly.
Scientific input: `30810e06fc34b9fec1fdde22d1fe6f96723cf292`.

This is a distinct internal AI analytic review. It is not external human
refereeing or formal verification. I did not author the source comparison
or the translated-tiling argument and made no changes to the author's
files. I requested the precision corrections recorded below.

**Verdict: accept the full reflected-mass comparison and its integrated
source bounds, and accept the summed theta-interface corollary with its
stated real-mass/coupling domain and physical-normalization limitations.
No actual critical-domain closure or additional score credit is implied.**

The exact reviewed bytes are recorded in
[sources_analytic_snapshot.json](sources_analytic_snapshot.json):

| File | SHA-256 |
|---|---|
| `reflected_mass_full_sources.md` | `8347a3cc4fe92bd884dbf5429fc74bd2540f65349e277fd62c4ccc2111280e18` |
| `summed_theta_interface_sources.md` | `45c4d6615940a51ec3acd9fc2d2e2e3a643b0be6da7b67c000ad5b1dfa73ab26` |
| `verify_reflected_mass_full_sources.py` | `7f2c2583bedb625a29ad072fcabc0b08235102b83e3b559cba92d2cce2d584f2` |

## 1. Complete source algebra and kernel strata

The [main proof](../sources/reflected_mass_full_sources.md) keeps the
original source polynomial defined by complementary Pfaffian minors.
The charge and chirality conditions on the full external row matrix
are the pinned stage35 conditions. They imply the displayed identities
for the source Gram, including its compatibility with the original
Majorana charge and its commutation with chirality. The existing
four-row completion of arbitrary requested rows is an enlargement of
external tags and preserves their requested ordered coefficients.

For invertible matrices, the exact exterior Hilbert norm has square

\[
|P_{m,\varnothing}|^2\det(I+t^2G^\dagger G)^{1/2}.
\]

The square root is necessary: the singular values of the skew source
covariance occur in pairs. The proof retains every source subset,
including saturation, in this identity.

I independently checked the determinant powers in the imaginary probe.
With the proof's Hermitian \(K=F(\gamma_5D_W(m))^{-1}F^\dagger\),
the determinant identity is

\[
\det(D_W(m)+it\gamma_5F^\dagger F)
=\det D_W(m)\det(I+itK).
\]

Taking its modulus and using
\(|\det(I+itK)|^2=\det(I+t^2K^2)\) reproduces exactly the square
of the full source norm after the Pfaffian square identity. Thus the
probe is \(it\gamma_5F^\dagger F\), with precisely the chirality
factor shown. The test suite explicitly distinguishes it from the
incorrect probe without that factor.

Both squared expressions are continuous polynomials in the original
matrix entries, rows and conjugates. An invertible real-mass sequence
approaches every fixed real mass since the full determinant is a
nonzero mass polynomial. This proves the identity at kernels without
using a physical inverse to define any coefficient. The nonzero
saturated coefficients at a zero vacuum Pfaffian are retained.

## 2. The reflected-mass determinant comparison

Gamma-five Hermiticity gives the full block form in equation (10).
The two diagonal zero-mass blocks are positive semidefinite because
the complete real part of the Wilson matrix is positive semidefinite.
The source Gram is positive semidefinite and block diagonal in the
same complete basis. No simultaneous diagonalization of the kinetic
blocks and source Gram is assumed.

The doubled block matrix in equation (11) is a sum of three positive
semidefinite matrices: the zero-mass diagonal block, the two-sign
bare-mass matrix, and the imaginary source matrix. This decomposition
is valid for noncommuting diagonal kinetic and source blocks. For
nonzero mass, congruence by the positive comparison blocks proves
that both normalized diagonal blocks are contractions.

The full imaginary-probe matrix still contains both off-diagonal
kinetic blocks. Applying the positive block determinant inequality to
its product with its adjoint gives equation (15). The two subsequent
steps are valid: determinant monotonicity for the positive diagonal
blocks, and equality of the nonzero spectra of \(BB^\dagger\) and
\(B^\dagger B\). The reflected real-probe determinant is precisely
the resulting upper bound after the common positive congruence factors
are restored.

The Pfaffian orientation at positive reflected mass follows by the
continuous real-probe path, whose strictly positive real part prevents
a zero. Continuity at zero mass gives a nonnegative comparison. The
corrected statement explicitly distinguishes nonnegative orientation
at zero from strict positivity at nonzero reflected mass.

This proves the claimed pointwise bound

\[
\|P_m(U)\|_t
\le
\frac{\operatorname{Pf}[C(D_W(|m|;U)+tF^\dagger F)]}
     {\operatorname{Pf}(C)}
\]

on the complete original field space. The reflected mass appears only
in the comparison; the physical source polynomial and its physical
normalizer remain at the original mass.

## 3. Integrated normalization, moments and physical source rows

The positive-law moment input applies at \(|m|\). Its proof allows
arbitrary joint spacetime gauge dependence of the source rows and
uses their deterministic cube budgets. Therefore the full finite
binomial in equation (19) is justified. Its exponents and the moment
condition \(p_L>r/2\) include every source degree.

The transition back to the physical signed mass uses the actual
partition ratio

\[
\frac{Z(|m|,\beta,0)}{Z(m,\beta,0)}
\le\left(\frac{1+|m|}{1+m}\right)^{6N^4},
\qquad m>-1.
\]

No absolute partition is substituted for \(Z(m,\beta,0)\). The
bound's cost is explicitly retained at larger negative masses.

Choosing the auxiliary norm parameter to extract a coefficient gives
equation (20), including its power \((1024L^6B_F)^k\). This choice
does not alter a prescribed external source radius. With finitely
many source tags, summing the individual coefficient inequalities
at fixed positive radii is legitimate.

The actual hierarchical row budget and its stacked version are the
previously proved complete Gram calculations. Their use includes
overlapping physical blocks and all original gauge paths. At fixed
physical resolution the budget is proportional to the displayed
power of \(a\) exactly as stated, with no change to the source
normalization. The finite power of the logarithm from the inverse
moments is absorbed by the explicit elementary inequality (23).

The integrated signed source polynomial has empty coefficient exactly
one. A disintegrated empty coefficient can have an absolute gauge-L1
norm larger than one at negative mass. The final proof now separates
these statements and uses equation (19) at \(t=0\) for that absolute
vacuum norm. Disintegration preserves the stated L1 inequalities; it
does not establish a supremum of conditional ratios.

The cube side is fixed for a fixed finite tag list and divides every
lattice period. The cutoff statements hold on that declared family;
a fixed power-of-three cube side is compatible with the original
repeated scale-three lattices. There is no implicit claim uniform in
an increasing number of physical tags or in arbitrary moment order.

## 4. Translated auxiliary tilings and interface conditioning

I independently checked the central additional step in the
[theta corollary](../sources/summed_theta_interface_sources.md).
Since \(L\) divides the period, a translated cube tiling can place
any chosen differentiated link on cube boundaries. The link is then
absent from every internal cube form. All local inverse gaps in the
pointwise majorant are consequently constant along that link circle.

The deterministic hierarchical budget is unchanged by this translation.
The restricted Gram equals \(a^5R^{-8}\) times the number of source
sites in the translated cube, times the full twelve-output identity.
Summing those intersection counts gives the same \(a/R^4\) budget.
Stacking the full rows gives the stated sum bound independently of
their overlaps or gauge dependence.

A temporal translation may move the original antiperiodic seam into
an auxiliary cube. This does not invalidate the imported local
estimate. The internal cube graph is a contractible grid, including
a cube crossing the coordinate cut. Its inherited seam signs are a
vertex-sign coboundary. Diagonal sign conjugation preserves the local
eigenvalues and the restricted-row Gram norms. The final proof states
this auxiliary step; the full physical thermal signs remain in the
original Dirac operator and its action.

Each exceptional internal cube-kernel set has Haar measure zero by
the pinned inverse-gap estimate. Because the differentiated link is
not internal, this exceptional event depends only on the other link
variables. It therefore has zero measure under the orbit base measure
as well. The interface variation disintegration has uniformly bounded
fiber variation, so it cannot place mass on that exceptional base set.
Restricting first to an orbit-invariant bounded inverse-gap majorant
justifies Fubini; monotone convergence then removes the restriction.

The resulting pointwise source bound is the positive reflected vacuum
Pfaffian times an orbit-independent nonnegative factor. Only that
vacuum Pfaffian pays the degree-four circle estimate. No finite Fourier
degree is asserted for the gauge-dependent hierarchical source matrix
or for the full real source probe. This resolves the possible path
dependence problem without imposing a new path-frequency assumption.

The interface variation is explicitly essential/distributional
variation. Assigned values at isolated diagnostic zeros do not alter
the derivative measure. The full phase variation and probability-Haar
factor then give exactly

\[
\frac{128}{4\pi}\,96\pi=3072,
\qquad
3072\frac{1575}{854}=\frac{2419200}{427}.
\]

The inherited nonzero complex-theta partition supplies the second
factor, and the reflected partition comparison remains explicit.
The full source-norm triangle inequality proves the summed result;
the same coefficient-extraction argument gives equation (10).
Spectators use their pointwise bounds and specified interface values,
not a Haar-essential bound that could ignore the interface support.

## 5. Complete Ward sum and the physical spinor normalization

The original current tangent and theta Ward identity fix the external
factor \(g\), the tangent factor \(g/2\), both endpoint gluinos and
all transported adjoint colors. I checked these factors against the
original current construction and the previously accepted theta Ward
identity, equation (9), at immutable commit
[`9b4dac37de58729ce0734963ab47e287e1cfee33`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9b4dac37de58729ce0734963ab47e287e1cfee33/n1/research/cliff40_20261126/15/b08_theta_family/ward/original_theta_ward_interfaces.md).
This additional review reference is hashed in the snapshot. The endpoint
row's Euclidean norm is the full spinor norm
\(\|\xi_x\|_2\), since the charge, gamma and adjoint matrices are
unitary in their respective spaces.

The four-row charge/chirality completion has budget at most four
times that squared norm. Normalizing the auxiliary rows by twice the
norm gives one unit budget and leaves the original coefficient factor
\(2\|\xi_x\|_2\). Each physical block is likewise normalized only
inside the estimate, retaining the exact factor in equation (14).
The source list thus has \(12q+4\) tags and budget at most \(q+1\),
with the stated moment condition \(p_L>6q+2\).

The full endpoint sum is exactly

\[
\sum_{x,\mu,a}(\|\xi_x\|_2+\|\xi_{x+\mu}\|_2)
=24\sum_x\|\xi_x\|_2.
\]

The completion factor two cancels the tangent factor one half.
Together with \(\beta g^2=4\), the overall constant is

\[
\frac{2419200}{427}\times4\times24
=\frac{232243200}{427}.
\]

On the stated tube and angle disk the remaining first-line factor is
at most \(77414400/427\), apart from the retained spinor norm.
Parity makes exactly the even source degrees vanish in this Ward
contribution. The bound sums every odd degree of the original
physical source list, including the linear term.

The final proof explicitly applies the original physical conversion

\[
\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys},\qquad
a^{|I|/2}\|\xi_{\rm cell}\|
=a^{(|I|-1)/2}\|\xi_{\rm phys}\|.
\]

Thus complete summed vanishing holds for uniformly bounded lattice
spinor coefficients. For uniformly bounded physical spinor
parameters, the given proof establishes vanishing for each odd
degree at least three. The linear coefficient has no positive power
of \(a\), and complete physical-parameter Ward-norm vanishing is
explicitly unproved. Keeping this linear term is necessary; it cannot
be removed to assert a full physical Ward bound.

The fine-curvature qualification is also correct. The complete
four-leaf clover has the stated dimensionless norm bound, the
six-plane spinor contraction is bounded by twelve, and physical
rescaling contributes \(a^{-2}\). The corresponding possible
\(576a^{-4}\) row-budget cost is retained. The result therefore
does not silently extend to unrenormalized fine-curvature composites.

## 6. Verification, corrections and novelty boundary

Executed read-only:

```sh
python3 -I -B sources/verify_reflected_mass_full_sources.py
```

Observed exit code zero; **57 declared exact checks passed** on Python
3.12.14 with SymPy 1.14.0. The cases retain every coordinate of their
declared auxiliary matrices and enumerate every external source subset.
They include a noncommuting compatible Gram, a negative-mass kernel
with surviving saturated coefficients, complete zero-mass saturation,
the necessary imaginary chirality factor, and the translated budget
and normalization constants. These are finite algebraic fixtures,
not integrations of the Wilson theory or arbitrary-volume proofs.

I separately verified all eight dependency files against their byte
counts, SHA-256 hashes and Git blob hashes. Their immutable repository
locators are present. The author's receipt agrees with every listed
file. The snapshot records the exact reviewed bytes. Remote reads and
tree confirmations are attributed to the parent; I did not claim
separate fresh remote fetches during this review.

The final files resolve the requested precision points: zero-mass
nonnegative orientation; distinct integrated and absolute conditional
vacuum norms; seam conjugation under translated tilings;
essential/distributional interface variation; and the exact physical
spinor conversion with the unresolved linear Ward coefficient.

The new analytic steps are the complete reflected-mass comparison
and the orbit-independent local-gap majorant used for the summed
source interfaces. The source norm identity, local inverse moments,
partition comparison, circle estimate and interface variation bound
are imported and are not counted again as newly proved results.

The narrow mass tube has uniform bounds but is outside the imported
visible odd-channel necessary window at the prescribed running
coupling. On the full signed cap the reflected normalization cost
remains explicit and no sufficient critical-domain estimate is proved.
The corollary keeps real mass and coupling; it does not claim new
mixed complex-mass/coupling response estimates. No conditional
coarse-field supremum, complete physical linear Ward control,
compatible interacting trajectory, critical-root inclusion or
continuum identification follows. Original B08 remains open, and
no additional theta-zero or milestone credit is supported by this
analytic review.
