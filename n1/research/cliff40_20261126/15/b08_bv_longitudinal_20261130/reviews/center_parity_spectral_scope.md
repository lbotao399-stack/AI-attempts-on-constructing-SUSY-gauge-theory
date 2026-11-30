# Author-independent analytic review of physical parity and longitudinal covariance

30 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/center_character`.
Reviewed authors: `/root/signed_scope` for parity;
`/root/longitudinal_rows` for the spectral calculation.
The coordinator's independent derivation of the parity implementation and
`/root/signed_scope`'s contribution to the spectral covariance interpretation
are disclosed contributions. Their calculation checks are contributor
verification. This reviewer contributed to the separate Haar component,
not to either theorem reviewed here.

**Decision:** accept the two bounded exact results with their stated
unresolved physical sign criteria. The reviewer adds zero scientific
groups and zero completion credit. This is an author-independent internal
AI analytic review, not external human refereeing or formal proof-system
certification. Reviewed score remains `1011/25 = 40.44`; target `40.45`
has not been established.

## 1. Full physical parity theorem

I checked the canonical implementation directly from the complete
canonical density and source map. Conjugation by
\(\Gamma(i\,\text{spatial inversion})\) sends the entire annihilation
column to \(-i\) times its inverted column and the entire creation
column to \(+i\) times its inverted column. In the reflected density,
\(B_m\) is conjugated by spatial inversion while \(A_{\rm can}\)
acquires its vector minus sign. The two annihilation phases cancel that
minus sign in the left Gaussian factor. The two creation phases cancel
the corresponding adjoint sign in the right factor. The determinant
and every exterior power in the middle transform by conjugacy. Thus
parity equation (8) applies to the full density, with no commutation of
a source through it.

The spatial Wilson factor and the entire temporal kernel are invariant
under simultaneous reflection/inversion of their original link
arguments. The SU(2) trace identity in parity (10) has the required
order. Product Haar measure, the complete temporal holonomy integral,
and physical Gauss invariance are preserved. The full unitary has
square equal to fermion parity and fourth power equal to the identity.
It preserves both ordinary and fermion-parity-inserted thermal traces,
so the antiperiodic and periodic seams are each preserved, with both
thermal arcs and every source order unchanged.

The source argument uses the complete ordered Berezin monomial map,
including the determinant/exterior density and both source orders.
It therefore preserves coincident contacts rather than treating that
map as an algebra homomorphism. The complete electric source retains
both anticommutator terms and both temporal boundary legs. The whole
Ward defect, Wilson source contacts and cubic terms transform together;
neither surviving ordered commutator is removed. The invariant mass
insertion does not remove its scalar Ward contact. The original
oriented Pfaffian polynomial, including singular charts, is preserved.

I checked the full state-space change in parity (19)–(22), including
the reflected matrix-element phase \(-i\gamma_0\). Spatial parity
exchanges \(p\) and \(-p\), so the proof correctly uses full momentum
orbits and does not assign parity to a generic fixed-momentum state.
Both states in every pair and all four source matrix elements are
retained. Their complete current, gamma-zero current, ordinary mixed,
and gamma-zero mixed contractions each sum to the two original
momentum contributions. The same construction applies independently
to both physical histories. Self-inverse momenta, degeneracies and
equal-eigenvalue contributions to the original \(c_2\) remain.

The vanishing local difference in parity (18) is valid in this complete
parity basis. It does not annihilate the original fixed-momentum
difference: parity (23)–(25) places that difference exactly in the
covariance between the two retained phase classes. The zero-current
and zero-class cases are handled by the nondivided identities. This
proves a source symmetry and redistribution, with no physical mixed
center cancellation and no signed physical value.

## 2. Complete longitudinal spectral calculation

I independently multiplied the four original rows in spectral (3)
and exchanged the two full independent histories. The symmetrized
coefficient in spectral (4) is exactly \(2\), coming from half of
the original product coefficient \(4\). Both terms with their
different ordinary/gamma-zero thermal weights remain. Every source
contraction is complete, and the primary formula has no division by
an individual current matrix element.

The actual-current weights in spectral (5) have total mass one only
when the complete ordered equal-eigenvalue pairs are included along
with the unequal-eigenvalue pairs. The proof includes both. The
zero-gap derivative multiplier vanishes while that contribution to
\(c_2\) remains. Therefore the global denominator in spectral (4)
is exactly \((Z_Nc_2)^2\), with no replacement by the derivative
current norm, a character norm, a vacuum weight or an unweighted
Haar norm.

The physical parity theorem gives all four channels in spectral (8):
the two equal-sign channels have opposite signed gap-difference
kernels, and the two unequal-sign channels have opposite signed
gap-sum kernels. The complete electric/current determinant (9)
multiplies each. No state sector is removed. The positive scalar
divided difference signs neither that determinant nor the complete
sum over channels.

For the auxiliary derivative-current law (10), I checked the generic
covariance decomposition (11), including its full same-transition
gamma-zero defect. The first mean is
\((\partial_0^cc_1)/G_+\), the second is \((A+C)/G_+\), and after
the complete parity resolution the mixed mean is \(\tau_2/G_+\).
Their covariance therefore gives exactly

\[
\left(\frac{G_+}{c_2}\right)^2
\left[\frac{\tau_2}{G_+}
-\frac{\partial_0^cc_1}{G_+}\frac{A+C}{G_+}\right]
=\frac{P}{(Z_Nc_2)^2}.
\]

The prefactor \((G_+/c_2)^2\) is retained. Complete current and
electric mixed trace bounds justify the displayed means and mixed
mean; no lower gap or unproved separate second moment is used.
The local term in the original basis is redistributed by the full
unitary change rather than set to zero without its physical symmetry.

I checked the determinant formula off the numerator-zero set:

\[
\delta=\frac{W(A+C)}{G_+}
+\frac{c_1P}{Z_N^2G_+},\qquad
P=0\ \Longrightarrow\
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\]

Both identities use the original source rows and their same mass.
Only the complete signed electric mean is required; the stronger
claim \(C>0\) is not assumed. Neither that mean nor the numerator
covariance is certified to have the required sign.

The complete polynomial-history mismatch in spectral (14) has the
correct coefficient, relative order of the two gap squares and
actual gamma-zero current contraction. Its covariance (16) has the
same physical prefactor and the complete polynomial as its second
argument. It is distinct from the electric covariance (12), so
\(P=0\) does not cancel it. The exact identity (15) retains both
the gap and geometric transfer factor. Neither a fixed-link scalar
substitution nor a new absolute polynomial bound is introduced.

The original longitudinal defect, optional same-mass endpoint
inequalities, regular-set small-ratio criterion and the cancellation
of the proposed bare-mass slope by the scalar contact are unchanged.
There is no supplied endpoint bracket, determinant margin on the
possible-zero set, admissible sequence or removable-zero assertion.

## 3. Replays, provenance and strict scope

The exact input is `af8a1738822ea8644907c49dd702af12c2b6bfbd`,
tree `79076ace0d981f7d9a7781f6158e2f14146f4d9a`.
I independently checked all six parity source copies and all ten
spectral inherited repository bindings against the fresh nontruncated
input tree and their byte counts, Git blobs and SHA-256 digests.
The accompanying review JSON binds the reviewed proof, verifier,
registry and certificate/receipt versions, the complete parity input
copies, and the full spectral source paths.

The two author verifiers were replayed in read-only default mode.
The spectral replay checks the complete independent-history algebra,
both arcs for admitted even and odd periods, all four sign channels,
normalization including zero gaps, the generic local defect, off-zero
determinant identity and retained polynomial covariance. The parity
replay checks its complete 64-state Fock fixture, all 4,096 ordered
source monomials and 265,721 nonzero source entries, six comparisons
of the two trace seams, all four spinor outputs in the full orbit
change, and every momentum at \(N=36,39\).

These programs check exact finite algebra. The analytic arguments
establish the corresponding full-source identities. Neither program
evaluates an interacting physical Pfaffian integral, assigns a physical
spectrum, or proves a current-normalized covariance estimate. The
canonical ledger, direct Ward lane, original Pfaffian source family,
\(\beta_N=4\log N\), all contacts, both arcs, independent histories
and the original normalization remain unchanged.
