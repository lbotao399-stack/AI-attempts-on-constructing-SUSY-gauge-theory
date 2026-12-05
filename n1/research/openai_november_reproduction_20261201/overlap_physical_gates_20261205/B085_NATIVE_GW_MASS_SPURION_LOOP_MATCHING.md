# Native Ginsparg–Wilson mass-source check for same-history overlap matching

This fixes which zero-mass coefficients are structurally protected before investing in two- or three-loop matching. It is not a computation of the two- or three-loop coefficients or a proof of the missing Ward estimate. The physical thermal AP boundary, original covariant averaging \(Q(U)\), and original Wilson/collar measure are kept. No auxiliary positive width is treated as a physical mass.

## Exact massless selection on the perturbative chart

Use the original normalization \(D+D^\dagger=2D^\dagger D\), \(D^\dagger=\Gamma D\Gamma\), and charge convention \(C^{-1}D^T C=D,\ C^{-1}\Gamma^T C=\Gamma\). The Majorana change of variables has infinitesimal generator \(J=\Gamma(1-D)\). In the skew kinetic bilinear its variation is proportional to
\[
 (1-D)\Gamma D+D\Gamma(1-D)=\{\Gamma,D\}-2D\Gamma D=0.
\]
Its Jacobian generator is \(\operatorname{Tr}\Gamma(1-D)\), which vanishes in the perturbative component connected to the free AP configuration (index zero). Thus on that chart this exact symmetry is a consistency check on calculated massless local coefficients; it is not a claim about a continuous nonanomalous chiral symmetry in every index sector. The improved scalar spurion \(m(1-D)\) has a nonzero transform: its kinetic variation above is replaced by \(2m(1-D)\Gamma(1-D)\). A numerical shift \(+uQ^\dagger Q\) has a different variation and must not be identified with this mass. If the bare operator is written \(D+\mu I\) rather than in improved form, the exact conversion is \(D+\mu I=(1+\mu)[D+\frac{\mu}{1+\mu}(1-D)]\). A normalized two-leg inverse then has the corresponding \((1+\mu)^{-1}\) factor, and the original raw Pfaffian and ordered sources retain their proper powers; this does not identify the improved endpoint with a different literal Ward source. See [Lüscher, exact lattice chiral symmetry](https://arxiv.org/abs/hep-lat/9802011) for the Ginsparg–Wilson mechanism.

## The source which must be matched is not the mass inferred from a coarse propagator alone

On the regular massless locus set \(K=D^{-1}-I=iH\). Then \(H=H^\dagger\), \(\{\Gamma,H\}=0\). In the improved mass parameterization, with both normal-form endpoints kept,
\[
 D_m=D+m(1-D),\qquad S_m=(1-D)D_m^{-1}=K(1+mK)^{-1}.
\]
Let \(Q Q^\dagger=I\), with the original trackable, mass-independent gauge transports, \(Q\Gamma=\Gamma_c Q\), and \(P=Q^\dagger Q\). The original improved contact-subtracted coarse kernel at zero is \(QKQ^\dagger\). Exact differentiation of its original source gives
\[
 \frac{d}{dm}\big(QS_mQ^\dagger\big)_{m=0}
  =Q H^2 Q^\dagger
  =(QHQ^\dagger)^2+B^\dagger B,\qquad
 B=(I-P)H Q^\dagger .
\]
The second term is positive as an operator on this fixed gauge history. Recreating the mass by only replacing \(K\) with \(QKQ^\dagger\) loses it. For two nested original smoothers \(Q_1\), \(Q_2\), there is an exact same-history telescope: with \(\mathcal L_Q(H)=QH^2Q^\dagger-(QHQ^\dagger)^2\),
\[
 \mathcal L_{Q_2Q_1}(H)
 = Q_2 \mathcal L_{Q_1}(H)Q_2^\dagger
   +\mathcal L_{Q_2}(Q_1 H Q_1^\dagger).
\]
Both terms are positive, with no perturbative claim needed. This identifies a concrete operator to calculate/control at two- or three-loop order together with the literal current projections. Positivity of \(\mathcal L\) is not positivity of its signed Ward contraction. Taking the expectation or a mass derivative after weighting uses the original source dependence. On the regular index-zero locus \(\partial_m \log |\mathrm{Pf}(C D_m)|_{m=0}=\frac12\operatorname{Re}\operatorname{Tr}K=0\) fieldwise; on an analytic chart where regular fields are dense the corresponding undivided vacuum Pf derivative extends as zero. No division is taken on disconnected or identically singular sectors, and nonzero mass and source-dependent Pf derivatives still contribute actual connected terms.

## Finite positive-mass alternative and perturbative scope

If unshifted \(D\) can be singular, use the physical strictly positive \(m\) and original improved endpoints directly. On the regular locus
\[
 \frac{\operatorname{Re}S_m}{m}=H^2(1+m^2H^2)^{-1},
\]
a positive operator \(\preceq m^{-2}I\). At a genuine zero mode \(S_m=1/m\) and the right-hand side is read by the continuous scalar saturation \(1/m^2\), not an inverse of the zero mass matrix. This gives a measurable original finite-mass source diagnostic without a false \(N\)-uniform Neumann series through an AP holonomy pole. The moment at \(m=0\) is not uniformly bounded by this formula as \(m\to0\).

For a score-relevant calculation, keep the nested \(B^\dagger B\), literal Ward/current endpoints and vacuum/contact factors on the same Wilsonian history. Then bound the first omitted shell coefficient **relative to the actual retained Ward resolution**. A two-/three-loop Taylor polynomial at a single flat background, or the exact absence of a symmetry-forbidden bare additive mass on the perturbative chart, cannot establish the native signed remainder, prove that the ambient sectors occupy that chart, or close B08.5.

Exact rational replay: 1,440 grouped matrix identities on 160 regular and 32 singular unshifted normalized overlaps, testing chiral kinetic identity, zero trace of the true scalar spurion on regular lifts, nested contact accumulation and positive-mass saturation on the original zero eigenspace. This is finite algebra, not a perturbative coefficient calculation.
