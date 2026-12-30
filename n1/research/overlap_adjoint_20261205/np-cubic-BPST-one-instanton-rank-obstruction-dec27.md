# One-instanton saddle rank obstruction for the local cubic gluino probe

27 December 2026 UTC. Research only; a continuum semiclassical check of the additional cubic channel identified in np-curvature-spin32-cubic-selection-and-nilpotency-dec27.md, not a claim about the exact interacting AP functional or the renormalized raw mixing coefficient.

## Proposition

For a BPST SU(2) instanton (or its conjugate anti-instanton) on Euclidean R^4, the four adjoint Weyl zero modes at any one point span a space of dimension at most two in the color-spin fiber. Consequently the leading zero-mode-saturated semiclassical value of every local product of three gluinos of the occupied chirality at that point is zero, including the charge-three spin-3/2 cubic
$$
 T_{\alpha\beta\gamma}
 =\epsilon_{abc}\lambda^a_{(\alpha}\lambda^b_\beta\lambda^c_{\gamma)}.
$$
The same statement holds for its conjugate in the charge-minus-one instanton sector. It holds at every collective-coordinate value and after smearing the **local** cubic, gauge orientation and spacetime position. It does not hold as stated for three distinct insertion points.

## Proof

The explicit normalized supersymmetric and superconformal zero-mode wavefunctions for the unit-charge SU(2) instanton are given by T. Schaefer, [Gluino Condensation in an Interacting Instanton Ensemble](https://arxiv.org/abs/hep-ph/0003290), §III equations (10)–(11), regular gauge. Equivalently see the four collective coordinates in [The Instanton Hunter's Guide](https://arxiv.org/abs/hep-th/9804009), §3.1 (3.6)–(3.7). Only two supersymmetric and two superconformal parameters occur for gauge group SU(2) and |k|=1; there are no additional color-orientation fermion zero modes.

Absorb the smooth scalar radial factors and use the symmetric color-spinor description of the adjoint. At fixed x, the two supersymmetric modes are the columns of a 6×2 matrix A(x) proportional to the linear map F_{\alpha\beta}^a(x). The two superconformal modes are columns of A(x)X(x), where X is a 2×2 matrix proportional to the coordinate bispinor relative to the instanton center. This follows directly by multiplying the two-mode symmetric tensor in Eq. (10) by x^\beta{}_{\dot\gamma}; Eq. (11) differs only by the scalar normalization included in X. No detailed normalization coefficient is needed. For four independent Grassmann collective coordinates η=(ξ_1,ξ_2,\bar η_1,\bar η_2), the zero-mode field values form
$$
 \lambda_{\rm zm}(x)=A(x)\,[I_2\;\;X(x)]\,\eta.
$$
Thus every individual color-spin slot at x is a linear combination of the same two Grassmann forms ζ_1(x),ζ_2(x). Every exterior product of three such forms vanishes. Equivalently the 6×4 point-evaluation matrix has rank ≤2, so its third exterior power is zero. The color tensor, spin symmetrization and conjugate orientation do not affect this argument. All four-mode saturated expectation integrands with T(y) and any one extra occupied-chirality gluino insertion or linear combination at another x vanish before integration because the three local T slots already have zero wedge. This is independent of the choice of basis in the four-dimensional kernel.

## Consequences for the direct nonperturbative diagnostic

1. The cubic probe has an allowed integer-overlap-index selection ν=±4; that selection alone does not guarantee a nonzero saturated determinant. At the classical |k|=1 BPST saddle the determinant is exactly zero for ANY choice of the fourth source row, even if that row is a derivative of a gauge-covariant zero mode at a distinct x. The leading saddle contribution to the neutralized raw B–T and Q_-O–T probes with a local cubic at y is therefore absent. This is a practical negative result for the most naive instanton test.
2. A generic fluctuation in the same topological sector need not preserve the rank-two factorization. If the zero eigenspace is isolated and a regular saddle expansion is valid, the wedge can first arise from a perturbed mode. In a centered Gaussian expansion of the gauge fluctuations, terms with a single fluctuation average to zero, so an even correction (including the action/measure and other source variation) is the first possible nonzero fluctuation contribution. This is a statement about the formal saddle expansion, not a uniform expansion of the strongly interacting functional on the compact AP hierarchy. It does not prove nonvanishing at the next order.
3. Generic overlap configurations in the minimal-index sector do not have the BPST pointwise rank-two property; an arbitrary smooth SU(2) connection is not necessarily self-dual. In particular the exact signed exterior determinant bound in np-raw-FD-zero-mode-cutoff-bound-dec27.md is still needed. A local point-split cubic arranged as three separated insertions can have a nonzero wedge even on BPST, since ζ(x_i) differs by position. Such a signal cannot be identified with the local T coefficient without controlling the collapse and its renormalized counterterms. A finite torus with AP spin and the original collar is not R^4 BPST; no claim is made about a classical self-dual saddle in every admitted period.
4. The earlier matched-current chain still implies q_-O=κD with no independent cubic direction in the matched descendant scheme. This rank obstruction concerns measurement of possible NP mixing in a separately fixed raw FD source. It is not a way to bypass that exact operator identity.

A finite exact symbolic checker factors a generic A[I,X] and verifies all 3×3 minors identically vanish; a simple rank-three perturbation shows this is a saddle property, not a rank theorem for general four-mode kernels. No numerical/continuum coefficient, no grade.

Independent analytic audit on 27 December 2026: the regular-gauge SS/SC scalar ratio in Schaefer (10)–(11) is 1/(sqrt(2) rho); the pointwise factorization is exact in either gauge. The formal Gaussian statement assumes fixed genuine saddle, isolated zero eigenspace and removal of collective/gauge directions. Exact symbolic checker `check_np_BPS_cubic_rank_dec27.py` passes all 80 generic 3×3 minors and rank-breaking/split-point countermodels. No interacting saddle weight inferred.
