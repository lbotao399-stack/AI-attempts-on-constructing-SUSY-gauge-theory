# Flat-holonomy tests for an intrinsic Wilson–Majorana scalar logarithm

Wilson–Majorana C13. Human operator Li Botao. Research author OpenAI Codex. The existing signed source norm weights an actual connected support by the exponential of its number of cells. The periodic cubical fold preserves admissibility and covariance and gives a telescoping expansion in boxes. Here its isotropic exhaustion and a separate fixed-exterior link prescription are tested against exact regulator data. [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27) · [Fold and telescope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/33cf32da1e262767eadd2fcb02d8954f8b2d6459/n1/research/admissible_coarse_fold/README.md) · [C13 support norm, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_locality_20261124/extraction/covariant_complete_extraction.md)

## A single clamped link

On a periodic four-dimensional torus of even side at least four, put \(-I\) on every link. This field is flat and pure gauge by the vertex transformation \((-1)^{x_1+x_2+x_3+x_4}I\). Retain just one of its links, setting every other link equal to the identity. This makes exactly six plaquette products \(-I\). With the Wilson action \(\beta\sum_p(1-\frac12\operatorname{tr}_{\bf 2}U_p)\), its difference from the identity field is \(12\beta\). The adjoint shift on each link is unchanged, including its temporal spin sign. Hence the *entire* original Majorana Gaussian source polynomial, including the fixed Pfaffian orientation, agrees before and after this operation. Multiplication by the normalized Wilson weight changes every coefficient by the same factor \(e^{-12\beta}\); a gauge-independent partition normalization cancels in the ratio.

A scalar depending covariantly on just one edge is constant, since the gauge groups at its distinct endpoints act transitively on that link. The singleton term of the independently clamped mixed-difference expansion of the log density instead takes the value \(-12\beta\) relative to identity. Clamping also exits every coarse admissibility domain with \(\|I-U_p\|<2\), even when the starting curvature is zero. This is a counterexample to that prescription for intrinsic atoms. The fold of PR 42 uses compensating exterior links and avoids this single-edge defect.

## Necessary winding estimate

Suppose \(V=\sum_Y V_Y\) is a gauge-invariant scalar logarithm on a coarse torus, with individually invariant scalar terms depending only on their declared connected cell supports and

$$
\sup_x \sum_{Y\ni x}e^{b|Y|}\sup|V_Y|\le\epsilon,\qquad b>0.
$$

Here cells label vertices and the base cells of their links; enlarge a support to include its link endpoints if required. Take a flat field with holonomy \(\Omega\) in direction \(\mu\), all other holonomies the identity, and use a representative that differs from the identity only on a single seam. For a support on which every loop has zero winding in direction \(\mu\), fix a spanning tree and transport the identity gauge frame along it. Flatness and the specified other holonomies make that frame consistent on every remaining edge, so the restriction is gauge-equivalent to the identity field. Every contributing support must therefore contain at least one cell in every \(\mu\)-slice, in particular one seam cell. For \(V_c\) cells and period \(L_\mu\),

$$
|V(\Omega)-V(I)|\le2\epsilon\frac{V_c}{L_\mu}e^{-b L_\mu}.       \tag{1}
$$

A stronger geometric restriction gives a stronger necessary bound: if every allowed support detecting this holonomy has size at least \(s\), the same right side uses \(e^{-bs}\). An extensive background-independent scalar constant cancels in the difference, while the rest of the physical scalar normalization must stay.

## Exact massive response and obstruction to isotropic box supports

Work on the physical Wilson–Majorana lattice with antiperiodic temporal fermions, trivial spatial holonomies, and positive dimensionless bare mass \(m\). Denote its time period by \(L\). Take \(\Omega=i\sigma_3\) in the fundamental representation. Its adjoint eigenvalues are \(-1,-1,1\), so precisely two colors switch from antiperiodic to periodic time. All gauge plaquettes stay at identity. For a spatial lattice momentum \(\mathbf p\), set \(A=1+m+\sum_{j=1}^3(1-\cos p_j)\) and specify \(E(\mathbf p)>0\) by

$$
\cosh E(\mathbf p)=\frac{A^2+1+\sum_{j=1}^3\sin^2p_j}{2A}.
$$

The four-spinor determinant at temporal momentum \(k\) is \([2A(\cosh E-\cos k)]^2\) by the Euclidean Clifford relations. For boundary phase \(\phi\), factor the polynomial \(z^L-e^{i\phi}\) at \(e^{\pm E}\) to obtain

$$
\prod_{j=0}^{L-1}2\left[\cosh E-
\cos\frac{2\pi j+\phi}{L}\right]=2(\cosh LE-\cos\phi).
$$

The unchanged third color, Wilson plaquette weight and field-independent normalization cancel in the ratio. The fixed positive-mass branch of the Majorana square root is positive (the physical operator is accretive with real part at least \(m\), and the oriented Pfaffian is real and continuous from large mass). For the ratio of the complete zero-source densities at these two backgrounds this gives

$$
R(m)=\frac{\operatorname{Pf}(C D_W(m;\Omega))}
           {\operatorname{Pf}(C D_W(m;I))}
=\prod_{\mathbf p}\tanh^4\!\left(\frac{L E(\mathbf p)}2\right).
$$

Every factor is below one. The spatial zero momentum has \(E(0)=\log(1+m)\); hence

$$
-\log R(m)\ge4\log\frac{1+(1+m)^{-L}}{1-(1+m)^{-L}}
              \ge8(1+m)^{-L}.                                    \tag{2}
$$

Consider cubic tori with equal side \(L\), and the isotropic box exhaustion of PR 42 in which equal-length coordinate paths grow together, then all coordinate factors become full circles. Every proper box is a product of paths; its flat input is pure gauge. All its *scalar* folded values agree for the two flat backgrounds. The full torus is the first member that can distinguish them. If an intrinsic representation used only those boxes and the full torus, (1) would bound (2) by \(2\epsilon L^3 e^{-bL^4}\) on the fine lattice. This contradicts (2) for arbitrarily large even \(L\) at any fixed \(m>0\). Taking \(L=3L_c\) and measuring support in side-three cells replaces the volume exponent by \(L_c^4\) and preserves the contradiction. The argument also rules out any such exhaustion whose first holonomy-detecting box has size at least a fixed positive multiple of \(L_c^4\). It leaves anisotropic winding supports available. PR 42's proved first-derivative and resolvent statements do not impose this exponential-in-box-volume bound.

At \(m=0\), the two periodic colors have exactly eight zero modes at \(\mathbf p=k=0\). The Wilson term removes other corners. The unchanged denominator has no zero mode. At fixed finite periods \(R(m)=m^4 c_L(m)\), where \(c_L\) is analytic near zero and \(c_L(0)>0\), by the zero-spatial-momentum product above; every remaining factor has a nonzero limit. The unlifted zero-source scalar has no logarithm at this flat field. Its Berezin polynomial still contains saturated sources.

## A winding estimate for the actual lifted first block

Retain the 81-site original side-three forest average and \(L(U,m)=D_W(U,m)+Q^\dagger Q\). Use the real-compact contraction already proved for \(S=I-L/\lambda\): \(\|S\|\le q<1\) for \(|m|\le1/2592\), uniformly in volume. Give crossing fine links their coarse seam holonomy and all other links the identity. Thus a fine loop has precisely the coarse holonomy to its signed winding power, including the original temporal spin sign. Each term in a matrix product for \(S^n\) is a concatenation of elementary hops, identity factors, or the original pair of forest paths inside one cell. A factor changes the covering coarse cell coordinate by at most one. Consequently every closed path of \(n<L_\mu\) factors has zero \(\mu\)-winding. Its traced color transport is identical at \(\Omega\) and \(I\). This argument groups by paths only for exact finite-degree cancellation. For the tail, take the operator norm before any expansion into paths.

For the negative logarithm of the lifted Pfaffian the exact series uses \(\tfrac12\sum_{n\ge1}\operatorname{Tr}(S^n)/n\), up to a constant independent of the background. The trace contains exactly \(12\cdot81V_c\) spin/color/fine-site coordinates. The real accretivity makes the fixed-branch difference well defined. Thus

$$
|\log\operatorname{Pf}(C L(\Omega,m))-
  \log\operatorname{Pf}(C L(I,m))|
\le 972V_c\sum_{n\ge L_\mu}\frac{q^n}{n}
\le \frac{972}{1-q}\frac{V_c}{L_\mu}q^{L_\mu}.                 \tag{3}
$$

This verifies the form (1) for the actual lifted scalar contribution uniformly across the signed mass interval, including zero. The general blocked scalar additionally includes the compact fine gauge integral with its normalization, retained/source factors, and their connected response; (3) does not bound it. [Lifted contraction, equations (1)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

The accompanying integer/rational replay counts the six clamped plaquettes and compares the independent cyclic precision determinants with the Chebyshev product at finite periods, checking both boundary conditions and the four-power Majorana ratio in the zero-spatial-momentum sector.
