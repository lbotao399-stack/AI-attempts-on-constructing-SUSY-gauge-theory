# From corrected SU(2) gauge support to ordered Majorana coefficients

This standalone supplier for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) proves two finite-lattice steps in Lean 4.32 against the assembled November YM modules. The earlier `actual_pf_client` took an adjoint plaquette bound and port-basis rows as inputs. Here **the bound follows from the original corrected Haar weight, and the rows are obtained from the physical Pauli basis**. The resulting fixed-row coefficients are integrable with the same gauge weight on both sides.

[Replay, exact inputs and review](RUN.md) · [Source hashes](pins.json) · [Compiler and test output](replay.txt)

## Entry points

All declarations below are in `Actual1655.Transport`. Import `Coefficients` for the entire chain. The setting is periodic fine SU(2) links on four equal positive sides of length $N$, with the original four antiperiodic fermion cuts. The physical specialization takes $N=2n$. The single Majorana integral has the increasing site, spin, color orientation and exponent $\lambda^T C D_m\lambda/2$. Set $b=0$ for the physical untwisted prescription. External face signs can be retained throughout.

| Declaration | Inputs and result |
|---|---|
| [`gauge_closed_support`, `gauge_neighborhood_iff`](Collar.lean) | The closed support is the closure of the strict witness domain. It is exactly the set whose every open neighborhood has positive unnormalized pure gauge mass. |
| [`corrected_cap`](Support.lean) | The corrected fundamental bound $1/120$ on every oriented face implies the original `PlaqBound matter U (1/60)`. |
| [`support_cap`, `support_safe`, `support_band`](Support.lean) | For a symmetric face table the preceding premise follows on the full closed support. Both Wilson kernels satisfy $H^2\ge I/2$ and $\lVert H\rVert\le 13$. |
| [`axes_matter`, `axes_charge`, `axes_volume`](Gate.lean) | The actual transformed matter is a single copy of the real Pauli adjoint. The full charge transforms by bilinear congruence. Both field and ordered row determinants are $+1$. |
| [`axes_top`](Gate.lean), [`support_pf`, `support_skew`](Support.lean) | At fixed field and complex mass, the undivided top coefficient agrees for every ordered row list. This includes the empty list, singular matrices and both source orders. The real-basis mass matrix is skew. |
| [`support_client`, `support_tests`](Support.lean) | At equal even side, get the actual `LaplaceInput`, the ordered real-basis top as a polynomial of port rows, and vacuum sign $+1$ at mass one. With $12N^4=2d+k$ for $k$ rows, every raw saturation and physical mass test agrees. |
| [`integral_law`](Integral.lean), [`coefficient_integrals`, `integrated_polynomial`, `integrated_first`](Coefficients.lean) | With one fixed face table and fixed rows, the two gauge-weighted top functions and each pair of tested coefficients are integrable and have equal integrals. The finite sum commutes with integration. |

Here `e : Site N ≃ Fin (N.val^4)` is any common site numbering, with `Actual1655.Physical.numbering N` available. Flat coordinate $12e(x)+3s+c$ is paired with $(x,s,0,c)$ in the original frame. The singleton color-replica index is retained. There is no restriction to a projected or doubled spinor space. The degree constraint is needed for coefficient extraction and allows even $k\le 12N^4$. The top and its fixed-mass integral permit arbitrary row lists, including odd or repeated rows.

## Gauge support and sign

The anchors are [gauge_weight.md lines 13–96](../../overlap_adjoint_20261205/gauge_weight.md), [the four-cut prescription lines 20–62](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md) and [D11 anchors lines 4–24](../../overlap_d11_nonexact_center_flux_20261226/anchors.md), at the main basis in [RUN.md](RUN.md).

For $G_p=(-1)^{b_p}U_p$, the density is the product over sites and $i<j$ of

$$
 W_\beta(G_p)=e^{(\beta/2)\operatorname{ReTr}G_p}
 \int f(V) f(G_p^{-1}V)\,dV,\qquad
 f(V)=\begin{cases}e^{-1/t(V)}&t(V)>0,\\0&t(V)\le0,\end{cases}
 \quad t(V)=1-240^2(2-\operatorname{ReTr}V).
$$

The ordinary fundamental trace is real. Both the convolution and the link product use probability Haar. No normalization divides the density. The source uses $\beta\ge0$, and the finite support arguments extend to any real $\beta$. A face witness is a single $V$ for which both distances from identity are strictly below $1/240$. `fund_norm_sq` derives the exact squared operator distance from the trace. Positivity of a continuous integrand near a witness and vanishing in its absence identify the nonzero set. Triangle inequality, reversal and closure yield the necessary $1/120$ bound. There is no converse asserted for this cap.

[TensorBound.lean](TensorBound.lean) uses the L² operator norm and the isometric embedding $Q$ with columns $e_{00},(e_{01}+e_{10})/\sqrt2,e_{11}$. In the port's precise normalization, $Q^\dagger(A\otimes A)Q=\mathrm{each}(A)$. Compress the two terms of

$$
 A\otimes A-I=(A\otimes I)(I\otimes(A-I))+(A-I)\otimes I.
$$

Exchange of tensor factors leaves the compressed last term unchanged. The first unitary and the isometry have norm one. The bound survives the singleton replica. Applying `central_matter` to the **corrected** lift now gives the cap for the uncorrected adjoint transport. The sign remains in $W_\beta$. The gap proof applies to every such background without a global small-link assumption.

## Basis, charge and sign of the Berezin integral

[Pauli.lean](Pauli.lean) uses $t_j=-i\sigma_j/2$ in $x,y,z$ order with $-2\operatorname{Tr}(t_i t_j)=\delta_{ij}$. The real rotation is defined directly by $R(g)_{ij}=-2\operatorname{Tr}(t_i g t_j g^\dagger)$. In Lean `B` is the color basis matrix, distinct from the face table `b`. Write $q=1/\sqrt2$ and let $P$ be the port's color pairing.

$$
 B=\begin{pmatrix}iq&q&0\\0&0&-i\\-iq&q&0\end{pmatrix},
 \qquad P=\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix}.
$$

`B_col` derives the columns from the symmetric coordinates of $\sqrt2\, t_j(i\sigma_2)$. The proof checks $B^\dagger B=I$, $B^T P B=I$, $\det B=-1$, $R=B^\dagger\mathrm{each}(g)B$, reality, orthogonality and $\det R=1$. Thus $T=I_{\rm site}\otimes I_4\otimes(I_1\otimes B)$ sends real-adjoint component columns to port columns. Four spin copies cancel the color sign at each site. This cancellation is distinct from the charge Pfaffian $(-1)^{N^4}=+1$ at even side, as fixed by [measure_and_chiral.md lines 136–149](../../overlap_adjoint_20261205/measure_and_chiral.md).

[Rotate.lean](Rotate.lean) intertwines the original signed shifts, Wilson kernel, spectral sign on the safe band, then $D=(1+\mathrm{chir}\,\mathrm{polarity}(H))/2$. [FieldBasis.lean](FieldBasis.lean) proves

$$
 C_r=T^T C_p T,\quad M_r=T^T M_p T,\quad
 M=C\big(mI+(1-m)D\big),\qquad C_r=-I_{\rm site}\otimes((\mathrm{spinJ}\,\mathrm{grading})\otimes I_{\rm slot}).
$$

Because $\mathrm{spinJ}^{-1}=-\mathrm{spinJ}$, this has the original charge convention. A physical covector $r^T$ enters the port as $r^T T^\dagger$. Its column of coefficients is `portRow axes r`. The transformation back to physical coefficients is $W=T^T$ in flat order. Complex test data are never conjugated. [FockTransport.lean](FockTransport.lean) proves the top transformation law for arbitrary $W$, including singular $W$, with factor $\det W$. It uses the original `pair_cov`, `quant_create`, `quant_grade` and `volume`. The present $W$ has determinant one. `left=true` puts odd sources first, with $(-1)^{k(k-1)/2}$ relative to direct field order.

## What is integrated

Let $a_j(U)$ denote the coefficient tested by `saturation p (unitAt j)`, with $p$ the port expansion of the transported rows. The raw pencil is $A+tC$, where $A=CD$. The mass pencil is $(1-m)A+mC$. At degree $d$, with $d\mu_b$ the preceding unnormalized gauge density times product Haar, the integrated real-basis numerator is

$$
 \mathcal I(m)=\sum_{j=0}^{d}\left(\int a_j(U)\,d\mu_b(U)\right)m^j(1-m)^{d-j},
 \qquad [m]\mathcal I=\int a_1\,d\mu_b-d\int a_0\,d\mu_b.
$$

There is no additional binomial factor. `mass p (unitAt 1)` retains the second term. [Extract.lean](Extract.lean) recovers continuity of the coefficient vector from continuity at each fixed mass using an injective linear map from a finite-dimensional space to the product of point evaluations. The Wilson sign series is controlled on the closed support by `Safe.good` and `continuousOn_rsEval`. Continuous-on-support data times the density are integrable on compact link space, including where the density vanishes. This proves integrability before any use of equality of Bochner integrals.

## Boundaries and next interface

* `SymmetricFaces` means orientation symmetry only. A physical external flux probe also needs a closed binary two-cochain and specified six periods. The four flat link holonomies are distinct data. `gauge_support_disjoint` rules out one common link field if two corrected face signs disagree on an off-diagonal face. Even cohomologous representatives can be disjoint in these coordinates. Change of link variables also pulls back spectators. No equality or inequality between inequivalent flux partition functions is inferred.
* Empty support gives zero on both sides. Pure gauge positivity is proved given a witness field, and unconditionally at $b=0$. This packet neither constructs witnesses in all sectors nor proves a nonzero fermionic denominator. All identities are undivided. The same weight and same table appear on each side. No replacement of an odd-sector leading coefficient by a vacuum constant or a positive-mass normalization is permitted.
* `axes_top` can be applied pointwise to a chosen list. The integral theorems use fixed rows independent of the links. The coefficient theorems hold rows fixed as mass varies. Equation insertions, powers of physical spacing, the contact exponential and their joint mass differentiation in [D11 sources lines 176–221](../../overlap_d11_nonexact_center_flux_20261226/sources.md) remain a separate interface. Variable spectator integrability, index-sector selection, normalized comparisons, low-list bounds, pressure, and uniform cutoff and volume estimates remain outside these proofs.
* No conclusion about the continuum, supersymmetry, mass gap, completion of D11/A09 or all of the maintainer's port follows.
