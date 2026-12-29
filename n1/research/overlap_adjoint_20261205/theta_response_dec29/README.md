# Two finite-volume probes of the vacuum angle in adjoint overlap Yang–Mills theory

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · A09, C14 and D11 applications · research only, no grading change. Human operator Li Botao. Derivations and code by OpenAI Codex (GPT-6), 29 December 2026. Scientific input [d2534b0da2e16e834ebe34199fc8acd5611aac2d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d2534b0da2e16e834ebe34199fc8acd5611aac2d). Task `305-theta-response-dec29`. Independent review pending. The separate [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) calculation by Renko6626 with Codex is used as input. Its files and ownership stay unchanged.

1. [Electric flux crossing](flux.md). A $2\pi$ angle shift exchanges two electric labels in each nonzero magnetic background. At a sufficiently small positive gluino mass, one specified pair per magnetic label has a unique simple crossing on a $2\pi$ interval. The proof provides a sufficient window and a signed slope bound. A separate flat-field calculation accounts for accidental zero modes.
2. [Vacuum response](vacuum.md). Two proposed vacuum laws agree in the leading shape at small mass. The second Fourier harmonic at fourth order discriminates them. A ratio of three positive probabilities at **one** reference mass extracts the coefficient combination exactly, without estimating the absolute partition function.

The first application needs a transfer theorem in external flux to infer energy degeneracy. The second needs actual reduced-sector weights and their volume dependence to identify vacuum dynamics. Neither estimate follows from the completion score. Both calculations keep the original untwisted vacuum as the physical target.

## Common input

Work on the [four-sign torus](../overlap_spin_regulator_dec25.md), with even periods, periodic $SU(2)$ links and antiperiodic gluino signs on every axis. A closed binary plaquette background $B$ is external. Write $d\mu_B$ for product probability Haar times the full product of [smooth convolution times Wilson weights](../gauge_weight.md) on $(-1)^{B_p} U_p$ at $\beta\ge0$. Use the [original Majorana orientation](../measure_and_chiral.md) and the full half-normalized overlap $D=(1+\Gamma\,\mathrm{sign}(H))/2$, where $\Gamma$ is the spin grading and $H$ the Hermitian Wilson kernel of mass one. Use $C=\mathrm{spinJ}^{-1}\Gamma$. For bare mass $m$ set $D_m=D+m(1-D)$ and $p_m=\mathrm{Pf}(CD_m)$.

The donor [Cliff.lean, lines 13–73](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L13-L73) supplies the Clifford and grading identities. [Overlap.lean, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64) defines `WilsonFrame.overlap` and proves `Safe.polar_square` and `Safe.polar_star` by the finite spectral theorem. The inherited plaquette collar gives $H^2\ge1/2$ in the [full operator audit](../../november_majorana_transfer_20261201/adjoint_full_operator_audit.md). Adjoint transport ignores the correcting central signs, and the four spin signs have trivial elementary plaquette commutator. Thus the sign is a self-adjoint involution and $2D-1$ is unitary.

Define $\nu=\operatorname{Tr}[\Gamma(1-D)]$ and insert $e^{i\theta\nu/4}$ into the **undivided** integral. This defines the angle convention, with no additional background counterterm. The [center index theorem](../nonabelian_center_index.md) and [four-sign transfer, section 2](../overlap_spin_regulator_dec25.md) are inputs. If $h$ is the parity of $b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}$ for the six binary periods, $\nu$ is $2h$ modulo four. The [spectral product, section 2](../spectral_mass.md) is

$$
p_m=m^{(d_++d_-)/2}\prod_u [u+(1-u)m^2].
$$

Here $d_\pm$ are the even complex chiral nullities, $\nu=d_+-d_-$ and each nonreal quartet gives one squared singular value $0<u<1$. The real eigenvalue one contributes unity. In particular $p_1=1$. For every nonzero monomial the mass power $j$ and the absolute half-index $n=|\nu|/2$ obey $j\ge n$ and $j\equiv n\equiv h$ modulo two.

**Reflection check.** Reflect direction $i$ on sites and links with reversed links inverted. This exchanges its directed shifts, leaves the others conjugate to themselves and moves the antiperiodic cut at most by a site sign. Spin conjugation by $\Gamma\gamma_i$ flips just $\gamma_i$ and the grading. The combined unitary therefore intertwines the two Wilson operators before multiplication by the grading, sends the Hermitian kernel to minus the reflected kernel and intertwines the two overlaps. The index changes sign. The spectral product fixes the Pfaffian without any sign ambiguity. Haar and the real central inversion-invariant weight are preserved. Reflected periods agree modulo two. The possible change of cochain representative is absorbed by link signs as in [the background argument](../../overlap_d11_nonexact_center_flux_20261226/anchors.md).

It follows that with $c_{j,n}=\int_{|\nu|=2n}[m^j]p_m\,d\mu_B$,

$$
Z_B(m,\theta)=\int e^{i\theta\nu/4}p_m\,d\mu_B
=\sum_{j,n} c_{j,n} m^j\cos(n\theta/2),\qquad
c_{j,n}\ge0,\quad \sum c_{j,n}=Z_B(1,0).
$$

This statement concerns the vacuum coefficient of the original source polynomial. Other coefficients retain the original Berezin rule, including saturation on zero vacua. The positivity statement does not apply to arbitrary insertions. No negative-mass probability, finite-volume supercharge or all-angle infinite-volume measure is assumed.

## Replay and data

Use Python 3 and SymPy. From this directory run

```sh
python3 -I -B check_theta.py
python3 -I -B theta.py input.json
```

The first command needs no data file. It reuses [the existing exact Wilson assembly](../../overlap_d11_nonexact_center_flux_20261226/check_flux.py) and exercises all 64 backgrounds, 28 unordered pairs, 256 momentum blocks, two 192-dimensional assemblies and all 35 nontrivial flat classes. The independent logarithm, skew-matrix and counting tests use symbolic or rational fixtures. The check also retains the cubic-zero counterexample to a stronger crossing claim. These are finite checks of the algebra and selected lattice fields. No interacting ensemble was sampled.

The second command accepts one of three JSON forms. For an executable example of the marked observable use the following **synthetic** input.

```json
{"mode":"marks","totals":[300000,300000,25000],"samples":1000000,"alpha":"1/20"}
```

The entries are totals for the three joint minimal-power events at absolute charges zero, one and two. Include all failures in `samples`. Omit `samples` for exact relative weights without a sampling interval. A zero unit-charge count produces a null point estimate.

For `"mode":"vacuum"` supply `"rows"` as triples `[j,n,c]` in the common formula above. Both signs are already included. For example `{"mode":"vacuum","rows":[[0,0,1],[2,2,4],[4,4,2]]}` gives a test ratio of $1/2$. Coefficients through degree four suffice for the Taylor readout. Add `"mass":"1/8"` only with a complete table for a finite-mass reading.

For `"mode":"flux"` supply `"magnetic":"001"` or another nonzero three-bit string and a `"twists"` object mapping **all eight** three-bit strings to row lists at the same bare parameters. Use complete tables with one common normalization for the stated bound. An empty list represents a genuinely empty integral. A missing measurement is not an empty sector. Output uses $x=\cos(\theta/2)$.

Use integers or quoted exact fractions. The script validates the parity and positivity constraints. Completeness, common normalization and the underlying gauge law are the caller's data assumptions. The functions `spectrum` and `minimal_mark` accept squared singular values once per nonreal quartet plus the two chiral nullities. Full ensemble data should retain exact index labels and control errors on very small nonzero modes. The script supplies no floating-point zero threshold.
