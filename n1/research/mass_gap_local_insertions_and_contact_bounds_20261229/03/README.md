# U04 · Private-link estimates for signed microscopic words

**Result.** At fixed selected period and observing level, take the actual undivided centered microscopic word of any fixed length on the four-antiperiodic-axis trajectory. Write $m_I$ for its absolute mass in original vacuum units, $B=\sqrt{\beta}$ and $y=x_N$. For any fixed $D>0$, set $A=m_I+y^{-D}$. Each unscaled private projection radius $r$ of the original negative-face frame obeys

$$
 \nu_I\{Br\le s\}\le C_D A s^2,\qquad
 \int_{\{0<Br\le s\}}(Br)^{-1}\,d\nu_I\le C_D A s .
$$

The same estimates hold for the joint rank defect defined in the [proof](PROOF.md). The contribution of the unsmoothed frame derivative on any measurable event $E$ is bounded by $C_D B\sqrt{A\nu_I(E)}$. The leading mass is the mass of this word, even for a signed coefficient. The bound retains every zero-mode rank and permits coincidences.

The proof gives two routes to the required derivative estimates. The short route uses two Haar integrations by parts and the positive paired factors. It yields a quantitative first-order Sobolev bound and a quadratic tube with the original $y^{|I|\varepsilon}$ envelope. The stronger route uses one-sided interpolation on each true link and preserves the actual mass up to an arbitrarily small inverse power of $y$. Its remainder uses cancellation at the **near end** of the sampling interval. Section 7 also proves a local $y^{-1/2} S_y$ gain for the repeated-color scalar contraction with fixed spectator sites, including a version with one inverse-frame weight.

**Scope.** This is a source-level deduction under the pinned physical inputs. The derivative insertion, collar split, interpolation estimates, identification with the original link and exterior integration are given in English. The Lean results prove the analytic parts listed below. In particular the SU(2) slice is a concrete normalized unit-quaternion Haar group. The exported theorems do not instantiate the original lattice Majorana polynomial in Lean. An arbitrary family of smooth densities has no uniform derivative bound from compactness alone.

| Source under `XuGap/` | Checked content |
|---|---|
| [Sprint03Haar](../XuGap/Sprint03Haar.lean), [Sprint03Fisher](../XuGap/Sprint03Fisher.lean) | Differentiation of invariant finite integrals, two integrations by parts, weighted energy and paired first derivative |
| [Sprint03Normal](../XuGap/Sprint03Normal.lean), [Sprint03Tube](../XuGap/Sprint03Tube.lean) | Ordered normal rotations, exact double divergence, quadratic tube |
| [Sprint03Inverse](../XuGap/Sprint03Inverse.lean) | Dyadic integrability, truncation and global first moment |
| [Sprint03Kato](../XuGap/Sprint03Kato.lean), [Sprint03Signed](../XuGap/Sprint03Signed.lean), [Sprint03RawScore](../XuGap/Sprint03RawScore.lean) | Smooth absolute values at zeros, integrated mixed defects, signed tube and signed score bounds |
| [Sprint03Quaternion](../XuGap/Sprint03Quaternion.lean), [Sprint03Private](../XuGap/Sprint03Private.lean) | Actual S³ rotations by two-sided quaternion multiplication, probability Haar, `Link.private_tube` and `Link.private_inverse` |
| [Sprint03Marked](../XuGap/Sprint03Marked.lean), [Sprint03Stencil](../XuGap/Sprint03Stencil.lean) | Joint events, transition layer, one-sided moment weights, exact kernel cancellation and sign domination |

The [source table](SOURCES.tsv) gives the public references. All twelve modules are included in the [joint replay](../REPLAY.md).

**Limits.** There is no cutoff-independent bound on $m_I$ claimed beyond the cited JV estimate. There is no uniformity in the word count, retained level or period, no differentiation of output-bearing conditional histories, and no signed cancellation of the complete gauge equation against two physical bilinears. The fixed-word estimate does not resolve the U04 raw supplier or change any score.
