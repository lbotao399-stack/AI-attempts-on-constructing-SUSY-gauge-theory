# A measured pair down to zero mass, including the unit contact

[Main theorem](SeaMeasured/Result.lean) · [Centered estimate](SeaMeasured/Physical.lean) · [Proof](PROOF.md) · [Original sources](SOURCES.md) · [Reproduction](REPLAY.md)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap D01.2, supplemental finite-regulator result. Shaoyang Guo (guoshaoyang-pku), human operator. GPT-6.3 Astra, AI assistance. 31 December 2026.

The original measured paths admit a useful estimate at a mass **below** the assigned positive sea trajectory. The energy on the left costs $aP_N$, where $a$ is the counting mesh and $P_N$ is polynomial in the cutoff index at fixed physical data. This matches the squared counting norm on the right. Consequently even the absolute sharp two-slot sum costs $aP_N$. Its total mass variation through zero, with or without the change of partition function, costs $aP_N\exp(-\sqrt{x_N})$. The unit contraction of the original field word can be retained at the same rate.

These conclusions use the fitted hierarchy, local scalar estimates and signed traversal bounds specified in [Sources](SOURCES.md). The Lean theorems expose the analytic inputs. They do not construct this hierarchy.

## 1. Finite statement

Work on the original space of draws with probability measure $\mu$ before inserting the gauge weight $g$ and the Pfaffian $p_m$. The marginal on the links is product Haar. Use one link configuration, with its actual auxiliary variables, throughout the comparison. Write

$$
 d_m=g p_m,\quad Z_m=\int d_m\,d\mu,\quad
 \eta=e^{-\tau},\quad y=a^2\eta,\quad t=y/2,\quad
 K_m=(1-D)D_m^{-1}\quad(m>0).
$$

Take $\tau,K\ge0$, $y\le1$, and the [original vacuum budget](../overlap_adjoint_20261205/SharpResonance/positive.md)

$$
 Z_y\le (1+K(\eta^2+w)) Z_0,\qquad w\le\eta^2.                \tag{1}
$$

The finite recorded family $f_i$ may depend on the draw. Require [Price](SeaMeasured/Price.lean), i.e. integrability and the estimates

$$
 \int d_t\,\|f_iK_t\|^2\,d\mu\le a T_i Z_t,\qquad
 \sum_i T_i\le P,\qquad 0\le D_*\le P.                        \tag{2}
$$

Here $D_*$ denotes a right-row budget only. At each **distinct** height $c$, with the full spectral projection $E_c$, choose

$$
 f_c=\sum_i\alpha_{ci} f_i,\qquad
 \sum_i|\alpha_{ci}|^2\le1,\qquad
 \sum_c\|E_c k_c^*\|^2\le aD_*.
$$

One right row with squared norm at most $aD_*$ works by orthogonality. The rows at a given height stay fixed along the chosen finite increasing mass list in $[0,t]$. The lists may differ in length, omit endpoints or contain repetitions. Coefficients, rows and lists may all depend on the draw. The right source is the charge partner of $k_c$. In the orientation of [the native slice](../overlap_d01_all_record_pairs_20261231/SeaLocal/Piece.lean) set

$$
 A_c(m)=-d_m f_c E_c K_m k_c^*,\qquad
 C_c=\langle E_cf_c^*,E_ck_c^*\rangle,\qquad
 B_c(m)=(1-m) A_c(m)+b_c d_m C_c.
$$

Allow any fixed $|b_c|\le1$ at each height and draw. At zero use the undivided polynomials. The choice $b_c=-1$ is exactly the gauge-weighted two-letter field word, with the first argument projected. The choice $b_c=0$ is the physically scaled centered coefficient. See [read_actual](SeaMeasured/Total.lean). For any path $J_c$ let $\widehat J_c=(Z_0/Z_m)J_c$ and let $\ell_c$ be its sum of absolute successive differences along the chosen list.

The following suprema have nonnegative integrable majorants. The right column bounds the integral of such a majorant divided by the indicated partition function. All suprema are **inside** the domination on the space of draws.

| Quantity optimized over the choices above | Bound |
|---|---|
| $\sum_c |A_c(m_c)|$, one arbitrary mass per height | $aP$ in units of $Z_t$ |
| $\max(\sum_c \ell_c(A_c),\sum_c \ell_c(\widehat A_c))$ | $(2+10K)aP\eta$ in units of $Z_0$ |
| $\sum_c \max(\ell_c(B_c),\ell_c(\widehat B_c))$ | $(3+16K)aP\eta$ in units of $Z_0$ |

The third row also requires $a\le1$ and $\sum_i\|f_i\|^2\le aP$ pointwise. Its maximum can be taken separately at **each** height. No measurability of an optimizing rule is assumed. A fixed cut or mask of modulus at most one can be applied on each draw. A mass-dependent row, event or mask would incur its own variation.

## 2. How the input is obtained

* [stencil](SeaMeasured/Local.lean) keeps the positive mass degree in the local two-label scalar. It converts a radius bound $3P_Na^2$ after extracting the pure mass scalar to (2).
* [torus](SeaMeasured/Torus.lean) applies a signed Gram bound to the original path rows. It uses the half-probe vacuum increment on the close pairs and the traversal gain on the distant pairs. Its near count is polynomial for the shortened separation proved in [Sources §3](SOURCES.md).
* [combine](SeaMeasured/Widths.lean) assembles these paid rows. Arbitrary bounded multipliers can act on the resulting estimates for squares. The cancellation in the path argument is applied to the signed integral first.

The estimate concerns two ordinary slots and the empty exterior reading. Independent sharp products with additional slots require new integrability estimates. No rate for a change of physical trajectory, uniform bound as the observing volume increases, score change or unconditional continuum assertion is included.
