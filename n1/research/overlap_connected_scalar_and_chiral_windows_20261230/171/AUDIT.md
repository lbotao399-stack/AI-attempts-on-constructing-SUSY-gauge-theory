# Source review and conditions for a physical application

All bold source names refer to [SOURCES.tsv](SOURCES.tsv). Public files are read at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. This review concerns the implication from the cited analytic statements, with the hypotheses of those statements retained.

## Selection, observable and denominator

**Common** 48–96, **Limits** 54–111 and **Symmetry** 175–177, 446–459 fix the order of selection. Use the massless SU(2) adjoint half-overlap with periodic links, all four spin axes antiperiodic, the original collar and orientation, zero angle and trivial imposed center. Keep all saturated contributions. The increasing schedule uses the original bare end at each retained regulator pair. The numerical fit stays fixed during source differentiation. The cutoff limits at the retained periods share one sequence. The selected period limits and the zero-energy choice refer to the same A state. That state can still be a mixture.

**Limits** 289–324 permits $\ell=3^h/2$ with faces on the common link planes, fixed support margins and separated groups. Choose $\ell$ large enough for those conditions. Place the centers at identical relative spatial coordinates and choose positive distinct time cells with fixed gaps, so even a repeated spatial offset causes no collision. Every fixed tuple fits with the prescribed lifts on a tail. The shell count below uses the periodic distance for all centered representatives, including at a seam. The ordered limit of the moments is only used on a fixed finite subset.

Use the label of **Application** 164–182. **Products** 62–136, 158–203 fixes its unscaled two-spinor reading $a_r^{-3}h_r^2$, inverse columns and $a_T^4$ density. **Anomaly** 55–90, 188–218 and **Charge** 127–139 allow mixing of the two bilinears, both charged two modulo four. The full moment of odd length vanishes at admissible regulators. This includes the one-point subtraction of **Symmetry** 58–69. A correlation with a reflected conjugate has a different sector formula. Use the same chirality throughout.

**Products** 596–655 gives sublist consistency and exact products of the single fields on the disjoint supports. **Translations** 176–227, 242–272 gives the finite logarithm and shows why averaging the diagonal subtraction changes none of the higher connected coefficients here. **Products** 255–280 explicitly keeps separate placements of the extracted scalars. No translation equality for those scalars at the finest mesh is used.

Normalize the full generating polynomial with the one integrated empty coefficient, as in **Common** (3) and **Reflection** 588–610, 652–674. Write $W=\sum_s(W_s-W_s^{\rm loc})$ for the deterministic marked scalar, beginning from the physical microscopic start. **Local** 362–386 gives the exact splitting
$$
 \chi f=f(1)+\chi(f-f(1))-(1-\chi)f(1).
$$
Keep its last term in the exceptional packing. The integrated terminal remainder retains the packing, masks, regular increments and terminal pairing with their original normalization. Equivalently define it by $\mathcal R=e^{-W}A$ after integration. This uses no inverse at an individual gauge configuration. The entries of `Split` in [Extraction](../XuGap/Sprint171Extraction.lean#L65) are the two root-free factors, the root coefficient of $\mathcal R$ and the root coefficient of $W$. The identification with the microscopic source construction is analytic. Lean proves the consequence for these coefficients without assuming the connected subtraction identity.

## Scalar shells

This is a check of the input to [Charges](../XuGap/Sprint171Window.lean#L12). For the $k$ separated labels of weight three, **Products** (2) gives $w_I=4-k$. The Taylor subtraction of **Products** 517–546, 619–655 vanishes at order four by disjoint support and is absent at order six by negative weight. Put $m_s=a_0/a_s$ and $r_s=m_s^{1/20}$. Let $a_{su}(x)$ sum over integration roots the nonnegative costs at level $s$ and cover number $u$ of the marked scalar at placement $x$. **Connected** 45–78 requires grouping on the assigned data before applying the weighted absolute estimate. The same recorded support contains the projected anchor and the parents of the test arguments.

1. For one tuple, **Products** 296–326, 503–513 bounds the cover-weighted per-root cost by $C m_s^{-k+1/20}$, using $\epsilon=1/20$. The number of labels and profile norm bounds are unchanged under each translation. This uses the operator cost before estimating on a particular compact box. In particular the compact-box constant of **Products** (9) is not treated as uniform in the box.
2. Every contributing recorded support reaches the fixed root profile and a descendant argument in each other group. **Columns** 398–411 and **Products** 555–563, 657–696 bound its diameter by $C(1+u)b_sa_s\le C'(1+u)m_s^{-19/20}$. Counting a lifted box around the single root profile before projection to the torus bounds the number of possible integration roots by $C a_s^{-4}(1+u)^4$. Removing the cover weight costs $e^{-2u}$. Since $m_s^{4-k}\le1$, this gives $a_{su}(x)\le A r_s(1+u)^4 e^{-2u}$.
3. Time separation implies $r_s^{19}\le D_0(1+u)$ on a nonzero shell entry. The same diameter bound and the fixed profile radii restrict each centered spatial coordinate to an interval of at most $L(1+u)$ integers. Here $L\ge1$ is a fixed counting constant. Rank the coordinates separately and pad with zeroes through coordinate 15. This supplies the injection in `ShellData.spatial` even when $D=9$. A bounded number of early levels is covered by enlarging the constants.
4. Thus the whole cost at $(s,u)$ is bounded by
$$
 L^{15} A D_0\,r_s^{-18}(1+u)^{20} e^{-2u}
 \le L^{15} A D_0\,20^{20} q^s e^{-u/2},\qquad q=3^{-9/10}.
$$
Indeed $m_s\ge3^s$ and $1+u\le20 e^{u/20}$. The latter even leaves extra cover decay. The triangle inequality gives `ShellData.decompose` for the grouped scalar. [ScalarShell](../XuGap/Sprint110ScalarShell.lean) and [Terminal](../XuGap/Sprint110Terminal.lean#L27) sum these bounds. This proves (5) of the [proof](PROOF.md) subject to the cited input estimates. It never bounds the integrated logarithm by a cost on the deterministic scalar.

## The same square and margin

**Symmetry** 109–131 and **Sectors** 41–49, 96–121, 128–154, 426–478 use $e=0$. The Ward identity and the mixed anticommutator kill the derivative in each chiral argument, since the barred charge kills the other chiral arguments. The separated configuration space is connected. The weak translation limit to the invariant projection, applied successively, then evaluates the constant as the integral of the product of the sector values. **Operators** 435–445 permits smearing with the unit-integral profiles. This gives the two moment limits in `Selected`. For the physical interpretation $v$ is a bounded measurable sector value. **Descent** 146–167 supplies the stronger almost-everywhere square, through the ring identity and the energy remainder. The sign symmetry does not determine the square by itself.

**Square** 27–77 proves the almost-everywhere identity via the central test $\overline{v^2-\xi}$ under its stated hypotheses. **Ward** 85–133 combines it with the original shared marked and vacuum history, the common comparison and Ward inputs. If $h$ is the conclusion of `XuGap.NativeGWActualWardSector947.actual_shared_history_Ward_sector`, its projection `h.2.2` has precisely the conjuncts consumed by [shared_margin](../XuGap/Sprint171Margin.lean#L40), with
$$
 r=\frac{\mathrm{S.lowerMargin}}
 {\mathrm{vacuumCeiling}(C_v,S.x,n_{\rm src})\,
   \sum_a d^8 f_{\rm mass}(a)g_{\rm mass}(a)} .
$$
Positivity of this quotient uses the positive numerator margin and vacuum ceiling in **Ward** 58–70 and the positive sum in `h.2.1`. Here $d$ is the fixed auxiliary side, distinct from $d_i$. The direct theorem [escapes](../XuGap/Sprint171Margin.lean#L16) needs only the square and $\xi\ne0$ beyond the selected tables and shell data. **Application** 144–189, 344–353 gives the corresponding analytic comparison on the selected A sequence. The auxiliary P construction uses the same numerical A bare data and its own integrated denominator. The comparison retains both factors of $d^4$.

The use of the Ward conclusion here is a source-level match. The new files neither import nor replay the full physical chain. **SquareLink** 148, 162–180 also distinguishes a positive-measure witness from the almost-everywhere square needed here. Substituting one good fiber for that square would invalidate the moment computation.

## What was already available

* **Proof110** 72–109 and **Terminal** 54–74 exhibit some finite window for each budget with normalized labels. **Window127** 61–84 gives the constants and correct fixed-box interpretation in English. Here the actual two-factor inversion, unscaled limiting coefficients, centered box counts, joint bounds and finite perturbation calculation are checked in Lean. The reference-inverse calculation uses a different derivation from the partition expansion in **Window127**. Its unrestricted equality example and the translation-invariant priority construction are given in English.
* **Example127** 1–67 distinguishes the second moment from the sector square and gives a Gaussian sign test of period rates. The formal counterexample here is a separate, inhomogeneous two-point model with zero shell fees. The second example in the proof preserves translations and time reflection positivity. It makes no assertion about reflection positivity for the spatial axes.
* **Packet** 21–60, **NativeRows**, **Registration**, **Orientation** and **SignedWord** concern physical and native reads, paths and jets. The native row identity is linear in the two generated family reads. It supplies no spatial sum of fourth or sixth derivatives of an integrated source logarithm. **Offset** 5–12, **FittedScalar** 14–44 and **FittedPartition** 15–40 address a field-independent scalar, including cancellation of a common $e^{-u_s}$ in a ratio. This cancellation leaves the marked coefficients of $W$ to be treated separately.
* **Catalog** 7086–7101, 7165–7182, 7222–7238 permits compact-dependent constants and period-dependent cutoff onsets. The result here tests an additional uniform bound on a growing family of relative placements. It is compatible with those compact estimates and with clustering in an individual pure sector.

**Residual physical work.** **Score** 74, 81, 84–88, 96, 110 and **Fitted**, **History** leave the actual all-scale tuned stationary trajectory, grouped interacting source estimates and normalization, simultaneous physical sector and field identifications, Ring and Ward inputs and shared positive A/P comparison to be supplied. The current formal results assume the corresponding tables, shell data and square. They neither establish physical nonvanishing unconditionally nor prove a mass gap. No score change follows.
