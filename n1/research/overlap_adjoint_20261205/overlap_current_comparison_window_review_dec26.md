# Scientific review of the quadratic comparison on an increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11,
E12.2, E13.2, D06.2 and D08. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI
Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer.

**ACCEPT [Window §§1–5](overlap_current_comparison_window_dec26.md)**
at blob **30e69f27b1122fcdf20d753172373db4d7d575d8** under
its named hypotheses. I take (2) from
[Pairs (5)](overlap_current_comparison_pairs_dec26.md)
**afee01fdb6a2ebaca66c442a0aa0c946d896894d** at
**a0c5021203b0ff7b4a1dae1bb5f08d094ec23405**, with
[its review](overlap_current_comparison_pairs_review_dec26.md)
**1693cfc35f5f76e2fc52b53ed2c2184bb3150ee8**.
I verified all 15 local pins of Window against this commit and
main **232d38767ed2b5d65f395c4dae0afffce25257f7**, and the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
The analytic transfer estimates are inputs.

1. For $s_1=q-K$, Pairs (5) gives $M_{s_1,q}=L^K$
   in the plateau. Descending below $s_1$ costs a convergent
   geometric sum since the subsequent ratios are at least three.
   The two singleton arrays and the joint array are all included.
   The step through $s_1$ itself belongs to Window.
   The physical start stays at $N$. The regular start at $t$
   changes only the marked calculation.

2. In November (13.7) the noise on the non-tree links is
   additive to first order. With the real Gaussian of
   [Gaussian §2](overlap_spin_gaussian_dec25.md)
   **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**,
   its covariance in the fine normalized chart is
   $C/(\beta_{l+1}t_{l+1}^2)$. Discarding this term in a
   bound on a single end would lose the stated rate.
   After subtraction of both linear parts the chart remainder
   contains two unscaled small factors. At first derivative
   one is a variation, and higher normalized variations of a
   single logarithm already have two factors. Dividing once
   by $t_{l+1}$ leaves the required gain, including moments.
   When $C$ varies, use its smooth germ with all read rows
   retained. Lemma 10.6 gives the positive derivative factor.
   At identity the error in the marginal is the restriction
   of $A^{-1}(AC-1)$ in Phase (3). Cutting either Gram factor
   costs an exponential tail by the gap and the two row sums.
   The relative coupling error $Kp_q/x_q$ fits the step error.

3. At fixed output the root-zero change of tree preserves
   the curl and the minimizing predictor. Its Jacobian cancels.
   Thus the full conditional means can be subtracted in the
   covariance over tags before comparing short windows.
   Keep the complementary term on each change of indicator.
   The forced cost and the independent unmarked weight increase
   apply also to a scalar. Disjoint windows lose a joining row
   or a long input, paid by the spare exponential in Phase (4).
   For composition use a fixed tree on the common folded cut.
   The two eliminations in
   [Eliminations (2)–(4)](overlap_window_step_dec25.md)
   **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**
   give the transverse fine covariance or the sum of the lifted
   coarse covariance and the independent fixed-output covariance.
   The curl kills the residual gradient before removal of the cut.

4. I checked the projections in
   [Spin history (1)–(7)](overlap_schedule_bands_dec26.md)
   **74bd292239c35addb62e0774ca61a0914f78a452** and
   [Phase (1)–(5)](overlap_current_phase_dec25.md)
   **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
   The alias grouping uses the actual finer filters on both
   sides. At $t$ the graph matrix $M$ of Window §4 gives
   $PM(1-P)=M-P$ since $PM=M$ and $MP=P$.
   The projected anticommutator is zero. The local contraction
   in Phase (2) uses the rectangular matrix there, and the
   two open ends supply the remaining coarse contraction.
   The plus rotation is retained. Moving the second odd
   variable through the first spin slot gives the field-order
   minus once. For two ordered even pairs the two cross
   pairings have signs minus and plus in Wick order.
   A self-contraction of one vertex extracts a scalar on its
   carried labels, including a joint scalar on an already
   merged vertex. The product of two separate means cancels.

5. At either lowest weight, only the constant profile block
   enters the inverse. By Theorem 8.1 the affine potential
   gives $L^{-2}$ on curls. On constant spin tests the principal
   end gives $L^{-2}\sqrt L=L^{-3/2}$. In
   [Columns (4)–(7)](overlap_schedule_columns_dec26.md)
   **0af3494e8e99bbc22130965f8848da43fbe0af50**
   the average over children and the site factor are distinct.
   The ordered inverse product gives
   $\varepsilon^{4-w}(t_t/t_q)^n(h_t/h_q)^k$ at leading order.
   Multiplication by $\widehat S_q^n h_q^k t_t^{-n}h_t^{-k}$
   yields (5) throughout a weight ramp. Estimate the inverse
   error on the normalized stencil, where the clover cost
   cancels $t_t^{-1}$. The common factor $\beta_q^{-1}$ on
   the two curls cancels the two square roots. The inverse
   color metric supplies four. The physical bare coupling
   in Insertions (1) is unchanged.

6. In [Integration (3)–(4)](overlap_schedule_step_dec26.md)
   **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**
   the moment constant, polynomial degree, adjacent rates,
   ramp weights and recovery bounds are fixed before delay.
   At most two blocks traverse each of $3K$ steps.
   The logarithm of the accumulated loss is bounded by
   $CK(1+\log\log x_q)^3$, smaller than any positive multiple
   of $\log x_q$ eventually. The exponent in the guard gain
   is at least a fixed positive multiple of
   $(\log x_q)^2/(1+\log\log x_q)^{1/10}$ after delay.
   At $s_1$ only the short coefficients need recovery by
   Phase (5), using the formal slots and the independent
   non-tree variations. This costs one scale polynomial on
   (2), with the accumulated loss confined to the error.
   On a shell of radius $r$ the two remainders have the
   respective bounds $C'_j r^5(1+rR)^{-6}$ and
   $C'_j r^4(1+rR)^{-5}$ at distance $R$.
   Summing gives the extra inverse power in both cases.
   Since $4n+3k=2w$, the site factors leave exactly the
   two volume elements and the separated error $p_q\varepsilon$.

I used **git rev-parse**, **git hash-object**, **rg**, **sed**
and **python3 -I -B**. Independent rational checks via stdin
covered 64 Gaussian block eliminations, 48 rectangular graph
transfers, 6,720 ordered odd pairs, 34,560 four-letter tests
and 288 normalization paths. In all 64 examples the restricted
inverse differed from the inverse of the restriction.
[Phase checks](check_overlap_current_phase_dec25.py) passed
5 tests, [Schedule checks](check_overlap_schedule_dec26.py)
passed 13, and the [Short distance checks](check_overlap_short_distance_dec25.py)
returned PASS. These are finite tests only.

This acceptance concerns Window (1) for two separated,
equal-weight tests in the stated moving interval, on the
massless four-axis antiperiodic trajectory. It supplies
no fixed-distance Gaussian limit, determination of the
physical charge normalization, coincidence theorem, grade,
formal verification or gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
