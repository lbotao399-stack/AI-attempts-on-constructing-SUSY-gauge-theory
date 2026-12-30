# Connected scalar tails and chiral windows in the adjoint overlap construction

At one fixed fit and with the original vacuum divisor, the connected logarithm changes by the extracted scalar itself. On the stated step and support estimates, the cost of deleting its ultraviolet tail is at most
$$
C_B r^2\frac{(2/L)^t}{1-2/L}.
$$
The integrated terminal factor behaves differently. For the same mixed four-antiperiodic selection, suppose the sector square has the common value $\xi$. The sums of absolute values on a fixed rooted box have leading terms $2|\xi|^2(2R+1)^9$ and $16|\xi|^3(2R+1)^{15}$ at orders four and six. Each error is bounded by its scalar shell constant plus an arbitrarily small allowance on the ordered tails. Thus $\xi\ne0$ rules out a period-independent rooted absolute bound at either order.

## Proofs and scope

- [Scalar deletion, signed recursion and spatial summation](170/README.md)
- [Fixed-window lower bounds and the order of limits](171/README.md)
- [The original tail estimate, jet algebra and clover units](103/README.md)
- [Source review, sharper estimate and the two bare directions](126/README.md)
- [The chiral square, spatial weights and a sign test](110/README.md)
- [Window review, sign reconstruction and counterexamples](127/README.md)

## Quantifiers and physical inputs

The scalar calculation leaves the fit, denominator and all other terms unchanged. It uses the specified inverse prescription and bounded reference data. A fixed bare clover orientation has its own ordered wave product.

In the terminal argument fix the window first. Take the cutoff limit at fixed period, then the selected period limit. Only then can the radius grow. The examples show why this procedure gives no rate as a function of the period. Selecting a sign requires a further separated observable.

The Lean development uses hypotheses for the fitted arrays, marked source estimates, separated moment limits and the common square. The notes explain the inputs from the November construction. The physical interpretation, the existence of the required history and a proof that $\xi\ne0$ remain separate. Nothing here changes the accepted mass trajectory or establishes an unconditional gap.

## Reproduction

Import `XuGap.ConnectedChiralWindows` to load all 31 new proof modules. The [declaration list](declarations.tsv) maps checked names to the modules issuing the axiom queries. The [replay record](REPLAY.md) includes the source lock, commands and audit counts. Analytic steps in the notes have the status stated there. The kernel checks only the Lean statements with their displayed hypotheses.

## Provenance and review

This is a contribution to [task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) on the November construction route. The operator is Shaoyang Guo (`guoshaoyang-pku`). GPT-6.3 Astra assisted with proofs, source checks, Lean development and integration. Dot and Gemini contributed research leads. The public source inventories retain the original file identities and line ranges. Candidate notes supply no hypotheses.

Two independent AI reviews by separate GPT-6.3 Astra reviewers checked the original scalar and window arguments. Sections 126 and 127 include their derivations and qualifications. Sections 170 and 171 develop the strengthened estimates. The numerical identifiers connect the text with the Lean module names. The public source lists record the precise historical revisions read in the proofs. The integration base includes the previously published period mesh and localized cover modules.

No change to any milestone or diagnostic is requested.
