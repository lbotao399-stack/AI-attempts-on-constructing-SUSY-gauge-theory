# The bare Wilson integral, the selected run, and its two successive refinements

The Lean sources below are from the October submission at the group's commit `b379615f559643d30b49fb2e05e1efb83d755fc8`. The published informal outline describes the same choice order in [III.14](https://github.com/scottnarmstrong/yang-mills-informalization/blob/86d5be312abafa24eef6d92c90ed0e7599a17c0c/outline/units/III-14.md) and [VIII.1](https://github.com/scottnarmstrong/yang-mills-informalization/blob/86d5be312abafa24eef6d92c90ed0e7599a17c0c/outline/units/VIII-1.md).

**Finite input.** Given a simple gauge group and a positive block penalty $b$, the run selects the block ratios, periods and bare inverse couplings. For mesh $N$ and period index $p$, the lattice side is the selected physical period times the product of its first $N$ block ratios. At inverse coupling $\beta_{N,p,N}$ its probability density against product probability Haar is

$$
 \frac{\exp[-\beta_{N,p,N} E(U)]}
 {\int\exp[-\beta_{N,p,N} E(V)]\,dV},
 \qquad E(U)=\sum_{\substack{P\\\mathrm{oriented\ positive\ plaquettes}}}
     \left(1-\frac{\operatorname{Re}\operatorname{tr}U_P}{g.n+1}\right).
$$

The public plaquette is the product of the four fine links around the square. The public energy, law, moment and smeared moment are identified with the internal ones by equalities. The block penalty enters the *transition*. For a fixed fine field and a fixed choice of the frame and bond tags, the conditional coarse density is the product of the normalized bond factors $\exp[-\beta b\,G.\mathrm{price}(V_eQ_e^{-1})]/\mathrm{penaltyZ}$, with $Q_e$ the predicted coarse link. The tag probabilities sum to one. Integrating over all coarse links gives one for each fine field. Fubini thus preserves the unnormalized partition at every step. [Finite law](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/PublicWilson.lean#L21-L34) · [identifications](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/WilsonBridge.lean#L20-L61) · [step density](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean#L42-L80) · [partition](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L223-L250).

**Choice before the finite shooting.** The default resource dynamics has hearth one and uses the zero workload for its default slots. The selector also uses the purchased custody and the fixed local estimates called `garment10`. It first chooses the sheet and price data, then chooses the native component prescription. The lower bound on block lengths is the pointwise maximum of the previously required floors, the perturbative floor, treasury floor, period floor and this prescription's extra floor. The lengths are chosen above that maximum. Numerical requests depending on the chosen lengths are then met by enlarging the clock delays. The identity of the actual lengths with the selected factors, and the identity of the actual kernel penalty with $b$, are retained. The last application of `constructionRun` makes only its additional arbitrary predicate constantly true. Its conclusion still contains all thirteen fields of `Funded` and the realization of the native prescription on the original clock. [Default inputs](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L14-L31) · [floor and lengths](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/NativePreselectedPostnumericPeriodClock.lean#L76-L101) · [post-length requests](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/NativePreselectedPostnumericPeriodClock.lean#L122-L175) · [funding fields](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean#L60-L73) · [attachment](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/ActualRunNativeComponentRecipe.lean#L24-L77).

**Endpoint bracket.** Write $s_i=\log(a_i^{-1})$ for the source scale, $\ell_i$ for its block ratio and $\bar\beta$ for the clock's chosen coarse inverse coupling. The recurrence has $s_{i+1}-s_i=\log\ell_i>0$. With $\mathrm{slopeConstant}=11\,G.\mathrm{casimir}/(24\pi^2)>0$, the two endpoints in the actual `FullVolume.Arc` proof are

$$
 \operatorname{low}(i)=\tfrac34\bar\beta+\tfrac58\,\mathrm{slopeConstant}\,s_i,
 \qquad
 \operatorname{high}(i)=\tfrac54\bar\beta+\tfrac32\,\mathrm{slopeConstant}\,s_i.
$$

The proved one-step drift bound is at most $\mathrm{slopeConstant}\log\ell_i/4$. At either endpoint of the fine interval it gives the explicit coarse margins

$$
 \begin{aligned}
 \beta_{i+1}=\operatorname{low}(i+1)
 &\ \Longrightarrow\
 \beta_i\le\operatorname{low}(i)
       +(\tfrac58-1+\tfrac14)\mathrm{slopeConstant}\log\ell_i
 =\operatorname{low}(i)-\tfrac18\mathrm{slopeConstant}\log\ell_i,\\
 \beta_{i+1}=\operatorname{high}(i+1)
 &\ \Longrightarrow\
 \beta_i\ge\operatorname{high}(i)
       +(\tfrac32-1-\tfrac14)\mathrm{slopeConstant}\log\ell_i
 =\operatorname{high}(i)+\tfrac14\mathrm{slopeConstant}\log\ell_i .
 \end{aligned}
$$

Here $\beta_i$ is the inverse coupling of the trial at level $i$. Continuity of each successive trial curve permits restriction to a closed parameter interval reaching both prescribed endpoints. Induction from the bare Wilson curve down to level zero gives coverage of $[3\bar\beta/4,5\bar\beta/4]$. For each $p,N$, `rodB` chooses one such arc and one bare parameter in it reaching $\bar\beta$. The fine coupling equals that parameter. The replay of that parameter at all levels is the selected history. Its top density is the bare Wilson exponential, the successive densities are exact pushes, and its bottom coupling is the same $\bar\beta$ for every $p,N$. The bracket proves existence on the arc. [Endpoint definitions and induction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Arc.lean#L21-L129) · [relative drift](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Reach.lean#L70-L79) · [actual shooting and selected history](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Stage/Rods.lean#L26-L47).

**Which object stays fixed.** `engageWithCustodyFactor` calls `rodB`, constructs the transfer records of the original local insertions, and constructs one run whose family carries that history. `constructionRun` proves the joint existence of this run, its campaign, its pillars, its specified penalty, its funding and its attached native prescription. `fundedRun` takes the first witness by classical choice. The continuum proof uses the remaining witnesses by `choose_spec`. Only now does it introduce the requested extraction order. [Run construction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/RG05Preconstruction/PeriodConstruction.lean#L30-L47) · [family carried by the run](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Cross.lean#L30-L54) · [choice](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L14-L31) · [use of its witnesses](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean#L29-L44).

**Refinement.** For a requested order $f$, `Running.extraction` uses compact intervals in each level. It first chooses one mesh subsequence for every pair $(p,m)$, then one period subsequence for every $m$. This gives refined order $f\mathbin{.}\mathrm{refine}\,g$ and numbers $B_m$. `Run.extractible17` acts on that very order and returns one further refinement $w$, its table and its final object. The two ordinary limits for every $B_m$ are preserved because both components of $w$ are strictly increasing. Thus $f\mathbin{.}\mathrm{refine}\,(g\mathbin{.}\mathrm{refine}\,w)$ carries the scalar limits and the field construction. The positional convergence uses the full mesh at each suitable fixed period and the refined period sequence. The displayed scalar extraction claims its limits on the refined mesh. [Compact product extraction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PertExtension/Running.lean#L28-L57) · [order and retention](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Orders.lean#L38-L70) · [funded refinement](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean#L132-L167).

**Independent bound on every interval of selected scales.** Fix $0\le m<n\le N$. Write $J_{i+1}$ for the clock's stage at the finer end of step $i$. The drift estimate just used and the clock's separate estimate $\mathrm{drift}_{i+1}/\log\ell_i\le J_{i+1}^{-2}$ give

$$
 \begin{aligned}
 &\left|\beta_{N,p,n}-\beta_{N,p,m}-
                 \mathrm{slopeConstant}\,(s_n-s_m)\right|\\
 &\quad\le
 \sum_{\substack{m\le i<n\\\mathrm{RG\ steps}}}
 \min\{\mathrm{slopeConstant}/4,J_{i+1}^{-2}\}\log\ell_i\\
 &\quad\le
 \min\{\mathrm{slopeConstant}/4,J_{m+1}^{-2}\}(s_n-s_m).
 \end{aligned}
$$

The last inequality uses monotonicity of $J$ and the telescoping scale increments. Taking the mesh limit first at every fixed period, then the refined period limit, preserves this closed inequality jointly for $m,n$. The same passage through the exact bottom condition gives $B_0=\bar\beta$. Consequently for all $n>m$ on every scalar extraction of the funded run,

$$
 \left|\frac{B_n-B_m}{s_n-s_m}-\mathrm{slopeConstant}\right|
 \le \min\{\mathrm{slopeConstant}/4,J_{m+1}^{-2}\},
 \qquad
 B_n-B_m\ge\tfrac34\mathrm{slopeConstant}\,(s_n-s_m)>0 .
$$

This supplies strict increase at every extracted level and a uniform estimate on arbitrarily short or long intervals beginning at $m$. It compares levels of one selected pure Wilson history and survives its further refinements. [Clock bounds](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L95-L118) · [step and bottom conditions](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L223-L241) · [identification of the actual calendar](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/RG05Preconstruction/PeriodConstruction.lean#L30-L47).
