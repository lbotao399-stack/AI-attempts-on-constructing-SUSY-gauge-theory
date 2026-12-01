# Ward identities and plaquette representation of the determinant response

**Independent scope review — OpenAI Codex.** I checked the three declarations in `OctoberHessianWard.lean` against the fixed October source `b379615f559643d30b49fb2e05e1efb83d755fc8`.

**Measured coefficient and gradients.** For fixed ordered colors, write $H_{\mu\nu}(p)$ for the internally Haar-averaged, volume-normalized determinant Hessian at real external momentum $p$, with direction $\mu$ on leg zero and $\nu$ on leg one. The source `profitable` reads $H_{\mu\nu}(p)/2$ because a quadratic Taylor coefficient is the Hessian divided by $2!$. The source `plotted` assigns momenta $(-p,p)$ in precisely that order. With its forward-difference convention $q_\mu(p)=e^{ip_\mu}-1$, `Features.wall` therefore gives
$$
 \sum_{\substack{\mu=0,\ldots,3\\\mathrm{lattice\ directions}}}
 q_\mu(-p)H_{\mu\nu}(p)=0,
 \qquad
 \sum_{\substack{\nu=0,\ldots,3\\\mathrm{lattice\ directions}}}
 H_{\mu\nu}(p)q_\nu(p)=0 .
$$
The common joint strip $z$ gives `TributeColor` for the picture on the half-width $z/2$. `profit` furnishes the measured recording with per-site error tending to zero. `pole_peaks` gives real analyticity and the vanishing first derivative using positivity of `rankAux`, obtained from the bounds, floor, attachment, sworn condition and positive regulator. `pole_green`, `pole_colored` and `pole_flip` provide the local gauge, constant color and unsigned-axis invariances used by `tributing`. Its exchange law reverses $p$ and interchanges both color and direction slots. Only permutations without coordinate sign flips enter this conclusion. [Measured normalization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L453) · [Two momentum signs and Ward slots](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/ManyLegs.lean#L513) · [TributeColor and its hypotheses](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/LeadingRay.lean#L138)

**Curvature and locality.** `crop_edict` and `roads_extent` give `Rays 2` in every entry; real analyticity then gives zero constant and zero first derivative. `veins` at $s=0$ gives `Shades`. For an ordered plaquette $(\alpha,\beta)$ with $\alpha<\beta$, the source curl is $d(p)_{(\alpha,\beta),\mu}=q_\alpha(p)\delta_{\beta\mu}-q_\beta(p)\delta_{\alpha\mu}$. With $\widehat V(p)$ the Fourier readout of the real plaquette coefficient row at the fixed ordered colors, `fromCurl` and `Shades.value` say
$$
 H(p)=2\,d(-p)^{\mathsf T}\widehat V(p)d(p)
 \qquad(p\in\mathbb R^4).
$$
For each ordered plaquette pair and pair of color components, `Shades.price` bounds the sum of $e^{\eta|x|_1}|V(x)|$ over relative lattice displacements $x$ by $KM$. At each individual displacement and each ordered plaquette pair, `Shades.pigment` makes the real color bilinear form invariant under simultaneous adjoint rotation of both arguments for every group element. It asserts existence of a coefficient row. The response being factored is the external momentum function after the internal Haar average. [Vanishing lower jets](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/LeadingRay.lean#L336) · [Double curl](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/ManyLegs.lean#L435) · [Placement and color](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Pathways.lean#L142) · [Division theorem](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Pathways.lean#L203)

**Supplier quantifiers.** The fixed gauge group and six initial bounds precede the common logarithmic remainder $D$. The all-period floor and one divergent sworn sequence are explicit. Each fixed admissible block and row receives one $F$ recording every sworn side at that block, and positive widths $0<\eta\le z/2$. The division theorem makes $\eta,M$ common to pictures at a given input width and group; the physical supplier's width $z$ and cap $K$ may depend on the block and row. The stated premises suffice for these conclusions. This is a source review rather than an independent Lean replay.

**Concrete specialization readback.** In `su2_wilson_curvature_response`, $k=1$, $l=0$ and the smoothing index is four. One clip, one top-history bed, one attached path record and one $D\ge0$ are chosen before $L$. The action of that path record agrees with Wilson's jets at each degree $d\le4$ on every positive period. For each $L$, one common $F$ records the actual determinant at every period and furnishes both `TributeColor` and `Shades`. Its own coefficient satisfies
$$
 \left|\mathrm{alphaPay}\,b\,(\mathrm{profitable}\,F)
       +\frac{11}{3\pi^2}\log L.\mathrm{val}\right|\le D
 \qquad\text{for every color }b.
$$
Along every divergent sequence of periods, the two-sample statistic converges to that same coefficient for each fixed color. Both Ward identities, the curvature representation and the slope thus concern one measured Hessian. The current `physical_response_symmetries` docstring correctly specifies the half-width strip.
