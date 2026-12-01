# The scalar reset and its exact physical realization

Task [#112][task]. Human operator: Li Botao. Derivation: ChatGPT,
GPT-6 Astra Pro, root. All notation and hypotheses are taken from the pinned
October source. This note expands the scalar argument and its realization;
it does not replace the physical estimates supplying `Income`, `Local`,
`Compared`, `Prices`, or the recipe witnesses.

## 1. The actual density and trial family

In the source, `Q x` is the admitted fine representation at parameter `x`.
The coarse density is exactly

\[
 \operatorname{target}(Q,x)
 =(B.a.clock.op(m,p)).\operatorname{push}
   ((Qx).\mathrm{beta},(Qx).\mathrm{eval}).
\]

The source's `A : Template G n` retains `path`, `clip`, the full `BudgetPoint p`,
and the full regular and forced `terms x d`. For its `base`, correction `d`
and vacuum scalar `v`,

\[
\begin{aligned}
\mathrm{A.trial}(\mathrm{base},x,d,v).\mathrm{beta}
 &=\mathrm{base}(x)+d,\\
\mathrm{A.trial}(\mathrm{base},x,d,v).\mathrm{eval}(U)
 &=e^{v\,\mathrm{sites}(n)}\,
   \mathrm{A.shape}(\mathrm{base},U,x,d),\\
\mathrm{A.shape}(\mathrm{base},U,x,d)
 &=e^{-[(\mathrm{base}(x)+d)\mathrm{A.leg}(U)
       +\mathrm{A.background}(U)+\mathrm{A.add}(U,x,d)]}
   (\mathrm{A.terms}(x,d)).\mathrm{gas}(\mathrm{A.p},U).
\end{aligned}
\]

`A.leg` is the kinetic reading of the fixed path. `A.background` contains
the other path channels at zero coefficient. `A.add` is the complete regular
activity sum. The forced gas is retained at every configuration.

For positive density readings `H x 1` and `H x V`, the source defines

\[
\begin{aligned}
\operatorname{contrast}(H,V,x)
 &=\log(H(x,1))-\log(H(x,V)),\\
\operatorname{scalar}(H,x)
 &=\frac{\log(H(x,1))}{\operatorname{sites}(n)},\\
\mathrm{A.residual}(H,V,\mathrm{base},x,d)
 &=(\mathrm{base}(x)+d)\mathrm{A.leg}(V)
   +\mathrm{A.background}(V)+\mathrm{A.add}(V,x,d)
   -\operatorname{contrast}(H,V,x).
\end{aligned}
\]

In the physical call, `H = target Q`,
`base x = (Q x).beta + B.kin.alpha N m`, and
`A = board B N F`, with the actual activity family `F`.
The same `B.kin.alpha` appears in the output obligation.

**Source:** `Template.trial`, `eval_trial`, `shape`, `residual`,
`contrast`, `scalar` in [Reset.lean][reset]; `target`, `predictor`, `board`
in [Advance.lean][advance].

## 2. Obtain a positive response margin

The source's `width B.a m q` is positive and at most one. The correction
window is its symmetric closed interval. `PricedReset` and the usable probe
give the exact paid estimate

\[
\begin{gathered}
0<\frac{\mathrm{A.leg}(V)}2,\\
\operatorname{sites}(B.a.S.side(m,p))
\bigl(\operatorname{funds}(B.a,m,q)+B.a.clock.\operatorname{allowance}(m)\bigr)
\leq\frac{\mathrm{A.leg}(V)}2\operatorname{width}(B.a,m,q).
\end{gathered}
\]

Since `allowance` is nonnegative and `width` is at most one,

\[
 \operatorname{sites}(B.a.S.side(m,p))\operatorname{funds}(B.a,m,q)
 \leq\frac{\mathrm{A.leg}(V)}2.
\]

For `x` in the admitted interval and `a,b` in the correction window,
`Income.slow` states

\[
 |\mathrm{A.add}(V,x,b)-\mathrm{A.add}(V,x,a)|
 \leq\operatorname{sites}(B.a.S.side(m,p))
      \operatorname{funds}(B.a,m,q)|b-a|.
\]

When \(a\leq b\), subtracting the residual definitions gives

\[
\begin{aligned}
 &\mathrm{A.residual}(H,V,\mathrm{base},x,b)
 -\mathrm{A.residual}(H,V,\mathrm{base},x,a)\\
 &=(b-a)\mathrm{A.leg}(V)
   +\mathrm{A.add}(V,x,b)-\mathrm{A.add}(V,x,a)\\
 &\geq(b-a)\mathrm{A.leg}(V)
   -\operatorname{sites}(B.a.S.side(m,p))
       \operatorname{funds}(B.a,m,q)(b-a)\\
 &\geq\frac{\mathrm{A.leg}(V)}2(b-a).
\end{aligned}
\]

Thus the response is strongly increasing in the **correction**, with the
source's margin `A.leg V / 2`. This statement does not assume or imply
monotonicity in the incoming curve parameter or incoming bare coupling.
`Catalog` supplies continuity of the activity contribution. For continuity
in the incoming parameter, `Curve`, `Lives`, and the actual branch kernel
supply continuity of the pushed density; `Income.pos` permits continuity
of its logarithms. These are the continuity inputs to the response.
[Income.paidResponse][advance]

## 3. Existence, uniqueness and an explicit residual error bound

At correction zero, `Income.surplus` and `Catalog.valid` give

\[
\begin{aligned}
|\mathrm{A.residual}(H,V,\mathrm{base},x,0)|
 &\leq\operatorname{sites}(B.a.S.side(m,p))
   \bigl(\operatorname{funds}(B.a,m,q)
       +B.a.clock.\operatorname{allowance}(m)\bigr)\\
 &\leq\frac{\mathrm{A.leg}(V)}2\operatorname{width}(B.a,m,q).
\end{aligned}
\]

Applying the previous response bound between the left endpoint and zero,
then between zero and the right endpoint, gives

\[
\begin{aligned}
\mathrm{A.residual}(H,V,\mathrm{base},x,-\operatorname{width}(B.a,m,q))
 &\leq0,\\
\mathrm{A.residual}(H,V,\mathrm{base},x,\operatorname{width}(B.a,m,q))
 &\geq0.
\end{aligned}
\]

Continuity and the intermediate value theorem produce the source's `d x`
in the closed window. Strong increase makes it unique there, including
when the root is an endpoint. For any trial `a` in the same window,

\[
 \boxed{
 |d(x)-a|
 \leq\frac{2}{\mathrm{A.leg}(V)}
       |\mathrm{A.residual}(H,V,\mathrm{base},x,a)|.}
\]

Parameter continuity follows from this bound: fix a root at one parameter,
insert it as the trial value at a nearby parameter, and use continuity of
the residual in that parameter. `Response.continuous` implements this
argument. No differentiability or open parameter interval is needed.

**Sources:** `Income.balance` and `correct` in [Advance.lean][advance];
`Response.inverse`, `posterior`, `continuous`, `balance`, `balance_solve`
and `solve` in [Root.lean][root].

## 4. Match both scalar readings with the original density

At the flat configuration, the kinetic and other path channels vanish,
the regular activities vanish, the bad-flag set is empty, and the forced
gas equals one. Thus the trial there is
\(e^{v\operatorname{sites}(n)}\). Taking
`v = scalar H x` makes its value exactly `H x 1`. At the usable probe,
the actual bad-flag set is empty and the forced gas equals one. The root
equation gives

\[
\begin{aligned}
\mathrm{A.install}(H,\mathrm{base},d,x).\mathrm{eval}(1)
 &=H(x,1),\\
\mathrm{A.install}(H,\mathrm{base},d,x).\mathrm{eval}(V)
 &=H(x,1)e^{-\operatorname{contrast}(H,V,x)}\\
 &=H(x,1)e^{-\log H(x,1)+\log H(x,V)}=H(x,V).
\end{aligned}
\]

Every logarithm used here has a strictly positive argument supplied by
`Income.pos`. These two equalities alone concern only two configurations.
The all-configuration conclusion requires the next step.

## 5. The additional shape estimate and the full evaluator

The source's `ShapeControl` requires, for every admitted `x` and every
coarse configuration `U`, a nonnegative constant bounding

\[
 \left|\mathrm{A.shape}(\mathrm{base},U,x,a)
       -\frac{H(x,U)}{H(x,1)}\right|
 \leq C\,
 |\mathrm{A.residual}(H,V,\mathrm{base},x,a)|
\]

for every correction `a` in the window. Here `C` is exactly the source's
quantified constant: it may depend on `x`, `U` and the finite-step data.
This condition does not assert a uniform activity-norm bound.

At the root the right side is zero. Multiplying by the original flat
density therefore gives the exact identity, now for **every** `U`,

\[
 \boxed{\mathrm{A.install}(H,\mathrm{base},d,x).\mathrm{eval}(U)=H(x,U).}
\]

This is `Template.realizes`. The forced gas remains in `A.shape`, including
on configurations carrying bad flags.

The pure source earns `ShapeControl` from the **already constructed physical
output**, rather than deducing it from the two probes. In the notation of
`Fixed.price_shape`, the activity payload is independent of the dial and
the actual correction is `Δ`. `Return.settled` identifies the trial at `Δ`
with `H` on every configuration. It follows exactly that

\[
\begin{aligned}
\mathrm{A.residual}(H,V,\mathrm{base},x,a)
 &=(a-\Delta)\mathrm{A.leg}(V),\\
\mathrm{A.shape}(\mathrm{base},U,x,a)
 &=e^{(\Delta-a)\mathrm{A.leg}(U)}
   \mathrm{A.shape}(\mathrm{base},U,x,\Delta),\\
\frac{H(x,U)}{H(x,1)}
 &=\mathrm{A.shape}(\mathrm{base},U,x,\Delta).
\end{aligned}
\]

For \(|a|\leq1\), the private `exp_meter` estimate in the enclosing
`YM.AnalyticBridge.VerifiedReset` namespace then gives
the following exact admissible constant in the previous shape inequality:

\[
 C=
 \frac{
 e^{(1+|\Delta|)|\mathrm{A.leg}(U)|}
 |\mathrm{A.leg}(U)|
 |\mathrm{A.shape}(\mathrm{base},U,x,\Delta)|}
 {\mathrm{A.leg}(V)}.
\]

Its denominator is strictly positive by the usable-probe estimate. There
is no volume- or field-uniform bound asserted by this formula. Uniform
activity and forced estimates come from the separate `records` theorem.

**Sources:** [Reset.lean][reset], `ShapeControl` and `realizes`;
[Dial.lean][dial], `Fixed.rate` and `Fixed.price_shape`;
[physical Advance.lean][physical], `Return.yield_shape`, `physical_shape`.

## 6. Why the same physical output satisfies the recipe

The source's `Remainder` also contains the stronger forced-activity bound
and the `retain`/`next` obligations. Equality of two evaluators alone is
not used to identify these labelled properties.

In `Return.remainders`, equality of a trial with the actual output first
forces its residual to vanish. The preceding exact factorization and
`A.leg V > 0` imply that the trial correction is `Δ`; its flat value fixes
the original vacuum scalar. The proof then reuses the **same `Batch`
witness** obtained from the actual local output, with the same shelves,
branch, labelled activities and recipe permissions.

`Machine.packet` supplies `Income` and all of `Remainder` from the same
atlas, `Local`, `Compared`, `Prices` and `Honors` data. For `m < N`, with
the required incoming `Curve` and `Lives` hypotheses, `advance` combines
these data with the scalar root and returns the exact `B.Move` and

\[
 |d(x)|\leq\operatorname{width}(B.a,m,q).
\]

Output band membership is not one of these arbitrary-call conclusions.
The full-history selection must subsequently keep the actual outputs in
the required bands. That distinction is retained in the
[supplier-chain derivation](pure_supplier_chain.md).

## Remaining imported estimates

The scalar calculations and the shape calculation are expanded here.
The physical source of the paid constants, the `Local`/`Compared`
activity estimates, the intact Gaussian/large-field atlas, `Honors`, and
the complete resource-order construction remain imported analytic
suppliers. Their source paths are recorded in `source_registry.json`;
the current compiler replay and deeper derivations have separate status.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[reset]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Reset.lean
[advance]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Advance.lean
[root]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Root.lean
[dial]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Dial.lean
[physical]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean
