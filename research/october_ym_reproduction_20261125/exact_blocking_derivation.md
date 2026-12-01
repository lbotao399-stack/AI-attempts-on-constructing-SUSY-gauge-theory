# Exact blocking of the full Wilson integral

Task [#112][task]. Human operator: Li Botao. Derivation: ChatGPT,
GPT-6 Astra Pro, root. Source: the unchanged October files
[`YM/RG/Block.lean`][block], [`YM/RG/Push.lean`][push], and
[`YM/RG/History.lean`][history]. These calculations reproduce their finite
kernel identities; the current compiler record is separate in `replay/`.

## 1. Objects and hypotheses retained

Here `S : StepData c f` is one **fine-to-coarse step**, as in the source;
it is not the mixed continuum table called `S` elsewhere. `c` and `f` are
the coarse and fine side lengths. Their exact relation is

\[
 f.\mathrm{val}=c.\mathrm{val}\,\mathrm{S.patch.L.val}.
\]

`U` is a fine configuration and `V` a coarse configuration. `S.Choices`
contains all physical site and bond tags. The source proves normalization
under `S.patch.Branches S.kernel G`, which supplies the branch properties
needed by the actual frame maps. No tag or rough-field configuration is
discarded in the formulas below.

## 2. Sum every site and bond tag

The exact likelihood is the source's product of site masses and conditional
bond masses:

\[
\begin{aligned}
 \mathrm{S.likelihood}(U,t)
 &=\prod_{x:\mathrm{Site}(c)}\mathrm{S.patch.frameMass}
   (\mathrm{S.kernel},\operatorname{expandAt}(\mathrm{S.ratio.embed}(x),U),t.1(x))\\
 &\quad\cdot\prod_{e:\mathrm{Edge}(\mathrm{Site}(c))}
   \mathrm{S.patch.predictorMass}
   (\mathrm{S.kernel},\mathrm{S.connector}(U,t.1,e),t.2(e)).
\end{aligned}
\]

The frame masses and predictor masses each sum to one in their own tag.
For each fixed site-tag assignment, the conditional bond-tag sum is

\[
\begin{aligned}
\sum_{t.2:\mathrm{S.BondChoice}}\prod_{e:\mathrm{Edge}(\mathrm{Site}(c))}
 &\mathrm{S.patch.predictorMass}
 (\mathrm{S.kernel},\mathrm{S.connector}(U,t.1,e),t.2(e))\\
 =\prod_{e:\mathrm{Edge}(\mathrm{Site}(c))}\sum_{t.2(e):\mathrm{S.patch.Points}}
 &\mathrm{S.patch.predictorMass}
 (\mathrm{S.kernel},\mathrm{S.connector}(U,t.1,e),t.2(e))=1.
\end{aligned}
\]

Consequently,

\[
\begin{aligned}
\sum_{t:\mathrm{S.Choices}}\mathrm{S.likelihood}(U,t)
 &=\sum_{t.1:\mathrm{S.SitesChoice}}\prod_{x:\mathrm{Site}(c)}
 \mathrm{S.patch.frameMass}
 (\mathrm{S.kernel},\operatorname{expandAt}(\mathrm{S.ratio.embed}(x),U),t.1(x))\\
 &=\prod_{x:\mathrm{Site}(c)}\sum_{t.1(x):\mathrm{S.patch.FrameTag}}
 \mathrm{S.patch.frameMass}
 (\mathrm{S.kernel},\operatorname{expandAt}(\mathrm{S.ratio.embed}(x),U),t.1(x))=1.
\end{aligned}
\]

This is `StepData.chosen`. Unused tags are included with their prescribed
uniform masses.

## 3. Normalize the group-valued noise

The source defines `penaltyWeight` and its single-group Haar integral
`penaltyZ` by

\[
\begin{aligned}
\mathrm{S.penaltyWeight}(\beta,v)
 &=e^{-\beta\,\mathrm{S.kernel.penalty}\,\mathrm{G.price}(v)},\\
\mathrm{S.penaltyZ}(\beta,G)
 &=\int\mathrm{S.penaltyWeight}(\beta,v)\,d\mathrm{G.probHaar}(v)>0.
\end{aligned}
\]

Strict positivity holds for every real \(\beta\): the integrand is positive
and continuous on a compact group, and Haar measure has total mass one.
It is `StepData.penaltyZ_pos`.

For a predicted coarse field `Q`, `noise` is

\[
 \mathrm{S.noise}(\beta,Q,V)
 =\prod_b\frac{\mathrm{S.penaltyWeight}(\beta,V_bQ_b^{-1})}
 {\mathrm{S.penaltyZ}(\beta,G)}.
\]

Right invariance of Haar measure gives, for each fixed \(Q_b\),

\[
 \int\frac{\mathrm{S.penaltyWeight}(\beta,uQ_b^{-1})}
 {\mathrm{S.penaltyZ}(\beta,G)}\,d\mathrm{G.probHaar}(u)
 =\frac{\mathrm{S.penaltyZ}(\beta,G)}
 {\mathrm{S.penaltyZ}(\beta,G)}=1.
\]

Product Haar integration therefore gives

\[
 \int\mathrm{S.noise}(\beta,Q,V)\,d\operatorname{prior}(G,c)(V)
 =\prod_b1=1.
\]

This is `StepData.noise_mass`, with the unchanged product probability Haar
measure `prior G c`.

## 4. Normalize the complete block kernel

The source's density includes every tag and its prediction:

\[
 \mathrm{S.density}(\beta,U,V)
 =\sum_t\mathrm{S.likelihood}(U,t)\,
 \mathrm{S.noise}(\beta,\mathrm{S.prediction}(U,t),V).
\]

The preceding two identities give, for **every fine configuration**,

\[
\begin{aligned}
\int\mathrm{S.density}(\beta,U,V)\,d\operatorname{prior}(G,c)(V)
 &=\sum_t\mathrm{S.likelihood}(U,t)
   \int\mathrm{S.noise}(\beta,\mathrm{S.prediction}(U,t),V)
     \,d\operatorname{prior}(G,c)(V)\\
 &=\sum_t\mathrm{S.likelihood}(U,t)=1.
\end{aligned}
\]

`density_positive`, `density_meas`, `density_bound`, `density_integrable`
and `density_total` together construct `StepData.isKernel`. The finite
bound depends on the step and coupling; it is not a scale-uniform
renormalization estimate.

## 5. Preserve an arbitrary integrable insertion

The original `push` acts linearly on an integrable function `F` with values
in a complete real normed vector space. Juxtaposition with the real density
in the following formulas denotes the real scalar action, as in the source's
`S.density β U V • F U`:

\[
 \mathrm{S.push}(\beta,F)(V)
 =\int\mathrm{S.density}(\beta,U,V)\,F(U)\,
 d\operatorname{prior}(G,f)(U).
\]

The bounded measurable kernel and the integrability of `F` imply
integrability of the joint integrand. Thus the
interchange of integrals is justified, and

\[
\begin{aligned}
\int\mathrm{S.push}(\beta,F)(V)\,d\operatorname{prior}(G,c)(V)
 &=\int\!\int\mathrm{S.density}(\beta,U,V)F(U)\,
     d\operatorname{prior}(G,f)(U)d\operatorname{prior}(G,c)(V)\\
 &=\int\!\left[\int\mathrm{S.density}(\beta,U,V)\,
     d\operatorname{prior}(G,c)(V)\right]F(U)\,d\operatorname{prior}(G,f)(U)\\
 &=\int F(U)\,d\operatorname{prior}(G,f)(U).
\end{aligned}
\]

This is `StepData.push_integral`, with the integrability proofs
`push_slice`, `push_integrand`, and `push_integrable` retained. Complex
observables are a special case. Positivity of `F` is not assumed.

## 6. Preserve the physical denominator at every depth

For a source coefficient integrand `F` and the original vacuum density
`bare`, the same linear identity applies to both integrals. Since the
vacuum denominator is positive,

\[
\frac{\displaystyle\int\mathrm{S.push}(\beta,F)\,d\operatorname{prior}(G,c)}
 {\displaystyle\int\mathrm{S.push}(\beta,\mathrm{bare}(\beta))\,d\operatorname{prior}(G,c)}
 =\frac{\displaystyle\int F\,d\operatorname{prior}(G,f)}
 {\displaystyle\int\mathrm{bare}(\beta)\,d\operatorname{prior}(G,f)}.
\]

No separate denominator is assigned to each insertion. No division by a
coarse-configuration-dependent source coefficient is needed for this identity.

Here `A : History G` is the source's complete selected history. It keeps
exact transfer at every \(m<N\), with
the bare Wilson density at terminal level \(N\). Backward induction then
gives `History.partition_eq`, for every \(m\leq N\):

\[
 \int(\mathrm{A.rep}(N,p,m)).\mathrm{eval}(U)\,
 d\operatorname{prior}(G,\mathrm{A.S.side}(m,p))(U)
 =\operatorname{partition}
   (G,\mathrm{A.S.side}(N,p),\mathrm{A.\beta}(N,p,N)).
\]

The induction uses `Levels.transition_mass` for the actual kernel and
`History.Selected.represents` for integrability of the actual density.
Finding a normalized kernel is the first step. Proving that each exact
output has the complete next-input bounds is the separate analytic
construction traced in [pure_supplier_chain.md](understanding/pure_supplier_chain.md).

## Verification boundary

All displayed integral equalities are rederived above from the literal
source definitions and stated hypotheses. This note does not supply a new
proof of their measurable branch construction, scale-uniform bounds,
large-field estimates, or complete induction. It points to their actual
suppliers and keeps these obligations explicit. A full formal reproduction
still requires the recorded upstream compilation and endpoint checks.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
[push]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Push.lean
[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
