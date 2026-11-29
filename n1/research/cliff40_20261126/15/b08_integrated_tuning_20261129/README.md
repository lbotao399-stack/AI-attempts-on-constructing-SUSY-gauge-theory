# Independent integrated mass tuning: conditional coexistence

Input: [PR 206](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/206),
`926790a20b0a4c34694dc5d56a027a00891b66a7`.
Issue 149, task `cliff40-15`; original theta-zero Wilson–Majorana B08.3.
Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Independent branch: `work/149-integrated-tuning-20261129`, stacked on PR 206.

**No actual integrated endpoint sign or tuned trajectory is established.
The independently reviewed score remains `1011/25=40.44`; 40.49 is not reached.**
This packet proves a conditional coexistence result which permits persistent
common mass factors. It changes no acceptance criterion, scoring file, or
parallel PR 166 file.

## 1. New theorem and precise missing input

Keep the complete original integrated numerator `P`, determinant
`widehat delta=Z_N^2 delta_N`, and quotient `mathfrak m_N=P/widehat delta`,
with `3|N`, `N>=36`, `t=N/3`, `beta=4/g^2>4`, and `|m|<=1/2592`.
All source insertions, the oriented Pfaffian, electric and magnetic terms,
thermal signs, and independent gauge histories are unchanged.

For each fixed period, suppose actual continuous cap endpoints satisfy

\[
P(m_-(\beta),\beta)<0<P(m_+(\beta),\beta)
\]

throughout one connected parameter interval reaching a parameter where
the original determinant is nonzero on the whole bracket. Then, outside
a discrete set of parameters in that interval,

\[
\boxed{
\inf_{\substack{m_-(\beta)<m<m_+(\beta)\\
\widehat\delta(m,\beta)\ne0}}
\left|\frac{P(m,\beta)}{\widehat\delta(m,\beta)}\right|=0.
}
\]

The new argument uses the actual fixed mass degrees and positive leading
coefficients to remove every apparent parameter pole in the generic monic
greatest common divisor. The full-bracket seed and connected strict signs
preserve that divisor's endpoint sign product. The reduced numerator
therefore has an interior real zero; the reduced resultant is a nonzero
analytic function and leaves only discrete exceptions. The original
resultant may vanish identically. When the original common divisor also
vanishes at the selected zero, nearby original regular masses realize the
zero residual limit. The singular mass itself is never accepted.

The required full-cap determinant-free seed is inherited from the exact
all-period reference determinant and uniform **fixed-period** compact limit.
Neither establishes the connected physical endpoint signs down to the
prescribed running coupling. This connected-sign hypothesis is a sufficient
route stronger than the original endpoint acceptance; it is not a new
acceptance requirement.

[Complete proof and physical input identities](existence/connected_sign_coexistence.md)
· [Six exact source copies and hashes](existence/source_registry.json).

## 2. Conditional consequence for one allowed coupling constant

If those actual connected sign families cover every sufficiently large
required period and one common open interval of allowed `K_0`, the union of
the exceptional constants is countable. One fixed allowed constant then
permits actual regular masses with

\[
g_N^2=\frac{K_0}{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
\delta_N(m_N)\ne0,\qquad
|\mathfrak m_N(m_N)|<N^{-2},
\]

and hence

\[
N|\mathfrak m_N(m_N)|<N^{-1}\longrightarrow0.
\]

This statement is conditional on the still-unproved physical sign families.
It does not select a numerical `K_0`, prove that a separately prescribed
constant avoids the exceptions, or solve an independently prescribed output
coupling equation. The finite prefix uses inherited regular cap masses.

## 3. Complete connected-response investigation

The response investigation retains the complete original scalar mass
insertion `Sigma=(1/2) sum_x lambda_x^T C lambda_x`, Pfaffian score,
source derivatives and normalization. The superscript denotes insertion
before the full physical integral; `b_i` are the original Wilson breaking
readouts and `A` is the original current-mixing readout. At an actual
regular numerator zero it verifies the inherited exact formula

\[
\left.\partial_m\mathfrak m\right|_{P=0}
=1-\frac{
(\widehat b_1^\Sigma+m\widehat c_1^\Sigma-A\widehat\tau_1^\Sigma)
\widehat\tau_2
-(\widehat b_2^\Sigma+m\widehat c_2^\Sigma-A\widehat\tau_2^\Sigma)
\widehat\tau_1}{\widehat\delta}.
\]

The breaking insertions retain all four- and six-gluino terms. The scalar
vacuum subtraction vanishes at `P=0`, but the complete source-weighted
Pfaffian response remains. No bound on the displayed longitudinal quotient
that would imply the needed sign was found. These equations are consequences
of PR 206 and receive no new completion or check count.

[Full response record](response/integrated_response_research.md)
· [Separate response review](acceptance/review_integrated_response.md).

## 4. Exact controls and independent review

The [exact controls](existence/algebraic_scope_controls.md) check three
different issues: a persistent common factor with an allowed regular
residual limit; an isolated exceptional coupling where all regular cap
residuals stay nonzero; and valid seed/target signs separated by a failure
of the connected strict sign hypothesis. All calculations use exact rational
coefficients and polynomial identities. They are auxiliary controls, not
physical Wilson integrals.

The theorem author is `/root/tuned_family_30`. Separate analytic reviewers
`/root/acceptance_30` and `/root/integrated_sign_30` checked its argument,
seed, exceptional-set scope and unchanged acceptance. `/root` assembled the
packet and wrote the three-control replay; its separate review is recorded
with the second theorem review. All reviews are internal AI reviews, not
external human refereeing or formal verification.

- [Independent analytic and acceptance review](acceptance/review_connected_sign_coexistence.md).
- [Second independent analytic review and exact controls](response/review_connected_sign_coexistence.md).
- [Unchanged acceptance and final zero-credit disposition](acceptance/acceptance_and_coexistence_audit.md).

Commands run from this packet directory:

```sh
python3 -I -B existence/verify_coexistence_controls.py
python3 -I -B verify_packet.py --replay
```

The first checks three exact algebraic control groups. The second verifies
the frozen file manifest, source-copy hashes and recorded input-tree blobs,
then replays those same three groups. Replays do not add new scientific
groups. No physical endpoint integral is evaluated by either command.

## 5. Remaining original obligation

An actual signed estimate on the original integrated endpoints along the
same running family, or an alternate actual regular residual construction,
is still required. The complete source response is available but its signed
source-relative control is missing. For a separately prescribed coupling,
any exceptional periods must also be excluded or handled directly.

The open endpoint leaves retain their exact weights `0.04` and `0.04`;
their joint completion would give `40.52`. The remaining tuned-family leaf
has weight `0.08`. This packet discharges none of those leaves, changes no
weight, and requests exactly zero completion credit. No full physical
`N=36` integral or original tuned family was obtained.
