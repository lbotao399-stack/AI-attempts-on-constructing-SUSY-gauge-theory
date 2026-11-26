# W5: complete connected expansions and the free Dirac spatial bridge

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Task: `october-route-w5-soul-step`, [Issue 119][issue].
Route: Wilson–Majorana, October construction. Existing criteria:
C15 and C17; their full acceptance statements are unchanged.

**This packet proves four bounded results toward the October route.**
It proves a complete connected Majorana logarithm under explicit local
input bounds, extends the original October cluster estimates to the
complete even source algebra, verifies the actual October kernel's
finite-volume condition (K), and proves exponential spatial convergence
of the entire critical free Dirac operator. The repeated interacting
conditional-gauge estimate remains open. The reviewed score remains 40.

Scientific baseline: 82be13a88f2fc0b8f30fa39f2201da0fc538b63f.
The initial work packet was published at
31811dd92d10b999c2924fcfb9f8b3c689ded0fe. During this task the repository
consolidated the research history into `main`. Integration therefore
uses `main` at ad5882333d1cbb930646d2eec663f409511173ac; the former
research branch remains read-only. These integration changes do not
alter any scientific input pin.

## 1. The actual inputs inherited

| Input | Immutable revision | Exact use |
|---|---|---|
| October Yang–Mills submission | yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8, submissions/openai-20261028/submission/ | Original support geometry, ordered gauge derivatives, signed graph cancellation, repeated labels, forced copies, physical invoices and gauge kernel |
| Standalone October archive | yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464 | Source provenance |
| PR124 route | 17afe8b9a789252b287ff4faab11af546ad16052 | Original Proposition P and W1–W8 work-package interfaces |
| PR129 W1 | f01793f6d1f7635210d5a1b0de8629b5596e675c | Complete body/soul normalization, reality class, gap and full rooted norm |
| PR128 W4 | 6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f | Exact full free fermion map, invariant family and real-momentum convergence |
| PR114 scalar reconstruction | 42404cfdde804e3fbac854066dbb43e9c1c7cae3 | Prior reconstruction of the October absolute sums |
| PR111 inheritance audit | 0d6283ea26755b4393ee75194c68b03fc33a6427 | Existing physical-supplier and locality obstruction, cited without duplication |

Original Claude Code (Anthropic) authorship of the route and W1 is
retained. The new derivations are attributed individually below.
The complete source registry is [gauge/source_registry.json](gauge/source_registry.json).

## 2. Complete connected Majorana logarithm

The [analytic proof](fermion/connected_majorana_log.md) uses W1's
complete covariance \(S=(CM)^{-1}\), Gram radius
\(\Gamma=\|M^{-1}\|^{1/2}\), interaction radius \(h>\Gamma\),
and full weighted row sum \(\|S\|_{1,\alpha}\). Its
\(\varepsilon=\|W\|_{h,\alpha;\mathrm{src}}\) includes all
internal degrees and all admitted physical source coefficients.
The contribution with \(n\) interaction occurrences has rooted bound
\[
\varepsilon^n\frac1n\binom{2n-2}{n-1}
\left[\frac{\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^{n-1}.
\]
Thus, for the proof's complete connected-atom norm,
\[
q=\frac{4\varepsilon\|S\|_{1,\alpha}}{h(h-\Gamma)}<1,
\qquad
\|\log\langle e^{-tW}\rangle_M\|_{\mathrm{connected}}
\le\frac{|t|\varepsilon}{1-|t|q},\qquad |t|q<1.
\]
The exponential of that logarithm is the original expectation.
This proves nonvanishing, and invertibility in the complete source
algebra. In W1's real class the source-free expectation is positive
for \(0\le t\le1\). The scalar logarithm still obeys an extensive
bound with the factor \(|\Lambda|\); no global closeness to one is
inferred from the local norm.

For the actual bare centred ratio-three Wilson block, the proof gives
\[
\begin{gathered}
\gamma=m+\min(a,1/54)>0,\qquad a>0,
\qquad
0<\alpha\le\frac1{16}
\log\left(1+\frac{\gamma}{2(8+a)}\right),\\
\|S_{xy}\|_{\mathrm{op}}
\le\frac2\gamma e^{-2\alpha\tau(\{x,y\})},\qquad
\|S\|_{1,\alpha}
\le\frac{24}{\gamma}
\left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4.
\end{gathered}
\]
Consequently the explicit sufficient condition
\[
\|W\|_{2\gamma^{-1/2},\alpha;\mathrm{src}}
\le\frac1{96}
\left(\frac{1-e^{-\alpha}}{1+e^{-\alpha}}\right)^4
\]
gives \(q\le1/2\) and connected-log norm at most \(2\varepsilon\).
All constants are independent of the finite period at this stated
bare covariance scope. The Gaussian source shift, quadratic contact,
Pfaffian ratio and scalar normalization are retained in the proof.
Spatial decay alone does not establish the activity's gauge locality.

## 3. Complete October source-algebra estimates

The [algebra extension](gauge/complete_grassmann_cluster_bounds.md)
retains the original signed connected-graph coefficient and every
repeated-label and positive-copy factorial. Its complete even
Grassmann/source coefficient norm is submultiplicative with constant
one. The original sufficient condition and full rooted tail are
\[
\frac{4(2B+1)^4\gamma}{\delta}\le q<1,
\qquad
\text{connected tail from }m\le\frac{\gamma q^m}{1-q},
\]
under the full support-weighted Hit input stated in the proof.
These symbols are the October budget parameters; the \(q\) here
belongs to this scalar majorant, independently of Section 2.

Ordered real gauge derivatives use the exact unshuffle identity
and factorial weights. Moving them to a common cluster origin and
converting origin bounds into hit bounds each spend a separate
positive support-exponent reserve. For the latter conversion,
with \(s=\epsilon/(2B+1)^4>0\), the exact cost is
\[
\sum_{d=0}^{\infty}(2d+1)^4e^{-s(d+1)}
=\frac{e^{-s}(1+76e^{-s}+230e^{-2s}+76e^{-3s}+e^{-4s})}
{(1-e^{-s})^5}.
\]
The original forced-copy restoration gives
\(t^{-m}e^{-\mu}\eta/(1-q')\) under its two distinct tree
budgets. The literal source-switch specialization is
\(2^{1-m}e^{-\mathrm{mark}}\mathrm{pledgeQ}\).

These are proved all-order implications from the complete input
prices. Section 10 of the proof specifies the still-required exact
activity representation for the actual conditional measure,
including density derivatives, source contacts and correlated warnings.

## 4. Entire free Dirac operator: a spatial contraction

The [free-reference bridge](review/free_reference_bridge.md) uses
the actual critical free Wilson orbit \(a=z=1,\mu=0,L=3^j\).
It retains every momentum alias and all spinor and colour entries.
The principal covariance pole cancels by exact matrix multiplication
before inversion. For \(j\ge1\),
\[
\max_\nu|\operatorname{Im}p_\nu|<2^{-24}
\quad\Longrightarrow\quad
\|D_{k-j}(p)\|<4,\qquad\|D_{0,1}(p)\|\le4.
\]
For every \(j\ge0\), with a separate bare-Wilson estimate at zero,
\[
\sum_{x\in\mathbb Z^4}e^{2^{-26}|x|_1}
\|D_{k-j}(x)-D_{0,1}(x)\|
\le15\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4.
\]
The same inequality holds after the full signed thermal periodization.
W1's complete quadratic coefficient norm consequently satisfies
\[
\left\|\frac12\psi^{\mathsf T}C
[D_{k-j}^{(n)}-D_{0,1}^{(n)}]\psi\right\|_{h,2^{-26}}
\le720h^2\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4.
\]
The constant retains all three colours and all sixteen spinor matrix
entries. A gauge-covariant interacting extension and the signed-mass
trajectory estimate remain to be proved.

## 5. Actual October kernel condition

The [kernel derivation](review/october_kernel_positivity.md) proves
every clause of W1's finite-volume condition (K) from the original
October kernel and its Branches hypothesis. For nonnegative
\(\beta\), in its source notation,
\[
e^{-8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}
\le K^{\mathrm g}_\beta(U,V)
\le e^{8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}.
\]
The same two bounds hold for its fine-Haar marginal. They are
strictly positive and finite; they contain the displayed volume
factor and provide no conditional mixing estimate.

## 6. Attribution, review and exact verification

All participants below are separately tasked instances of ChatGPT,
GPT-6 Astra Pro, operating for Li Botao. Their reviews are internal
AI reviews, not independent human or different-model-family review.

| Contribution | Author | Separate reviewer and record |
|---|---|---|
| Majorana connected theorem and exact verifier | mass | curved_scalar: [review](review/majorana_independent_review.md) |
| October even-algebra analytic extension | sources | coordinating agent: [review](gauge/independent_analytic_review.md) |
| Finite Grassmann gas/log and ordered-derivative verifier | coordinating agent | sources: [review](gauge/independent_finite_review.md) |
| Full free Dirac locality bridge and exact verifier | curved_scalar | sources: [review](gauge/free_reference_independent_review.md) |
| Actual October kernel bound | curved_scalar | coordinating agent: [review](review/kernel_independent_review.md) |

The authors generated the exact certificates. The listed reviewers
independently replayed them with these commands from the repository root:

```sh
python3 -I -B n1/research/october_route_20261125/w5_soul_step/verify_grassmann_clusters.py --check
python3 -I -B n1/research/october_route_20261125/w5_soul_step/fermion/verify_connected_majorana_log.py --check
python3 -I -B n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge_checks.py --check
```

The complete finite certificates retain exact rational arithmetic,
all twelve-generator source coefficients, and explicit failure
controls. The analytic uniform estimates are proved in the notes;
finite enumeration is not substituted for those proofs. Artifact
hashes, review scope and immutable inputs are recorded in
[verification_manifest.json](verification_manifest.json).

## 7. Next physical estimate

The next task is the actual conditional-gauge coefficient supplier
in equation (41) of the algebra proof, for
\[
\nu_V(dU)=
\frac{K^{\mathrm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU.
\]
It must give genuine gauge-local supports, finite ordered gauge
derivatives, full source radii, correlated warning bounds and every
next-input condition for the same generated output. The body factor
\(f_k\) cannot be omitted when importing the pure-gauge October
invoices. The new free spatial estimate and bare covariance estimate
do not alone establish that interacting assertion.

Issue 119 remains open. No acceptance statement, milestone, assessment
blob or route score is changed by this packet. Read
[CONTINUE.md](CONTINUE.md) for the exact continuation state.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
