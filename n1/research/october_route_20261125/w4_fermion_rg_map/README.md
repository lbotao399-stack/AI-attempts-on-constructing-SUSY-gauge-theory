# October route W4: exact free fermion renormalization

**Result:** an explicitly invariant free Dirac family, the exact repeated mass
and kinetic maps, contraction of the entire real-momentum covariance
remainder, uniform free fluctuation gaps, and complete axial-defect transport.
Every spinor, adjoint colour, momentum alias and retained bilinear remains.

Task: [Issue #118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/118).
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Separate internal AI reviewer and complex-mass proof author: GPT-6 Astra Pro,
`closure_audit`. This review is not external human refereeing.

Publication base and canonical criterion input:
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f`, PR #8.
October route/note 15 input:
`17afe8b9a789252b287ff4faab11af546ad16052`, PR #124.
Prior quantitative October reconstruction:
`42404cfdde804e3fbac854066dbb43e9c1c7cae3`, PR #114.

## Read the proof

1. [Complete author calculation](free/free_invariant_family.md): equations (1)–(29).
2. [Independent mathematical review](free/review.md): exact scope, normalization checks and the concrete failure of an analytic covariance-remainder norm.
3. [Uniform complex-mass proof](free/complex_mass_holomorphy.md): the complete Dirac family has an analytic mass disk through zero.
4. [Exact finite certificate](free/verification/exact_certificate.json) and [review receipt](free/review_receipt.json).
5. [Live milestone and transfer audit](ledger_audit/milestone_transfer_audit.md): the precise B08/C14 frontier and the additional requirements of the proposed October route.

The continuum-blocked free family is an established perfect-action method;
[Bietenholz–Wiese, equations (2.10)–(2.12)](https://arxiv.org/abs/hep-lat/9510026)
is explicitly credited. This packet derives its exact normalization and useful
bounds for the proposed ratio-three Majorana kernel.

## Quantitative conclusions

The retained-field rescaling gives

\[
D_{k-1}^{-1}=\frac1{3a}+\frac13QD_k^{-1}Q^T,
\qquad
\text{fixed contact}=\frac1{2a}.
\]

The continuum mass coordinate of the explicit family obeys
\(\mu\mapsto3^j\mu\), and its continuum kinetic coefficient is unchanged.
For the literal lattice coefficients, if `m` is the scalar coefficient and `z`
the coefficient of `i gamma·p` before the substeps, the exact maps are

\[
m\longmapsto\frac{3^jm}{1+(3^j-1)m/(2a)},
\qquad
z\longmapsto\frac{z}{[1+(3^j-1)m/(2a)]^2}.
\]

These two coordinate conventions are explained before use in the proof.
The full covariance difference contracts by \(3^{-j}\) in the supremum norm
of complete spinor operators on real momentum. For `a=1`, the critical Wilson
orbit has the uniform fluctuation gap

\[
\operatorname{Re}(D_{k-j}+Q^TQ)\ge\frac4{729\pi^2}
\qquad(j\ge1).
\]

The invariant family, with `a=1` and `1/2 ≤ z ≤ 2`, has

\[
|\mu|\le\frac1{55296(2+\pi)^2}
\quad\Longrightarrow\quad
\operatorname{Re}(D_{\mu,z}+Q^TQ)\ge\frac1{108(2+\pi)^2}.
\]

The complex-mass extension satisfies
\(\sup_p\|D_{\mu,z}(p)\|\le126/47\) on \(|\mu|\le1/256\).
The full axial defect of the critical Wilson orbit is computed exactly and
bounded by \(9\,3^{-j}\). None of these statements drops the physical Gaussian
normalization or the remainder from the Wilson action.

## Exact executable evidence

The verifier uses standard-library integers and rational arithmetic in
`Q(sqrt(3),i)`. No floating-point calculation occurs.

| Finite statement | Executed count |
|---|---:|
| Complete fine momentum/mass cases on a thermal `6^4` lattice | 3,888 |
| Two-sided full-spinor inverse identities | 7,776 |
| Complete 81-alias Schur equations | 3,888 |
| Coarse Schur/covariance comparisons, retaining all three adjoint colours | 48 |
| Majorana Fourier identities | 48 |
| Exact full axial-defect identities | 16 |
| Repeated scalar mass/kinetic/contact histories | 540 |
| Centred integer-digit composition cases | 9,840 |

All results are retained in [the compressed exact tables](free/verification/exact_tables.json.gz).
The separate reviewer reran the complete program and obtained byte-identical
certificates and tables. These finite checks do not prove the analytic
uniformities; those are supplied by the written arguments.

```sh
python3 -I -B n1/research/october_route_20261125/w4_fermion_rg_map/free/verify_free_fermion_map.py \
  --output /path/to/new-free-fermion-results

python3 -I -B n1/research/october_route_20261125/w4_fermion_rg_map/ledger_audit/verify_ledger_snapshot.py \
  --output /path/to/new-ledger-receipt.json
```

## Exact remaining gate

**Reviewed Wilson score remains 40/100.** The complete immediate dependency
frontier is B08 (one point) and C14 (two points). The audit recomputes all 75
milestones and preserves the entire canonical source files.

W4 remains open for the gauge-covariant background extension and the spatial
analytic norm required by the complete interacting class. The interacting
mass shift, physical Ward condition, full source joining and final Berezin
normalization remain open. In particular the bounded real covariance
remainder is not a holomorphic momentum-strip remainder: the review gives an
exact directional-derivative counterexample for the original Wilson input.

The earlier pure-gauge continuation and this free Majorana supplier have
different publication bases. The accompanying audit preserves its dated
ownership observations; the W4 task record states the subsequent claim on
Issue #118. Source identity, finite execution, handwritten proof and complete
formal replay remain different evidence categories.
