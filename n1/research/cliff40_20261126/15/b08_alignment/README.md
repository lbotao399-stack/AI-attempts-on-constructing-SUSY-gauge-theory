# Complete sources, coarse alignment and fixed-rate replica geometry toward B08

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Authors and reviewers: ChatGPT, GPT-6 Astra Pro, separately attributed
in each proof and review. Task Cliff40-15 / Issue149, with the original
physical Ward target on Issue104. Continuation of PR166 at
ba1906d3a787dd9e1a6137e9a1fffe980f33e77b.

**Four new bounded results are proved. B08 remains open and the accepted
Wilson score remains forty.** No acceptance statement, ledger, ownership,
or route score is changed.

## Results and their precise domains

| Proof | New result | Physical scope |
|---|---|---|
| [Actual October kernel alignment](actual_kernel_alignment.md) | Every original frame/predictor tag is controlled near a coherent flat field; the original normalized SU(2) noise has an explicit cap tail. | The actual centered October gauge and Majorana maps, conditional on a stated fine-field neighborhood and the original branch hypothesis. |
| [Complete inverse-free repair](bad_alignment_pfaffian_repair.md) | Changing \(s\) intermediate links costs at most \(73^{12s}\) in every joint source coefficient at the supplied gap; all canonical mass marks and the second gauge kernel are retained. | Complete two-step polynomial, including lifted zeros; signed-body positivity has an explicit finite-volume condition. |
| [Exact original Haar sources](exact_original_haar_sources.md) | Complete local polynomial with 10,240 monomials, complete logarithm with 10,239 monomials, and a fixed positive canonical source radius. | The original forest / normalized 81-path first block, before the fine Berezin integral. |
| [Fixed-rate replica geometry](actual_cluster_cardinality.md) | A positive exponential moment of complete component cardinality and one positive tree-decay rate for every number of marked vertices. | The actual first-block two-replica extension of the forest / normalized 81-path law; this is not yet a source-cumulant theorem. |

These two block-map families are kept distinct. Their exact relation to
the same original source functional does not automatically transfer
quantitative locality, activity, or trajectory estimates between them.

## 1. The actual soft gauge kernel now supplies an alignment estimate

The October patch has radius \(R=(J+3)L\). If the fundamental fine links
differ from a flat connection by at most \(\epsilon\), every actual
prediction obeys

\[
\|\operatorname{prediction}(U,t)_e-V_{0,e}\|_{\mathrm{op}}
\le2[32R(2R+1)^2+L]\epsilon .
\]

This includes the minimizing-frame branch, the axial branch, the best
predictor branch, and the connector branch, with every original tag.
The normalized noise tail for a fundamental chord threshold \(r\) is

\[
p\le
\frac{1-\operatorname{cap}(r)}{\operatorname{cap}(r/2)}
e^{-3\beta\,\mathrm{penalty}\,r^2/8},
\qquad
\operatorname{cap}(r)=
\frac{2\arcsin(r/2)-\sin(4\arcsin(r/2))/2}{\pi}.
\]

At \(L=3\), taking

\[
\epsilon\le\frac1{17856[32R(2R+1)^2+3]},
\qquad r=\frac1{8928},
\]

supplies every hypothesis of PR167's full two-step joint gap
\(\operatorname{Re}\mathcal L\ge I/72\) on the all-good event, throughout
\(|m|\le1/2592\). The fine-field complement is still present and unpaid.

The new repair calculation retains every bad intermediate-noise
configuration. It uses

\[
\operatorname{rank}\Delta\mathcal L\le24s,\qquad
\|\Delta\mathcal L\|\le1
\]

and expands the full skew perturbation without inverting the bad matrix.
The varying retained-source rows and quadratic contact together cost
\(\sqrt6\) per retained generator. Every original source row retains
its actual norm. All scalar factors and Pfaffian signs remain exact.

At fixed final gauge field, the second kernel has a further explicit
cost per changed link. The repair proof pays that cost, rather than
assuming the first noise remains independent after conditioning.
The resulting generating-function condition still depends on volume
and has not been proved along the required interacting history.

## 2. Complete local original sources can be made small at a fixed radius

At fine-field coefficient radius two and canonical source radius
\(1/24\), exact integration over each nonroot gauge orbit gives

\[
\begin{aligned}
\left\|\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}-1
\right\|_{2,1/24}
&=\frac{7529171725733}{44580502241280}<\frac14,\\
\left\|\log\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
\right\|_{2,1/24}
&=\frac{15515585509783}{94036996915200}<\frac16.
\end{aligned}
\]

All twelve original source generators and twelve fine generators are
retained. The local logarithm is bounded by \(96r_\eta^2\) for
\(0<r_\eta\le1/24\), with the exact rooted support price \(e^a\).
The root-site bilinear remains present. This coefficient radius belongs
to the polynomial before its fine Berezin integration; it is not
silently identified with the later retained radius in C13.

The complete source-frame term in the odd Ward variation remains
inside its Haar integral. Orbit-dependent source rows and observables
also remain inside that integral. The canonical/hopping source
dictionary and every mass derivative are explicit.

## 3. The actual replica graph admits one rate at every number of marks

The proof strengthens the original domination with connected geometric
covers, without changing any factor of the measure. On one positive
coupling domain independent of the number of marks, it establishes

\[
\mathbb E e^{\vartheta_N|\text{component of }i|}
\le e^{2\vartheta_N},\qquad
\vartheta_N=\min\{1,a/(32b_N)\}>0.
\]

For every \(n\ge1\), the tree-weighted sum of actual \(n\)-mark
connection probabilities is bounded by

\[
e^{3\vartheta_N/2}(n-1)!(2/\vartheta_N)^{n-1}
\]

with the same positive spatial exponent \(\vartheta_N/4\).
The complete original bad-field sector is paid by simultaneous tails.
The auxiliary choices are noncircular and leave a positive coupling
interval.

The remaining inference is from this two-replica connectivity to the
normalized source logarithm. Independent component exchanges do not
make the unordered field data independent. The proof gives an exact
many-replica example whose opening probability is \(1-e^{-2nv_X}\),
so a direct replacement by arbitrarily many replicas does not preserve
the present smallness criterion.

## Verification and reviews

The four exact verifiers are included with deterministic certificates.
The only nonstandard Python dependency is SymPy 1.14.0, used by the
alignment verifier. The other three use the Python standard library.
Run from this directory:

    python verify_actual_kernel_alignment.py
    python verify_bad_alignment_pfaffian_repair.py --output /tmp/b08-repair-replay.json
    python verify_exact_original_haar_sources.py --check
    python verify_actual_cluster_cardinality.py --source-dir sources --check

Compare the separate repair output with its supplied certificate.
The integrated replay and complete file hashes are recorded in
[verification.json](verification.json) and [file_manifest.json](file_manifest.json).
The seven immutable source copies used by the source-sensitive
verifiers have their original bytes and Git blob hashes.

Every proof has a distinct AI reviewer:

- [Alignment review](reviews/actual_kernel_alignment_independent_review.md)
- [Pfaffian repair review](reviews/bad_alignment_pfaffian_repair_independent_review.md)
- [Original Haar-source review](reviews/original_haar_sources_independent_review.md)
- [Replica geometry review](reviews/cluster_cardinality_independent_review.md)
- [B08 scope audit](reviews/b08_scope_audit.md)

These are separately attributed AI reviews. They are not external
human refereeing or formal proof certification. Finite verifier
fixtures are not physical-lattice or trajectory computations.

## What is still required for B08

The original fixed-output physical Ward condition must be solved on
the actual interacting bare trajectory, including its additive Wilson
mass tuning and required physical-source/locality domain. The remaining
obligations include the unbounded-scale source/connected estimates or
an adequate direct Ward alternative, the actual fine-field complement,
the fully saturated physical signed normalization, the original current
determinant, and physical transversality at fixed output coupling.

Full C15 closure is not an extra prerequisite imposed here: B08 may be
proved directly if its own complete criterion is satisfied.
See [CONTINUE.md](CONTINUE.md) for the next calculation and immutable
input pins.
