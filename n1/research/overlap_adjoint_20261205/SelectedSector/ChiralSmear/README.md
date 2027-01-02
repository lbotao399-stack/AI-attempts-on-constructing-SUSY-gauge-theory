# The centered plus field on the massless A regulator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap D01.2 and U1.U13, U1.U17.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/51ca705b90d8e7a432aab0b522d892d197baa7bb) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/02665de3ba7179422d2d7551591d0501a4294e5f) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For U13 and U17 the following identity concerns the original four-antiperiodic law A at **exactly zero gluino mass**. Take any fixed even side $n\ge2$, $\beta\ge0$, spacing $a>0$ and field factor $Z$ of A. Write $f(x),g(x)$ for the values of the two profiles at the physical positions of the sites. All spin labels below follow the ordered Majorana convention.

## The physical field

[Spin](Spin.lean) specializes the [field algebra](../../../lattice_gap_statement_20261229/LatticeGap/Fields.lean) and [plus field](../../../lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean). The positive block of $C P_+$ is $C_{10}=1$, $C_{01}=-1$ with zero diagonal. At the site-color label $i$ the inserted element is
$$
\tfrac12(\lambda^{i1}\lambda^{i0}-\lambda^{i0}\lambda^{i1}).
$$
The two spin orders combine only after applying the alternating Berezin functional. The proof treats two slots and four slots separately. For each pair [Subtract](Subtract.lean) computes
$$
a^4 (a^{-3/2})^2 Z = a Z,\qquad
\langle\text{plusSmear}(f)\rangle_A
=3aZ\sum_{x\,\text{sites}} f(x).
$$
The proof of the mean uses the same massless vacuum denominator as the two-pair reading, including all gauge sectors. This is the contact $3a^{-3}$ before the volume element and $Z$.

## The full two-field formula

Let $V$ be the original massless vacuum denominator. It is real and strictly positive. Use the [plus-four weight and minor](../PlusQuartet/README.md) $W,K_{ij}$ and the original product Haar measure on the links. For $i=(x,k)$ and $j=(y,l)$ with colors $k,l$, [Integrable](Integrable.lean) and [Signal](Signal.lean) give
$$
\begin{aligned}
\langle\text{plusA}(f)\,\text{plusA}(g)\rangle_A
&= \frac{(aZ)^2}{V}
\sum_{i,j\,\text{site and color}} f(x)g(y)
\left(\int W K_{ij}\,dU-\mathbf{1}_{i=j} V\right).
\end{aligned}
$$
There is no conjugation. If the profiles are real, nonnegative and disjoint, the contact drops out. The exact reading is real and nonnegative. For any $\delta>0$, its modulus is at least $\delta$ if and only if
$$
(a Z)^2\sum_{i,j\,\text{site and color}} f(x)g(y)\int W K_{ij}\,dU\ \ge\ \delta V .
$$

[Check the source excerpts](verify_fields.py) with `python3 -I -B -W error "$p/verify_fields.py"` using the path below. The comparison reads the two pinned Git blobs. The Lean 4.32 port inserts the monoid algebra coefficient map, takes the sampled profiles as inputs and specializes the mass in A to zero. The comparison checks text after these substitutions. It does not import the full Lean 4.19 trajectory into this project.

The [fixed-signal test](../FixedSignal.lean) needs one positive margin through the selected limits. The [finite charge-one construction](../../overlap_np_index_four_minimal_kernel_dec26.md) and [local intensity question](../../overlap_np_charged_saturation_continuum_target_dec26.md) distinguish strict positivity on each fine mesh from that margin. Identifying the calibrated physical $Z$ along a constructed trajectory, controlling a possible residual mass, proving the uniform lower bound and comparing the distinct magnetic law remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ChiralSmear
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,259 upstream and 4 local modules use 131 library imports. Replay counted 26,337 constants, 9,832 named roots including 61 local, and 65 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `ff79a0b31c1d44959548a7bd9e9ab0daf0e11f7c51a5389deabdc037b8461365`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
