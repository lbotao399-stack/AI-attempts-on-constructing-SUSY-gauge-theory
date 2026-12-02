# Independent review of the complete-density transfer identities

Task cliff40-16, Issue #150, original Wilson–Majorana B08.3.3.
Human operator: Li Botao. Independent reviewer: ChatGPT GPT-6 Astra Pro,
`/root/november_relative_bridge`. Author:
`/root/actual_signed_face`; the root and
`/root/uniform_lower_face` contributions disclosed in the
author note are not counted as independent review.

**Disposition: ACCEPT within the explicit ordered-source supplier
scope.** The proof gives the original complete electric primitive,
the full density-force relation, an actual two-arc contraction after
the invariant current contraction, and exact neighboring-clock
heavy-electric residual identities. Its extension to the positive
original reader weight is valid because its two multipliers act on
the native \(\gamma_0\) projectors. It does not establish that this
reader weight is positive in the interacting theory, or that the
complete reader-weighted Ward residual is sufficiently small.

Before the freeze this reviewer independently checked the communicated
mass-shifted identity and raised the reader-weight basis question.
These were review actions. This reviewer did not write or modify the
author proof or verifier. The final review checks the full derivation,
all source pins, and the exact replay.

## 1. Bound objects and source audit

All author paths below are relative to
`science-next/actual_signed_face/output/`.

| Object | SHA256 |
|---|---|
| `complete_density_transfer_identity.md` | `efa2ea12048da11f1a621cc8742b82535dc62c68aef2f45c73fd1d8bfd82456c` |
| `verify_complete_density_transfer_identity.py` | `71b08a47c8d4a175d76df7c9cbf56c55c27e04bd03df2de2113d3ac64efd15ff` |
| `complete_density_transfer_sources.json` | `68d0521732b55cd40cc702636b179775a843b301ff173f5c4d6cbf550fad4a7c` |
| `complete_density_transfer_receipt.json` | `3512fb4e8ce85cba26aaa79ec66ac293101a168b62133147d30690637739a8f9` |

I freshly fetched all eight manifest sources. Each complete UTF-8
content string equals the corresponding exercised source-cache bytes.
Every Git blob SHA1, SHA256, and byte count agrees with the manifest.

| Source | Immutable Git blob |
|---|---|
| Native slab transfer and spin convention | `e43f6139774cd87ca54f764fa8f9705667c8726c` |
| Complete coherent-source theorem | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` |
| Canonical-factor electric connection | `8207ea7906e681cf9bbcdbfe8bc8905e7dcfcb7b` |
| Reader-closed complete current Gram | `f1bfec2c8d7cfac1b7ce5e2afa662c71afab6465` |
| Reader-weighted Ward orientation | `a70cf20098b6fcba78c3d0688e1edb5530cc73e0` |
| Complete temporal clover commutator | `09eee1a790650358b7e953f08e343f08bb44705a` |
| Full fermionic connection bound | `b7e7c968cc452a532f16d1cd9d17a63f1cb0ea88` |
| November calibration declarations | `8302b0a7d1e41c3c48877bc86c54815501490b69` |

The native slab source fixes the temporal-diagonal gamma matrices,
coherent variables, pairing signs, and the entire Fock density.
The proof does not import an admissibility-restricted gauge law from
an earlier use of that source. Its convolution is the actual positive
Wilson convolution from the original current packet.

The November declarations were read at their stated locations:
`SourceRead.TaperHol.test` uses the specified marked/unmarked
density ratio and `Calibration.Transported` carries the marked
density on the same run. They provide normalization discipline only.
No QCD index, mass or sign conclusion is inferred from their titles.

## 2. Full-density differential identity and domains

The identity
\[
 (M_gDM_g^{-1})T=T(M_g^{-1}DM_g)
\]
follows from \([D,K]=0\), with the common scalar transfer prefactor
unchanged. Expanding the two compositions gives exactly the
commutator/anticommutator equation (6). The balanced density derivative
includes both \(D\log v\) and
\(F_\kappa^{-1/2}(DF_\kappa)F_\kappa^{-1/2}\); neither is omitted.
The differential sum is \(2D\) plus bounded skew-Hermitian
multiplication at fixed cutoff, so the stated skew-adjoint closure
and the common smooth core are justified.

The physical Wilson convolution has strictly positive representation
eigenvalues at positive coupling. Since \(M_g\) is invertible for
\(m>-1\), the complete transfer is injective and positive. Its
compactness supplies the positive-eigenvalue basis used in the
matrix-element calculation; accumulation at zero is allowed.
The bounded spectral ratios do not require a bounded transfer inverse.

Individual \(D\), normalized fermion rows, and the balanced density
derivatives are colored operators. Equations (4)–(12) are identities
on the complete kinematic or covariant spaces. The physical thermal
statements are made only after the full original color, site and
direction contraction. The derivative in the spatial remainder
remains rooted at its original \(x,a,i\). No physical projector is
inserted between individually charged factors.

## 3. Both coherent orders and the exact Gaussian intertwiner

I checked the original source factorization against the full
source theorem, including its hopping-to-canonical scalar. The
annihilator source is \(cF_\kappa\); the creator source is
\(F_\kappa c^\dagger\), with the original antisymmetric tensor.
Equation (8) keeps these different orders, including all derivatives
of the full source coefficient. The two covariance commutators in
(9) are exact conjugates of \([D,c]=0\) and its creator counterpart.

The full Nambu identities (10) are the complete Gaussian conjugation
identities. Eliminating the second row from the first gives (11)
without removing any occupation or pairing term. Combined with
\([c,K]=0\), they give the actual one-step relation (12).
In particular, neither \(B_m\) nor \(A_{\rm can}\) is commuted through
the kinetic kernel.

Multiplying this one-step relation by the appropriate balanced
differential composition proves (13). The creator relation (14)
is its exact adjoint-order counterpart. In its remainder the
differential expression stands on the left of the whole coefficient;
its derivative of \(W_s\), of \(A_{\rm can}\), and of the normalized
row therefore remains. In the annihilator remainder it stands on
the right. The explicit index formula (15) preserves both the
original rooted derivative and the offsite one-particle source.

The word force in this packet refers to the complete one-slice
balanced density derivative. It is not the entire four-dimensional
Ward force, which also has temporal-plaquette contributions.
The final proof states this distinction explicitly.

## 4. Actual two-arc contraction, including the reader weight

Solving the two ordered identities produces exactly the signs and
denominators in (16)–(17). I independently checked the following
identities for arbitrary positive eigenvalues and \(m>-1\):
\[
1-
\left(\frac{(1+m)\lambda_s-\lambda_r}
           {\lambda_r+(1+m)\lambda_s}\right)^2
=
\frac{4(1+m)\lambda_r\lambda_s}
     {[\lambda_r+(1+m)\lambda_s]^2},
\]
\[
\frac1{(1+m)^2}
-\left(\frac{\lambda_s}{\lambda_r+(1+m)\lambda_s}\right)^2
=
\frac{\lambda_r[\lambda_r+2(1+m)\lambda_s]}
 {(1+m)^2[\lambda_r+(1+m)\lambda_s]^2}.
\]
Their creator counterparts are obtained by exchanging the two
eigenvalues, with the creator remainder retaining its minus sign.
Every displayed right side is nonnegative. Thus the electric
multiplier has norm at most one, and the complete spatial multiplier
has norm at most \(1/(1+m)\), equal to two at the requested endpoint.

These scalar bounds apply after the complete invariant contraction,
because the multipliers depend only on the two transfer eigenvalues
and the native output block, not on the contracted site, direction
or color. Both original positive arc weights are multiplied into
each ordered-pair square. The triangle inequality is applied to
the entire four-output vector, not separately summed local norms.

The native electric upper block is the annihilation block and its
lower block is the creator block. Therefore the two different
multipliers act on \((I+\gamma_0)/2\) and
\((I-\gamma_0)/2\), respectively. The explicit full spin conversion
takes these projectors to the concurrent reader's own gamma matrix.
Consequently the multiplier commutes with
\[
 G_+I+(\partial_0^c c_1)\gamma_0.
\]
If this actual matrix is positive, precisely the same constants
hold in its weighted two-arc norm. This is not a contraction claim
for an unrelated positive spin matrix. Establishing the positivity
condition in the original interacting model remains a separate task.

The primitive powers \(t/2\) and \((N-t)/2\) follow exactly from the
two neighboring \(T\) factors already in the original mark. There
is no transport by inverse powers through either arc.

## 5. Spin dictionary and neighboring clocks

The native Clifford and charge-conjugation matrices agree with the
pinned slab source. The two displayed full spin unitaries have
determinant one; their different spatial-gamma signs are correctly
distinguished. Charge conjugation transforms by its full congruence.
No Majorana state or source output is removed, and no Pfaffian
orientation is changed.

The centered derivative of \(T(\text{electric primitive})T\) has
coefficient \((\lambda_r^2-\lambda_s^2)/2\).
Adding the native \(+3/4\) electric upper-block term, or the
\(-3/4\) lower-block term, produces precisely (19) and (20).
The balanced-density force coefficients in the two blocks coincide:
\[
 -\frac{\lambda_r^2+\lambda_s^2}{2}
 -\frac54\lambda_r\lambda_s.
\]
The spatial coefficients are
\(\lambda_r\lambda_s/2+\lambda_s^2\) for the annihilator,
and \(-\lambda_r\lambda_s/2-\lambda_r^2\) for the creator.
Their orders were checked separately.

All apparent reciprocal eigenvalues cancel in these final formulas.
Each term is a neighboring marked clock with two actual transfer
factors. The positive remaining arcs at \(N\ge36\), together with the
smooth differentiated Wilson kernels, justify their bounded marked
operators and Hilbert–Schmidt products. This is not a formal use of
an unbounded inverse transfer.

## 6. Independent replay

The exact command actually exercised was
```text
python science-next/actual_signed_face/output/verify_complete_density_transfer_identity.py --source-cache science-next/actual_signed_face/inputs/transfer_identity --output science-next/november_relative_bridge/review/complete_density_transfer_independent_replay.json
```

Its source cache was explicitly audited at
`science-next/actual_signed_face/inputs/transfer_identity`.
All eight files were compared byte for byte with this review's fresh
source readbacks before the replay.

The final proof supplies a portable GitHub CLI recipe for the eight
immutable blob endpoints, decodes their full base64 contents, and
checks byte length, SHA256 and Git-blob SHA1 before writing the named
cache files. Its explicit repo-directory command uses
`--source-cache source-cache-complete-density`. The verifier now
requires that argument and has no scratch default. I audited this
retrieval recipe; this independent execution used the already
populated, separately fetched and verified cache described above.

Result: **PASS, 3,144 exact assertions**.
The final independent replay receipt is byte-identical to the final
author receipt with the SHA256 bound above. The final portability
edit changes the source-cache command and its required argument;
it changes no scientific formula or verification identity.

| Group | Assertions |
|---|---:|
| Source pins | 24 |
| Complete six-mode CAR | 72 |
| Full noncommuting Gaussian | 24 |
| Ordered transfer algebra | 2,179 |
| Spin frames and readers | 26 |
| Both-arc weighted inequalities | 816 |
| Clock polynomial identities | 3 |

The full Gaussian fixture retains all 64 occupation states and all
twelve annihilation/creation rows, with nonreal pairing and a
noncommuting number matrix. The separate ordered-algebra fixture
retains all 64 states over three algebra positions, dimension 192,
and checks 192 occupied-mode pairs in both orders. It is explicitly
not a Haar discretization or a replacement gauge ensemble.

The finite spectral fixtures are checks of the exact algebra. The
all-eigenvalue inequalities follow from the positive rational
defect identities above and the analytic proof, rather than from
sampling their finite list of eigenvalues.

## 7. Precise remaining microscopic sign requirement

The exact one-step estimate controls a complete changed source at
its actual marked location, which is stronger than a local coefficient
bound followed by unsupported inverse-arc transport. Its coefficient
two is not a smallness estimate.

To use the original reader-weighted sign identity, the interacting
theory still requires
\[
 G_+>|\partial_0^c c_1|
\]
and, in that same positive weight, a strict bound of the entire
\[
 \partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)
\]
against \(\partial_0^c\chi\). The new electric formula retains the
balanced density-force terms, their complete spatial
\(W_s/A_{\rm can}\) remainders, and all neighboring clocks.
The complete magnetic residual must be combined with those terms
before a cancellation or a small bound is asserted. In particular
\(W_s\) is nonzero on flat links at nonzero momentum, so a
plaquette-energy estimate alone cannot replace that source.

The accepted outer-cut full-density coercivity theorem concerns an
additional electric primitive acting on already propagated current
columns. It does not move the marked spatial or density-force
columns in this packet to that cut. No such unproved comparison is
used in this review.

These are the specific remaining original microscopic estimates;
no new auxiliary model or changed scoring criterion is introduced.
