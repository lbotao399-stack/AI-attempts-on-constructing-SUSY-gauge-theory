# Differentiated compulsory seed products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e93eb69c02f0c05f2b04b28a3f0a6d6536a72a06) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bb736a2f751ef6557f430d704f8d230c33f596b9) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The calculation covers the seed part of (12.8), before integration. It uses the original (11.5) exponent on surviving samples and the fixed-order polynomial allowance in §12.

## The derivative at a vanishing factor

Write the compulsory coefficient as its profile-free value at the centre times the moving adjustments. Their reverse exponential shifts recover the profile-free value at a nearby parameter, with no division by any cutoff or likelihood. The centre estimate therefore holds on the closure of the nonzero set. Off that closure the entire product vanishes in a neighborhood, so all its derivatives vanish. [Support](Support.lean) and [Paid](Paid.lean) implement this argument with the original frozen and likelihood factors.

For the fundamental matrix exponential, differentiating the doubling identity and using unitarity gives
$$
 \|D\exp_{2X}(V)\|\le\|D\exp_X(V)\|\le\|V\|.
$$
The second inequality follows by dyadic subdivision and continuity at zero. [Volume](Volume.lean) applies the resulting Lie-ball inclusion to the actual linear volume factor. [Haar](Haar.lean) obtains the normalized probability-Haar bound, vanishing first derivative at zero and a compact smooth extension agreeing on a collar of the broad chart. [Noise](Noise.lean) uses four real entries of the compact group matrix to remove the apparent chord singularity. [Conditions](Conditions.lean) recovers the local seed thresholds, coverage implications and chart admissibility on surviving samples.

## Count and fixed-order absorption

At one coarse site the profile count is at most \(41L^4+9\). It includes the two separate regular-link profiles and every suppressed coverage query. Let \(n_f,n_b,n_c,n_k,n_a\) bound the five parent incidences in one channel. With \(h\) channels and \(m=|S_f|+|S_n|+|\operatorname{Bad}(V)|\), the complete mandatory count is at most
$$
 4(1000r+1)^4m\left[h(n_f+n_b+3n_c+n_k+2n_a)+49L^4+18\right].
$$
[Late](Late.lean) gives one delay for fixed post-block data, order \(N\ge1\), power \(q+2\) and incidence constants. [Trade](Trade.lean) preserves the moving local integrable envelope. [Actual](Actual.lean) proves, for \(0\le k\le N\),
$$
 \|D^k B_{\rm total}(z)\|
 \le \left[Z\left(1+\sum_i z_i^2\right)\right]^k
 \exp\!\left[-\frac{\delta c}{4}(t/g)^2m\right].
$$
Here \(\delta\le\operatorname{Re}(\beta g^2)\), \(c\) is the seed reserve and \(Z\) is the supplied residual direction scale. The two extra powers of \(1/g\) come from the physical action. The argument includes the empty seed list.

## Scope

The moving extensions register the five original profile families on each supplied sample. The held fine field, predictor, suppressed sites, scale and tags stay fixed. Row and profile velocities must obey the stated \(g^{-q} Z\) bounds. The paired logarithms need the displayed exponent jets. Geometry, parent incidence, smooth extensions, measurability and the physical row bounds are inputs. ReadAt and the inner and outer Energy bounds are used on the intact sector. Identification with all actual fields, incoming supports, branches, direction weights, histories and the common return map remains open. This theorem does not give the integrated hierarchy (12.9) or change a U1 grade.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedJets
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,462 upstream and 40 local modules use 101 library imports. Replay counted 12,407 constants, 5,834 named roots including 124 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `4665bd3ae91decb212327987a14b9e05f3a506a93243af25d374f518387ae4f8`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
