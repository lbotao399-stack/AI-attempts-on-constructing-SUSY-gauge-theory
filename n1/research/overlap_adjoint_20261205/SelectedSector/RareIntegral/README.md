# Nonlinear principal and companion integrals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/adea24020e0b0fc99e9f30a51d9ff9fa89d3fe07) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/99a93f6b4d4c5fd79c2f1dc5b131c4c8656eeb07) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For a finite protected plan the split in (11.6) occurs inside the exponent. Write \(z\) for the bounded coefficient at the held inputs, \(P\) for the hard-protector product and \(\theta\) for the interior product. On a remote exponential the principal and companion are
$$
  e^{-zP\theta}-1,\qquad e^{-zP}-e^{-zP\theta}.
$$
The remoteness test uses the declared query against all blocked sets. Direct factors and blocked exponentials remain raw. A surviving blocked exponential identifies an incident obstruction.

## Exact split and derivatives

Take \(R>0\) equal to one thirty-second of the common noise scale. The principal profile has plateau through \(4R\) and is zero from \(16R\). The rare profile has plateau through \(R\) and is zero from \(2R\). Its closed support has a neighborhood inside the principal plateau. The profiles use the entire three-colour block. The ordered first-exit identity of §11.1(5) therefore applies to the companion, including an empty guard list. Each displacement and every current noise block, held or free, uses the same return map.

For \(\lVert P\rVert\le1\), factor the exponential difference into an exponential times the difference on the remaining segment. The two prices are \(\theta\lVert z\rVert e^{\lVert z\rVert}\) and \((1-\theta)\lVert z\rVert e^{\lVert z\rVert}\). They sum to the original value price. Across \(d\) occurrences, one with \(k\) guards receives the extra fraction \(1/((d+1)(k+2))\) for each of its \(k+2\) branches. This supplies a positive-order budget even when the branch value vanishes. All branch choices together cost at most
$$
  (1+1/(d+1))^d \le \exp(1)
$$
times the unsplit coefficient bill. Only the derivative rates carry list-size powers.

## Physical event fibers

The coefficients supply the old-event implication. For any newly represented edge, failure of its event implies a germ of zero. Every nonzero centered jet therefore requires the distinct union of old and selected physical edges. Grouping by the set of fresh edges gives both the aggregate of absolute jet integrals and the sum of the norms of the signed derivatives, with one Gaussian price per fiber.

For a mark \(e^{\mu}\) per fresh edge, summing all choices additionally multiplies the old-event price by
$$
 \exp\left(\lvert\mathrm{guards}\setminus\mathrm{old}\rvert
        \exp\left(\mu+3/8-R^2/(16K)\right)\right)
$$
when \(K>0\). Here \(K\) is the common covariance ceiling. Repeated uses of the same edge retain their ordered occurrences and incur the event only once. The exact identity between the signed physical integral and the sum of the branches holds on an ordered neighborhood. Reassembly of the actual nested derivatives follows.

The good-domain identification needs complete guard reads, agreement of the indicated coefficient on that domain and its displacement margin. The algebraic split works on any supplied lists. The declared queries, actual tests, chart scale, central measurability, old-event implication, exponential ceilings, joint bill and admitted comparison data remain explicit. This establishes no full physical E registration, symmetry averaging, unheld smooth principal E calculation, seed bound, (12.9), all-stage RG or score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RareIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,401 upstream and 29 local modules use 101 library imports. Replay counted 11,614 constants, 5,581 named roots including 120 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `9b850ad5d00ec9e273343c064b44d9eaec35730c9b61fcd7dd0cd6676be2ebae`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
