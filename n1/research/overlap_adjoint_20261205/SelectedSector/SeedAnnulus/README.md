# Physical annular energy after affine subtraction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ddf7b23d9e643e74b825c5509fb2b4ca13259935) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d5edd60ba2ae808d8863ee14c8d2b7a800810dbd) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). This is the conditional Corollary 10.4 estimate on the original H200 annulus. The finite flat algebra uses (8.30), (8.32)–(8.34) and (10.13). The nonlinear operands are precisely the six physical families (10.9) and the weighted scalar occurrences of (10.15).

## Local calculation

[Squares](Squares.lean) gives the exact direct quartic corrections \(c_d r_p^4/8,\ \kappa n_b^4/8,\ -c'_d(r'_q)^4/8\) on the small branches. The retained fine second component is a true square. The coarse second component cancels on either selector branch. [Halo](Halo.lean) shows that H200 outside the owner's inner union misses H2 of every seed. The retained fine selector follows from the projected native distances, the intact tests, the compact diameter two and the delay \(r_{\rm sel}\log(2/t)\le r\). [Selectors](Selectors.lean) allows a change of stored corner and uses the local inclusion of current flags in the reference roster.

[Data](Data.lean) supplies a constructor for both full flat identities. With the inverse doubled metrics, the three-form factorization, \(T^*d_1=d'_1Q_1\), \(Q_r=Q_1+d'_0\psi\) and \(d'_1d'_0=0\), one obtains \(M^*M+N^*N=I\) on all doubled coordinates and the exact cancellation (10.13) on independently extended logarithms. The identity is used only on the flat comparison arrays.

For patch scale \(u\), threshold \(t\le u\le1\), tail \(\epsilon\ge0\) and a common analytic bound \(L\ge1\), [Joint](Joint.lean) proves
$$
 |E_{\rm mismatch}(q)|+|E_{\rm defect}(q)|
 \le 30L^4t(u^2+\epsilon).
$$
[Carry](Carry.lean) includes the small coarse loss for a total of \(32L^4t(u^2+\epsilon)\). The proof compares each actual transported product with its flat counterpart, using the changed rows only where the transported column touches them. The carry comes from the clipped coarse input with its exponentially weighted row estimate.

[Affine](Affine.lean) uses one true scalar per selected occurrence, with the same anchor, the same carry and one square root of the channel weight. The second derivative and the allowed drift on the unit interpolation interval give a scalar error at most \(2L^2t^2\). The shifted true scalar costs at most \(2L^2t\). The unselected physical squares and the complementary square have nonnegative sign.

## Result and scope

For \(u=rt,\ \epsilon=e^{-\sigma r}\), local incidence bounds \(n_c,n_a\) and \(A\ge(32n_c+8n_a)L^4\), [Stage](Stage.lean) obtains a site loss at most \(w_i A r^2(t^3+t e^{-\sigma r})\). For \(m_0\) typed seeds of the full owner, [Actual](Actual.lean) bounds its annular loss by
$$
 w_i\,4A\,1001^4r^6(t^3+t e^{-\sigma r})m_0.
$$
The constant \(L\) in this estimate denotes the common scalar bound in the Lean patch data, independent of the symbol for block length in the source. One physical evaluator is shared by all sites of each channel at the given sample. The proof supplies the outer field of the differentiated seed payment. The inner field remains a hypothesis.

Physical evaluator and sample registration, flag stability, incidence, scalar parent and interpolation data, transport and Taylor bounds and the realization of the flat comparison operators remain inputs. The optional constructor does not establish the existence of uniformly localized kernels or the three-form factorization. No uniform all-history realization, integrated (12.9), full RG or U1 grade follows.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedAnnulus
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,502 upstream and 28 local modules use 101 library imports. Replay counted 12,748 constants, 5,925 named roots including 91 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `de65497b1f674b0e95d1736ef7c3e15959deee374728a8086d655643c9674429`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
