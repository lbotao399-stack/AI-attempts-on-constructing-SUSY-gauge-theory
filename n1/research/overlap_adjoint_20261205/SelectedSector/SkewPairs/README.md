# Pairing in the ordered Gram basis

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/93f14057533e00d06dc1f8d519e109911c885e02) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6ace8de9204f205efccd935fbcfd186bb8493609) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Let $A$ be a complex skew matrix in even dimension, with $A^\dagger A$ diagonal and its real diagonal entries in nondecreasing order. [Normal](Normal.lean) constructs a unitary matrix $T$ commuting with this same diagonal such that $T^{\mathsf T} A T$ has nonzero entries only within successive pairs of coordinates. The proof permits a nullspace and arbitrary multiplicities.

[Rotation](Rotation.lean) uses

$$
 AA^\dagger=(A^\dagger A)^{\mathsf T}=A^\dagger A,
 \qquad (AA^\dagger) A=A(A^\dagger A).
$$

A nonzero entry therefore connects equal diagonal values. A unitary acting within one equal-value space can concentrate the first row in the partner coordinate while fixing the first coordinate.

[Complement](Complement.lean) proves the two smallest diagonal entries agree. A simple minimum would force the first row to vanish and leave an odd skew complement with positive definite Gram matrix. Its determinant would have to be both zero and nonzero. After the rotation, skew symmetry and equality of the squared row norms force the partner to have no other entries. Deleting the two coordinates keeps the exact remaining Gram diagonal. Induction gives the required unitary.

This supplies the paired coordinates for the ordered Majorana source calculation. No regularity of the unitary as the gauge field varies is asserted. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SkewPairs
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,079 upstream and 3 local modules use 128 library imports. Replay counted 21,538 constants, 8,564 named roots including 36 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `a59986e6a66ac46502b2fdef7be66b01d10154964728d9512aff7a88c2a48c4a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
