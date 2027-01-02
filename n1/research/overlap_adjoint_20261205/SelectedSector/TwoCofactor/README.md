# The ordered cofactor on the opposite Weyl spaces

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7593f6bac46cb5ca8a732679be283416ef90b1aa) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dca635b05228d27d0297dc134551059960aeb7df) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the actual ordered Majorana word on gauge support. For a complex skew matrix $A$ of positive even size, [Field](Field.lean) proves the two-row cofactor identity

$$
 W_A(f,gA)=(f\cdot g)\operatorname{Pf}(A).
$$

Here the dot is the bilinear row pairing without conjugation. The transvection $1+v(v^T A)$ preserves the skew form and has determinant one. Invariance implies vanishing on $f\cdot v=0$. Bilinearity makes the diagonal values equal, and their trace fixes the Pfaffian with the original sign. This applies to the actual $A=CD_m$ at every mass, including singular $A$.

At zero mass let $D$ denote the overlap, $C$ the charge form, $\Gamma$ the grading and $P$ the orthogonal projection onto the kernel of $D$. For even side, [Kernel](Kernel.lean) proves that $1-P+\Gamma P$ preserves $C$ and $CD$ and has determinant one. The two-row word with $f\Gamma=f$ and $g\Gamma=-g$ therefore vanishes on replacing $g$ by $gP$.

[Spectrum](Spectrum.lean) applies the cofactor identity on the complement. Write $L=D^\dagger D$ and $L^+$ for the reciprocal on positive eigenvalues and zero at zero. The surviving opposite-chirality word satisfies

$$
 W_{CD}(f,g)=\operatorname{Pf}(CD)\,f\cdot(gB),\qquad
 B=L^+(D^\dagger-L)C^\dagger .
$$

In particular this word is zero on every singular field in the gauge support. The operator satisfies

$$
 \Gamma B=-B\Gamma,\qquad BB^\dagger=L^+(1-L),\qquad
 p(L)B=Bp(L)^T
$$

for every real spectral multiplier $p$. No division by the vacuum, invertibility assumption or estimate uniform in the spacing enters. This statement concerns the specified two chiralities. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/TwoCofactor
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,093 upstream and 3 local modules use 128 library imports. Replay counted 22,461 constants, 8,739 named roots including 54 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d58fff48b0c6f7743ff6e234383f6f76aa0a2688fe772c24e694faeee90254cc`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
