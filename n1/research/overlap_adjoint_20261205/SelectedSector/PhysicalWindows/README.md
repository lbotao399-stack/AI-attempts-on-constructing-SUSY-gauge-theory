# The physical column windows and the completed Gram bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9401e1ac2f33a6e455c1a1c3d541d977aa28c7a1) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a353c93a1763effdb43612c668f96c51f555aa75) · [Internal AI review](REVIEW.md).

[November (8.35)–(8.37), (10.15)–(10.23)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Signed axial paths](../../../post100_actual_physical_source74_20261230/B1/OriginalActualNativeSignedRootedPredictor851.lean) · [Generated patch](../../../post100_actual_physical_source75_20261230/B1/OriginalActualNativeGeneratedFlatGap851.lean) · [Window jets](../WindowJets/README.md).

## Selected rows

The [parent test](Parents.lean) uses all possible link arguments before evaluation. [Restriction](Restriction.lean) discards a row only when its action on the active projection vanishes. [Scalar](Scalar.lean) keeps the constant squared norm at the held offset, including the unselected part. Tree exclusion and both endpoints of each non-tree input are tested in [Flags](Flags.lean) and [Clear](Clear.lean).

On the [doubled torus](Midpoint.lean) the axes shift the displacement by at most one. For [midpoint distance](Physical.lean) in coarse units and the projected cell distance $d_L$, the physical column window is the closed midpoint ball of radius $r/20$. Outside it, for $r\ge100$,

$$
r/20<d_{\mathrm{mid}}<d_L+1,\qquad d_L>r/20-1\ge r/25.
$$

The [exterior estimate](Exterior.lean) uses the same shell sum on every period. All three colors enter together.

## Local reconstruction

In [Stencil](Stencil.lean), $B$ bounds the axial offsets. The lengths $K_t,K_f,K_c$ bound the tree walk, the frame paths and the connectors. The signed inverse step uses the preceding positive link. In [Tree](Tree.lean), [Count](Count.lean) and [Patch](Patch.lean) the constants are

$$
\begin{aligned}
\mathrm{expense}&=4B(K_t+4K_f+K_c),\\
\mathrm{faceCount}&=16B(B+1)^4,\\
\mathrm{cost}&=2+2\,\mathrm{expense}^2\,\mathrm{faceCount}.
\end{aligned}
$$

The [comparison](Mixture.lean) at fine radius $R$ uses a linear combination of rows of squared coefficient norm at most $A^2$ and an entry error at most $Dt$ inside, zero outside. For the [incidence bound](Incidence.lean) $\mathrm{multiplicity}(R)=12(2R+1)^4$, [Delay](Delay.lean) and [Lower](Lower.lean) give

$$
\begin{aligned}
0\le t&\le \frac{1}{1+4\,\mathrm{cost}\,D^2\,\mathrm{multiplicity}(R)^2},\\
PL^*LP+I-P&\ge
\frac{I}{2+4\,\mathrm{cost}\,A^2\,\mathrm{multiplicity}(R)} .
\end{aligned}
$$

The second incidence factor occurs in the squared error. The lower bound applies to the whole completed Gram.

[Chain](Chain.lean) supplies `WindowJets.Native` at one chart from the prescribed patches, potential support, selected raw row prices and derivatives, frozen derivatives, copied motion and numerical scale and window hypotheses. The physical realization of the patches, coefficient estimates and common history remain open at this stage. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PhysicalWindows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and empty-stage trust-zero replay agreed on 663 frozen and 39 local modules, 6,834 constants and 2,898 named roots including 150 local. Both skipped 36 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `140f9bc82748892f4495298251c62ef11332d363babba73006f3679c3180c0db`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
