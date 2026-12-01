# Independent review of the normalized history and signed flat-terminal bounds

Human operator: **Li Botao**. Independent AI reviewer: **ChatGPT, GPT-6 Astra Pro**, separately tasked worker `/root/quartic_full_space_review`. Author of the reviewed proofs: the coordinating GPT-6 Astra Pro agent. Date: **24 November 2026, Pacific date**. This is an AI mathematical and scope review, not external human refereeing or formal verification.

**Decision: accept the stated finite-group, fixed-volume reference results.** The complete compact normalizers, all original paths and gauge fields, the full Majorana Pfaffian, and every source degree are retained. The claims do not complete C14 or C15. The additional bound with linear dependence on group length was contributed by this reviewer and checked and incorporated by the coordinating author; its authorship is distinct from this review of the author's remaining proof.

## 1. Exact artifacts inspected

The following Git blob identities are calculated from the complete file bytes, using the ordinary Git blob header:

| Artifact | Reviewed Git blob |
|---|---|
| `grouped_history_complement.md` | `1a8c3ae8c26ab2b3ebcdd6bb74a28cb717da6775` |
| `signed_flat_terminal_history.md` | `b8c87287c1b823318bc032c92e5e1958da97e252` |
| `verify_grouped_history_bounds.py` | `3e6513f7fc6e741abaa8f494e504bf689fbae73c` |
| `grouped_history_certificate.json` | `e4e6cd561ca68d2a642c1cd41bfc27dee841d8b1` |
| Independent `verify_nested_history_frames.py` | `d4fa1672d1cf51aad3fdc0f03bfc02badde2b7bb` |
| Independent `nested_history_frames_certificate.json` | `6ec092aaf44ef16718c0261a9e2d80730031400c` |

The first four artifacts were inspected in `continue45_history/`; this review and the last two were written in `continue45_sources/`. The intended publication keeps the review and finite replay with the mathematical packet. No remote branch or issue was changed by this reviewer.

I read the pinned complete history coercivity at `44cb51e63b4aa93699708c6d999fc589025ec88a`, the original averaged compact coercivity at `dc83e119eb1fd5ed4f85ca69f6e56087546cc824` (blob `1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d`), the constant-curvature nested-forest proof at `e27bc520247e9b16d5e4d74d503b0c3f41e6364c` (blob `bbdd0a295db2d8dd126ed8036968e21a807462da`), and PR82's complete fermion reference and source inequalities at `e51bd277c53871d6c9575017e9c8592c8a33c8f2`. The relevant reference-normalizer blob is `ccab22259bd5e3195a6250bad32fb61fb17bb869`; its complete-source interface blob is `a1280b7aa41a4f4e7b89d54a992902e57d4935fe`.

## 2. Full compact barrier and both normalizations

The imported complete history inequality gives exactly
\[
C=27^4\,48\cdot448\,(189\sqrt2/2)^2
=204111709788672,
\qquad 28C+1=5715127874082817.
\]
The actual averaged-edge estimate is
\(\|U_{i+1,e}-T_e(U_i)\|^2\le4d_e+V_g\), with
\(\sum_e d_e\le7S_W(U_i)\).
Combining it with the history inequality gives the stated barrier
\(c\varepsilon^2/(28C+1)\) for a failed link test. A failed initial plaquette costs \(2c\varepsilon^2\), which is stronger. These are the fundamental-representation tests actually used by the grouped fermion domain; an adjoint-only condition has not been substituted.

For a full link ball of Pauli radius \(g\), the exact normalized Haar mass is
\[
\frac{2}{\pi}\int_0^{g/2}\sin^2u\,du
=\frac{g-\sin g}{2\pi}
\ge\frac{g^3}{3\pi^3}.
\]
Every fine plaquette on the identity ball has chord at most \(2g\); summing the actual \(6V_0\) plaquettes gives \(S_j^+\le48C_{\rm gauge}V_0g^2\). The common-path kernel normalization satisfies
\(K_0^{-1}=\int\exp[-4(1-\operatorname{Tr}W/2)/g^2]dW\).
The same link ball gives \(K_0\le e^{1/2}3\pi^3g^{-3}\). No asymptotic expression for the Haar integral is used.

The exact numbers of outgoing kernel edges and integrated conditional links are respectively
\[
\sum_{i=1}^k4V_i=\frac{V_0-V_k}{20},
\qquad
\sum_{i=0}^{k-1}4V_i=\frac{81(V_0-V_k)}{20}.
\]
Thus the unconditional inverse power of \(g\) is
\((243V_0-3V_k)/20\), and the conditional power is
\(243(V_0-V_k)/20\). All multiplicities on periodic tori remain in these sums.

For the full history, integrating the normalized kernels in reverse order gives exactly \(Z_{\rm gauge}\), not an independent-link estimate for that denominator. At a fixed terminal argument every common factor \(K_0\) cancels between numerator and denominator. A ball around the full nested staircase has fine Wilson action at most
\(2\cdot9^kS_W(U_k)+96V_0g^2\).
The root--line--root word has at most nineteen link occurrences, and its varying output adds at most one; the path-to-output chord is therefore at most \(10g\), giving \(V_g\le200g^2\). This verifies every term in the displayed conditional normalizer.

The conditional estimate consequently requires the stated total-energy test
\(S_W(U_k)\le b_\varepsilon/(4C_{\rm gauge}9^k)\).
A volume-independent local plaquette condition does not supply this test. The proof correctly preserves that limitation. Its two explicit coupling thresholds follow by multiplying the logarithm bound by \(g^2\); the powers \(2/3\) and the factors two and four are correct.

## 3. Compatible nested gauge frames and full fine-link distance

This is the main point requiring an explicit check. First fix a fine forest with the gauge rotation equal to identity at every parent root. When a parent forest is subsequently fixed, lift that parent gauge change constantly on each of its child cells. An interior child link has the same lifted rotation at both ends. Hence an already fixed child forest link stays equal to identity.

A boundary child link has the parent rotations at the two endpoints of its parent link. The staircase is therefore exactly covariant under this lifted change. In the identity
\[
U_i=E(U_{i+1})\exp(iw_i\cdot\sigma/2),
\]
the relative factor is changed only by conjugation with the parent rotation at its right endpoint. Its fundamental chord from identity is unchanged. Repeating this operation through the hierarchy preserves every earlier forest and fixes the prescribed terminal field, since the final root rotations are identity. The resulting fine gauge transformation is periodic and leaves the original thermal spin structure unchanged.

In these compatible frames, an interior staircase link is identity and a boundary staircase link is its one parent link. Recursion therefore writes a fine link as its prescribed nested staircase link multiplied by at most one relative factor from each ancestor level, with any reordered factors unitarily conjugated. The full telescoping inequality gives
\[
\sup_e\|U'_{0,e}-E^k(U_k)_e\|
\le\sum_{i=0}^{k-1}\sup_e
\|I-e^{iw_{i,e}\cdot\sigma/2}\|
\le\sqrt{\frac{kC_k}{c}}\,E^{1/2}.
\]
No root holonomy is set to identity in this argument. All gauge-orbit integrations keep their original normalized Haar factors.

The added bound (7a) is also valid. Apply the exact one-step compact inequality at every level:
\[
\sum_{e\ {\rm nonforest}}
\|I-e^{iw_{i,e}\cdot\sigma/2}\|^2
\le1704\left[S_W(U_i)+\sum_eV_g(U_{i+1,e},U_i)\right].
\]
Each bracket is at most \(C\) times the explicit sum \(S_W(U_0)+\sum_{s=1}^k\sum_eV_g(U_{s,e},U_{s-1})\), because \(C\ge1\). These are the actual normalized-kernel potentials. The complete physical scalar energy is at least \(c\) times that sum. Summing over the \(k\) levels gives \(1704kC E/c\). Thus taking the minimum with the older nested constant is justified. The exact arithmetic is
\[
1704C=347806353479897088,
\qquad
1704\cdot64C=22259606622713413632.
\]
The same fixed-history inequality passes to the normalized-kernel classical limit at fixed finite group and volume. This does not assert a uniform convergence rate as the group size or volume grows.

## 4. Complete winding matrix and signed Pfaffian

For each integer-cover displacement, the complete spinor coefficient has norm at most \(4e^{-\sigma|r|_1}\). A single adjoint link changes by at most twice its fundamental chord. Telescoping a path of length \(|r|_1\), averaging all twenty-four path orders, and summing every winding therefore gives both complete row and column bounds
\[
8\sum_{r\in\mathbb Z^4}|r|_1e^{-\sigma|r|_1}
\sup_e\|U'_{0,e}-E^k(U_k)_e\|.
\]
Schur's inequality gives exactly the claimed \(8S_1(e^{-\sigma})\) operator constant. There is no extra factor twenty-four: the original kernel contains the normalized average over those paths. The sum is taken before quotient identifications, so windings and coincident images have their full multiplicity.

At a flat terminal argument, the staircase retains the same temporal holonomy. The stipulated quaternion angle \(\pi/4\) from a center leaves all adjoint phases within \(\pi/2\); antiperiodicity gives \(|p_0|\ge\pi/(2N_0)\) on the starting torus. PR82's real-part estimate and the stated mass band therefore yield the full singular-value lower bound \((54N_0^2)^{-1}\), with all momentum, spinor and color blocks present. Its oriented flat Pfaffian is at least \(p_{\rm flat}\).

The interpolated complete skew matrices have norm at most \(M\). The full Pfaffian cofactor inequality gives the coefficient
\(8nM^{n-1}S_1\sqrt{kC_k/c}\) multiplying \(E^{1/2}\), with no physical inverse at a zero. Gauge covariance identifies the two gauge-frame descriptions of the oriented Pfaffian.

The scalar conditional energy-tail bound keeps the exact denominator and every \(K_0\) factor. Its compact maximum is
\[
48C_{\rm gauge}V_0+\frac25(V_0-V_k),
\]
since every kernel potential is at most eight. The split at \(E=g\), together with \(e^{-1/(2g)}\le2g\) and \(g\le\sqrt g\), gives precisely the displayed \(\sqrt g\) moment. Substituting the stated coupling threshold in the Pfaffian error gives exactly \(p_{\rm flat}/2\). If the actual flat value is larger than its lower bound, the signed ratio decreases; using its lower bound is therefore legitimate. Both the signed normalizer and the bound three for its absolute-to-signed ratio follow.

## 5. Full sources and exact scope

The source estimates use complementary Pfaffians of the full \(12V_0\)-generator Gaussian at row radius \(M^{-1/2}\). The bound \(M^n\|P\|\) applies to every source coefficient, including the empty coefficient and full saturation. A source coefficient is never divided by the vacuum Pfaffian on an individual field. After the positive scalar integration, the source-weighted bad-history amplitude is bounded by the displayed event probability times \(M^nB_{\rm source}/z\), or \(2M^nB_{\rm source}/p_{\rm flat}\) in the flat-terminal conditional theorem. The interaction tests and the additional factors \(2e^v\) have the correct constants.

These theorems concern a complete quadratic reference and, in the conditional signed result, a flat prescribed terminal gauge field with the stated temporal holonomy. They are uniform in the starting free-family depth at fixed starting torus and fixed group. The physical critical trajectory, actual generated complete interaction/source norms, uniform local support bounds, and the whole permitted curved terminal domain are not proved. The marginal after complete fermion integration is distinct from the retained-fermion scalar body at zero field; its nonvanishing logarithm is not obtained here.

## 6. Exact replays performed

I executed:

```sh
python3 -I -B continue45_history/verify_grouped_history_bounds.py
python3 -I -B continue45_sources/verify_nested_history_frames.py
```

Both passed. The author's replay evaluates all **26,568** actual ordered path products and **39,852** plaquettes of its declared noncommuting test fields, retains a separately checked canceled 81-path mean, and checks the exact Haar and normalization arithmetic. These are finite identities, not a numerical probability estimate.

The separate frame replay checks all **26,244** fine links on the \(9^4\) torus, all **324** intermediate links on the \(3^4\) torus, and all **four** retained terminal links. It reconstructs arbitrary noncommuting relative fields, applies independent nested gauge changes, computes the actual increasing-coordinate forest gauges, and restores both complete fields exactly. Every fine relative factor undergoes the predicted right-endpoint conjugation: **26,244** exact tests. All **6,480** fine forest links and **80** intermediate forest links remain fixed; the terminal holonomies are unchanged. This independently checks the finite content of the frame induction used above.

The mathematical and scope review accepts the packet with the precise limitations already stated. No milestone completion or score change follows from this acceptance.
