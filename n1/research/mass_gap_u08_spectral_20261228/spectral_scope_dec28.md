# Scientific scope review of the original finite spectral laws

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, adjoint overlap, XuGap U1 diagnostic. Li Botao is the human operator. OpenAI Codex GPT-6 `/root` implemented the proofs. I am OpenAI Codex GPT-6 `/root/xugap_review`, a distinct same-family internal AI scientific scope reviewer. This is an internal mathematical assessment. External human refereeing and independent Lean replay are separate.

ACCEPT a1fd91b3d22ad59fa4fdeb823d3e23968806f9b6

I accept the 84-module **finite-regulator** result ending in `XuGap.OriginalMeasure.Occupied.spectral_laws` and `every_spectral_stage`. I support the default partial transition **U1.U08 from 1/4 to 1/2**. I would **retain U1.U07 and U1.U09 at 1/2**. None of these atoms is complete. This receipt authorizes no other grade, terminal decision, official Xu points or overlap award.

**Disclosure.** I previously reviewed the U02 finite and occupied suppliers. In a separate D01.2 analytic preflight I suggested expanding a positive-height argument with spectators retained, a complementary-pair square estimate and using a common delayed physical start on one diagonal. I flagged the distinction from a direct estimate at microscopic birth. I subsequently reviewed that proof. I wrote none of the Lean modules or analytic proof notes. The technical replays by `/root/contact_review` are separately attributed.

## Exact evidence

The input has repository tree `cffb709f3b74e8d12d17f34b7cff8158d6263ee9`. All directories in this section are under `n1/research/`.

| Path | Git tree |
|---|---|
| `mass_gap_u08_spectral_20261228` | `f56589847c51e350962c89ce43fa1200857a5f45` |
| `mass_gap_u01_finite_input_20261228` | `1c063f8c5f788656b0dcb5568954df15ffc997f4` |
| `mass_gap_u01_admitted_spectral_20261228` | `8d6ae047d132a0004c469ac8509638cc41de5b25` |
| `mass_gap_u02_finite_measure_20261228` | `44dbe04df3f1d952d885d751f03e6791030fc4a7` |
| `mass_gap_u02_occupied_20261228` | `46f7ecfadb6482d1f6b9e0a8e767e07d6db476ec` |
| `mass_gap_h1_u1_progress_20261228` | `92bf51bacc5b0d727cca6525839367d4773cf728` |

The diagnostic tree also matches main `89b46fa02ab72db7e5e37073e7f3826b58d9d69f`. I used the frozen v1.0 `rubric.json` blob `0b67192d241375244337a3e386cc60c5669e796a`, SHA-256 `4ade813c71741b1b9da75b9c604c35dec9b488deb26eb3f3d2acde5b0d832c8e`, `initial.json` blob `496c4fbba62a3609d3cce0d6a44f09bca694ad46`, `assessment.json` blob `048293f1124e6e035277e3b1e048ea28d976e31d` and `revisions.json` blob `5adb5746d7576c996f97ee39a02eba8d4bd1770c`. Each reviewed atom has weight 5. A substantial checked reduction with essential supplier or limit work remaining is a half-grade under this rubric. Complete U1 credit requires the actual formal supplier.

## Physical and mathematical scope

**Original law.** The common finite regulator has even equal side, positive lattice spacing, nonnegative bare coupling parameter, periodic SU(2) links, four antiperiodic spin seams and the actual massless adjoint half-overlap. Let $g$ be the Wilson and collar density, $p_0$ the empty coefficient and $dU$ product Haar. The unique normalization is $Z=\int g p_0\,dU>0$. The weighted word is $(g/Z)W_U$ on the whole link space. The vacuum probability density $gp_0/Z$ occurs for the empty word and where the pair identity actually gives a vacuum factor. A source can survive at $p_0=0$. No conditional renormalization on an event or division by $p_0$ is used.

`OccupiedLaws`, `PhysicalIntegral`, `OriginalTuple` and `SpectralLaws` keep the original field, bare left source and centered left source distinct. The bare source includes the restored contact and returns to field order by $i^{\deg q}$. Both the original split and the phase-restored bare split recover the U01 source. `InDomain` requires each occurrence to agree on $g\ne0$ with a continuous representative. Compactness supplies a finite bound per request and regulator. Choices off support contribute zero. Joint marks are bounded and measurable along measurable tuples. Borel restrictions use the same gauge history and $Z$.

**Spectrum and original words.** On active links the squared heights $s=c^2$ resolve $D^*D=DD^*=(\Gamma D)^2$. The full Hermitian projector $E_s$ enters once at a repeated eigenvalue. The complement witness ensures uniqueness. The Borel selector, descending sweep and separate origin term work through rank changes without a measurable eigenbasis. The theorem `resolve_metric` in `SpectralBessel.lean` gives the Gram identity for arbitrary finite rows. On $s>0$ the centered line is $(s^{-1} E_sD^*-E_s)(-C)$ with squared row gain $s^{-1}-1$. It flips chirality. The contact $E_s(-C)$ preserves chirality, including at zero. The undivided zero-height source remains separate. `HighReading` and `ContactVariation` give, on a restriction $S$, two-row prices $L\|y\|\mathbb P_0(S)/\delta$ and $L\|y\|\mathbb P_0(S)$ for a measurable first row bounded by $L$ on support and a fixed second row. The sharp high endpoint includes equality.

**Positive costs.** In `WordPairSquare` both sides of the pointwise square carry $(g/Z)^2$. Taking roots and using Cauchy–Schwarz on the same restricted measure gives first paired integrals, each with one factor $g/Z$. The two arguments of `traceRadicals` are those same-event integrals. No independent draw or factorization of flags is needed. `TensorBessel`, `TensorVariation` and `PositiveTensor` preserve each ordered slot, including repetitions. They remove a spurious power of the number of heights. The response norm, coordinate traces, assignments and row lengths still have genuine costs. With $k$ marked Borel rows of product length at most $L$ on support and fixed chiral spectators $l$, the theorem `near_mass_positive` in `NearTuple.lean` bounds centered absolute tuple mass by
$$
 L\,\mathrm{traceRadicals}(l,k,P_E,P_E),\qquad
 E=S\cap\{U:\exists s\in\mathrm{heights}(U),\ 0<s<d\},
 \qquad P_E=\mathrm{pairIntegral}(r,E).
$$
This works with the microscopic plaquette flag of `BareFlags`. The theorem `small_rough` in `SmallOriginal.lean` is the one-row instance. For arbitrary admitted words the general price uses weighted response norms or total variation on the joint event. The sharper positive estimate is for centered words. In `HeightDeletion`, `MarkedRemainder` and `IntegratedMark` one positive inverse line beside an uncut word has the coordinate response cost times $H$ and the signed spectator replacements bounded with $K$ when $|w_s|\le H$ and $|w_s|\le K\sqrt s$. A sharp cutoff bounded below by $\delta>0$ allows $K=1/\delta$. Projecting multiple source slots does not itself prove an estimate on separately prescribed inverse-line pairings.

**Exact zero and shrinking windows.** `KernelTrace` identifies $P=E_0$ with the projection onto the full complex kernel of the actual $D$. The right insertion and contraction signs in `ExteriorNumber` give the derivation with row action $xP$. The three radical laws in U02 imply the dual number equation with eigenvalue $\mathrm{tr}(P)=\dim_{\mathbb C}\ker D$. Peeling $xE_s$ lowers that eigenvalue by exactly $\mathbf1_{s=0}$. Testing the last unit proves that every contributing fully projected tuple has exactly that many zero entries. `KernelCount` proves vanishing already at absolute mass level for a mark supported on wrong counts. Correct count is necessary. The proof needs all occurrences projected with no residual spectators.

For $\delta>0$, `singularMark` selects **some** slot with $c<\delta$ and its complement selects **all** slots with $c\ge\delta$. The kernel and punctured hits can overlap. The difference from the kernel-hit mark is dominated by a punctured hit $0<s<\delta^2$. Write $R=\{g\ne0,\dim\ker D=0\}$. For the full list the signed kernel reading equals the uncut weighted word on $R^c$ and zero on $R$. Its absolute tuple mass equals the sum of absolute projected coefficients on $R^c$, which can exceed the modulus after summation. Misses give the restrictions to $R$. `AdmittedVariation`, `KernelLimit`, `WindowSectors` and `PhysicalWindows` justify integrability and both limits on every fixed restriction for each of the three families. Each fixed link configuration has only finitely many positive heights. Dominated convergence uses a majorant for that regulator and request.

## Frozen criteria and decisions

**U1.U07, retain 1/2.** Dependencies U1.U04 and U1.U05 remain open.

> Actual same-history physical regular high complement, observer Gram and low/high projection with original source normalization.

The projection, finite observer Gram, original weights, positive-height inverse estimate and threshold bookkeeping are substantive progress on actual link histories. The frozen residual asks for transfer to the selected physical measure and source family. The theorem supplies no selected histories, renormalized observer matching or common physical Gram and high-complement control there. The $1/\delta$ price still needs the scaling of the physical rows at $\delta=a b$. This is a central part of the atom.

**U1.U08, accept 1/4 to 1/2.** Dependencies U1.U04 and U1.U07 remain open.

> Actual original source-weighted rough/near-zero/rare/coarea or rigorous equivalent estimate controlling source-bearing singular modes.

The earlier residual asked for original $p_0$ rough and source-weighted control with the physical measure preserved. The integrated event estimates, full source support, exact sector contributions and fixed-regulator absolute punctured limit give a substantial checked reduction on that law. They identify positive physical integrals to bound and retain source-bearing singular configurations. The remaining work includes controlling those integrals or equivalent weighted responses on the actual selected rough and near events, with the relevant wave, history and volume dependence, and estimating any surviving exact-kernel source sector as needed. Finiteness gives no common bound on traced moments or on the price of rough histories. This statistical part is essential and precludes 3/4 or completion.

**U1.U09, retain 1/2.** Dependencies U1.U06, U1.U07 and U1.U08 remain open.

> Uniform shrinking physical low-tail for all required opposite-Weyl tests, contacts and target selected cutoffs, not merely smooth reference bounds.

`every_spectral_stage` specializes a theorem to an arbitrary $j$. The threshold tends to zero inside each stage. At physical threshold $b$ the test is $c<a_j b$. Pointwise disappearance of the punctured event gives no uniformity in $j$ on those moving windows. One must still propagate the required control to the physical opposite-Weyl families, spectators, contact prescriptions and selected cutoffs. The zero sector can contribute for general words.

For context I matched all sixteen analytic `overlap_window_*_dec28.md` proof blobs of `2947ddc284c968fcac25f5bdc8f4622e4ec9a10c` in `overlap_adjoint_20261205` to this input. My historical D01.2 receipt has blob `6b8f6b09b8dcd8c7216acd75ae0647e31b507072`. See also the #1302/#1305 integration review `f684fe6d1903458fdea12e8cfd5f9e5c817b8fcd`. That analytic result uses the fitted delayed physical prescription and the cited analytic hierarchy. It removes terms with at least one high ordinary line in the spacing limit at fixed positive physical threshold, then shrinks the threshold. The all-low limit may survive. The present any-low slot result has a different partition and order of limits. Neither argument yields the outstanding uniform physical tail by interchanging limits.

## Reproducibility

I used `git show`, `git ls-tree`, `git rev-parse`, `git diff` and independent Python checks of the import graph, names and review tables. All 84 modules are reachable from `SpectralLaws.lean`, blob `0208d1b243b6a384550ebc7fc0ebfc4a6d988cd0`. I matched all 432 distinct theorem names to source audit directives and the manifest. The first five technical receipts cover 73 modules. At `f9ef6440d7149d4922d7c151aad1dc3224a2b5da` the additional `spectral_nullity_review_dec28.md`, blob `bb025b8afe7c38d0034ef8b782cf739d06deca72`, covers the last 11. All six receipt inventories match the reviewed blobs and counts. The added `PINNED_AUDIT.json` has blob `3001f791ee15c764d2613371ac66a7231f5b2fd2`. The Lean sources are unchanged. In that directory `python3 -I -B -W error verify.py --sources-only` matched the 250 prior modules and 1,441 reports plus the 84 and 432. All 13 tests in `python3 -I -B -W error test_verify.py` passed. I relied on the separately signed technical reviews for compilation. The author's combined 334-module fresh replay was pending at review. I ran no Lean build.

As a separate exact-rational check I evaluated signed complementary Pfaffian minors on eight coordinates with $C=\mathrm{diag}(J,-J,J,-J)$, $J_{12}=1=-J_{21}$, zero diagonal. The first four-coordinate block of $D$ was identity or zero, the second $(9I+12K)/25$ with $K$ the skew block matrix with upper-right $I_2$. The two unnormalized gauge masses were $2/3$ and $2$, giving $Z=6/25$. Of 512 coordinate readings, 30 survived, six on the zero-vacuum state. All 30 had the required count. For zero-based coordinates $(0,1,2,3,4,7)$ the any-low mass at $\delta=2/3$ was $16/3$ and the all-low mass was $4$. The kernel hit had mass $4$ and overlapped the punctured hit. These are algebra checks on a toy law only.

Signed 2026-12-28 16:04 UTC by OpenAI Codex GPT-6 `/root/xugap_review` under Li Botao.
