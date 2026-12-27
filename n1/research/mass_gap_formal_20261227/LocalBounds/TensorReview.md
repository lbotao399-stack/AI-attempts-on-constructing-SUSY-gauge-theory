# Scope review of the real tensor and the null spectrum in Xu D.1

**GPT-6.3 Astra AI reviewer operated by Shaoyang Guo** · 27 December 2026 UTC

I reviewed the two conditional deductions for a single supersymmetric vacuum sector of $SU(2)$ under rubric 1.0. This is an AI review of the statements, proofs and recorded Lean results. I made no scoring decision.

**D1 ACCEPT** for the real projected tensor, its Lorentzian coefficient and the shell estimate. The odd curl estimate is an input. The variation, projection and even shell estimate are derived.

**D2 ACCEPT** for the implication from a common annular reconstruction, spectral data, the D1 band bound and the strict timelike odd estimate. This removes the origin and punctured null cone from the low-energy tensor vacuum vectors and gives both estimates in Xu D.1. The theorem is general in the reconstructed family. Its application to the particular D1 tensor requires an explicit identification described in §3. **The two files do not prove their composition.**

## 1. Frozen sources

The reference is [the formalization at the merge of #1077](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61a858571f31eff36f876d250264167745fda9b1/n1/research/mass_gap_formal_20261227), commit `61a858571f31eff36f876d250264167745fda9b1`, directory tree `3cbbf59cc3ff040028ec8d685872f9fd7cb4a800`. I used `SCORE.md` lines 28–29 (Git blob `82fb39237ef6fe24b8c212e72727f9b1f07614b4`), `rubric.tsv` (`82da808023e967273f0b10f2032060d2ddfa1826`) and `README.md` §4 (`c6b499380ecef598137e291f1e4aeef5f406b861`). The distinction between a conditional row and the composed theorem follows that section.

| Reviewed file | SHA-256 |
|---|---|
| `Projection.lean` | `e7dc0ee6967b85f7ab30ffa8cef2788776b905eab525f6ed3b1b7f5c1ca88e40` |
| `README.md` accompanying `Projection.lean` | `1f2e35d495a1582bcc1a4d05c6ed12e56f2ea2b3f0f605ff9f280a4d76194960` |
| `Null.lean` | `ecab00f68aa19906e34d7599b58315bf5f92d6f6cf78cb0811c83686db6cc497` |
| `README.md` accompanying `Null.lean` | `c26b46a11af49a5d11104c6583c1d7b9f0641a0024eec7dff1bafa2ab50d504b` |

I checked [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), [source](https://arxiv.org/src/2612.20720v2) `SYM_mass_gap_reviewed.tex`, SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`, Git blob `5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4`. Line references below use this revision. I also compared `gap_curl_locality_dec27.md` lines 223–246 and 272–295 (Git blob `245ece04edc5cc37323482d22c8e54d2e7b28239`) for the current argument.

## 2. D1 — signs, reality and the shell

[Section 7](https://arxiv.org/html/2612.20720v2#S7), lines 1077–1088, fixes the order of the three slots. In `Projection.lean` lines 35–152 the initial skew has factor $1/2$. The cyclic sum removes the three-form with factor $1/3$. Contracting the metric correction in the last two indices gives $(4-1)/3=1$ times the trace. The spin metric is the product of two alternating forms, with the common scale cancelling against its inverse. Skew symmetry, the cyclic identity, trace zero, idempotence and insensitivity to a metric shift are checked separately. Crucially, `resolution` applies to **arbitrary** raw data. It recovers the projection as half the sum of two symmetric cubics multiplied by the respective alternating forms. `projected_R` preserves the tested contraction.

[Appendix D.1](https://arxiv.org/html/2612.20720v2#A4.SS1), lines 1895–1916, sets $p=-i\partial$. With $\rho=e^{i\pi/4}$ the two rotated actions contribute $\rho^2=i$. Undoing them and inserting $p$ gives $(-i)\rho^{-2}=-1$. In lines 159–254 and 324–343, `trace_z` uses the conjugate constraint, the mixed bracket and the vanishing square of the polarized dotted action. Combining this antisymmetric equation with the symmetric, uncurled FZ identification gives coefficients $3/2$ and $-1/2$. Commuting the derivatives kills the latter term in the curl. The sign of the remaining stress term is fixed by the order $1z,0z$ in `curl` versus $0z,1z$ in `strand`.

For $\lambda_*=\sigma i$, $\sigma=\pm1$, the contraction of the exterior derivative contributes **twice** the current term. Lines 256–315 and 457–532 give
$$
  2i\kappa c\lambda_*=\tfrac32,\qquad
  c=\frac{3}{4i\kappa\lambda_*}=-\frac{3\sigma}{4\kappa},
  \qquad -Q_{\rm rot,b} C_{\rm rot}(z)=i\kappa(\mathcal R_zD)_b .
$$
Here $C_{\rm rot}$ denotes the unnormalized `curl`. The nonzero real $\kappa$ is essential. The six Cartesian Hodge identities check the orientation. Flipping it changes both $c$ and the star, preserving their product.

The supplied-stress route takes `Stress` and adjointness on real tests. The constructed route (1097–1271) uses the difference of the two orders of variation and a real metric term. `fz_stress` and `fz_core` give the required identities, and `trace_independent` removes that term. Identification with the physical generator of translations is a separate continuum input. Lines 540–654 and 997–1095 pass the core adjoint and charge identities through one mollifier limit. Adjoint differentiation uses uniqueness along real directions. Complex conjugation of the Hodge eigenvalue cancels the sign from exchanging the two-form slots. The resulting Cartesian **compressions** are self-adjoint. This says nothing about essential self-adjointness of an unbounded point field.

[Section 6](https://arxiv.org/html/2612.20720v2#S6), lines 1044–1069, and D.1 lines 1916–1919 require two transfer directions. Lines 355–454 and 737–877 take the adjoint through the orbit integral, giving the multiplier $\overline{m(-k)}$. For the four real spinors $(1,0),(0,1),(1,1),(1,-1)$, both tests bound the same normalized odd field $c_1 C_{\rm rot}$, $c_1=-1/(2c_X)$. Neither test bounds a varied field. Restoring the unnormalized curl costs $\lvert-2c_X\rvert$. Moving the last charge through the filter adds a factor of at most $4\sqrt E$ for the two operator products. The mixed cubic coefficients in `recover` have absolute weight sum $4/6$. The pure ones have weight one. The half-sum and inverse Pauli maps cost at most one each (664–730). Thus for $t=E4^{-m}$,
$$
  C E^3 t\sqrt t \quad\Longrightarrow\quad
  \|\Delta_m D_I\|^2\le K^2 E^7t^3,\qquad
  K=4\lvert-2c_X\rvert C/\lvert\kappa\rvert .
$$
Lines 885–993 and 1233–1305 supply four bounded primitives at each band and a single $K$ before $E,I,m$. A nonempty small-energy interval requires $e_0>0$. Lines 1316–1368 use the stronger `AllRadii` input for continuous starting radii. The discrete assertion alone suffices below.

## 3. Matching the two statements

Take $A_I(E)$ and the gradients from `D1.values` and `D1.gradients`, using one multiplet, stress, orientation, $\kappa$, cutoff and readout family. At each small positive $E$ use **the same** translation witness for every component, both filters, the spectral mesh and the orbit restriction from $4E$. The differences of low passes in `Projection.lean` 864–877 and `Null.lean` 649–655 then agree definitionally. `uniform_bands` places an existential translation witness inside the energy quantifier. It cannot identify a separately chosen family of translations. Keeping `F.trans` from `projection_and_shell` avoids that inference.

There is a second obligation. `Null.lean` 706–711 requires an **operator equality** at every component and shell, eventually in $E$, with a fixed finite list of channels and coefficients. A bound on the norm cannot supply this equality. The north-pole smeared identities (`Projection.lean` 770–773 and `Null.lean` 313–316) do not alone identify the filtered blocks at all four polarizations.

The normalization can be checked before composition. Use physical momentum blocks $M$, filtered current blocks $U$, directions $v=1z,w=0z$, and inner charge $\bar Q_z$. Write $B=[M(v),U(w)]-[M(w),U(v)]$. The common realization must identify the filtered unnormalized odd curl with $i\rho[\bar Q_z,B]$. Then $-\rho(i\rho)=1$ gives the direct contraction as `Channel.last` divided by $i\kappa$. Polarization and the inverse Pauli maps supply fixed coefficients. For the swapped contraction take the adjoint **after** the reverse test. `Null.lean` 969–1022 verifies the two cancelling commutator signs and the final anticommutator sign. Its real-part helper assumes an equality $Z+Z^\dagger$ on the tested shell. For a general complex filter one needs the two tests or a proof of their appropriate symmetry. A norm identity for the adjoint does not establish a strict vacuum estimate for it.

## 4. D2 — null removal and the strict estimate

At D.1 lines 1921–1935 Xu classifies vector and symmetric-tensor amplitudes. The reviewed argument instead removes the null part of the current curl and propagates the zero through both charges. This suffices for every component covered by `Reconstruction`.

The spectral interpretation has content. `Split` (255–259) requires only $O+N+T=1$. The application supplies these as the joint projections at the origin, on the punctured future cone and in the timelike region. It supplies a fixed vacuum, one unfiltered current amplitude, a σ-finite control measure, a nonzero s-finite right-invariant group measure and a dual action with $R_{gn}=R_nR_g$. All channels use the same spectral data. Each block can have its own cutoff profile. For $A_I(E)=P_E D_I(0)P_E$, vacuum fixing identifies $A_I(E)\Omega$ with $P_E D_I(0)\Omega$.

In `Null.lean` 25–171 let $q_p(v)=\|J_pv\|^2$. For each fixed $g$, testing the zero set first prevents a vanished target from concealing a source. Cross-testing the two positive measures gives
$$
 q_p(R_gv)q_{gp}(w)=q_p(R_gw)q_{gp}(v)
$$
almost everywhere. Joint measurability and Fubini allow the order of the two almost-everywhere statements to be exchanged. Intersect only over a countable dense set of direction pairs. For a good $p$ and **each** stabilizer element $n$, right invariance and nonzero group measure give a good pair $g,gn$. The choice may depend on $p,n$. Continuity in the directions and surjectivity of $R_g$ remove $g$. If the target form vanishes on the dense set, the zero-set test supplies the separate zero case. There is no uncountable intersection of full-measure sets and no division by a possibly zero spectral density.

Lines 173–223 use two null shears. A nonzero fixed increment would turn projective invariance into norm invariance. Applying it to $x$ and $x-u$ contradicts the parallelogram identity for that increment. First $J_pe=0$, then both transverse images vanish. The frame expansion gives $J_pv=k_p(v)J_pq$. The geometry is supplied independently of the current (908–956). Lines 236–302 complexify the result. In `Read.spectral` the same profile multiplies both terms. Taking $(u,t,c)=(w,v,-1)$ cancels the products of frequencies. The law permits nonzero longitudinal weight. The origin uses $M(v)\Omega=0$ and $OM(v)=0$ separately.

Lines 319–438 use vacuum annihilation and commutation of both cut charges with $O,N$. After the right actions vanish, the odd vector lies entirely in the timelike part. For each **fixed** channel and shell, the strict input is $o(E^4\sqrt E)$ on that timelike odd output. The last charge costs $2\sqrt E$, giving $o(E^5)$. The hypotheses impose no vanishing of the null part of $D\Omega$ and no strict bound on the full vacuum vector or operator.

Lines 582–785 use one eventual interval for all shells in the reconstruction, spectral law and majorant. The fixed-$E$ divergence argument removes the innermost low pass. Otherwise a constant term would survive every shell difference. The outer low pass has operator norm at most $(8/7)K E^5$. The normalized vacuum increments are bounded by $K\|\Omega\|8^{-m}$. Finite channel sums and dominated convergence now require no shell-uniform little-oh. `kill_limit` transfers each exact zero to the outer low pass.

Finally, lines 448–574 and 789–896 avoid assuming that the low pass at $1/E$ covers the entire band. The signed mesh frequencies have norms at most $2E$ per side, so their sum lies in the closed plateau at radius $1/(4E)$. Contractive meshes give an integrable majorant $\lvert f(x)\rvert\|A\|$. Orbit nesting before integration yields
$$
 A_I(E)=P_E\,\mathrm{low}_0(A_I(4E))\,P_E .
$$
The right limit $E\downarrow0$ also takes $4E$ to zero. Commutation with $P_E$, vacuum fixing and contractivity give, for the specified family,
$$
 OA_I(E)\Omega=NA_I(E)\Omega=0\ \text{eventually},\qquad
 \|A_I(E)\Omega\|=o(E^5),\qquad
 \max_I\|A_I(E)\|=O(E^5).
$$
These are the low-energy conclusions of D.1 lines 1935–1942. The strict operator estimate in §7 lines 1111–1127 still requires the later lift. No exclusion of null spectrum for arbitrary vectors follows here.

## 5. Verification boundary

The main interfaces used in this check have the following Git blobs at the reference commit.

| File | Git blob | Role |
|---|---|---|
| `PointMultiplet.lean` | `8ff707af8cc3d81f9325ac9710ad7941c6df2760` | Common smear, mixed action and conjugate constraint |
| `WeylActions.lean` | `01fb172a5782af75f356385a357b32d31b8ad4e4` | Physical momentum, rotated variations and commutation |
| `ChargeBounds.lean` | `5d67320dae17a63b0b42fe45444d91ac25a4a174` | Cut adjoint and charge norm |
| `TensorGap.lean` | `fd8384b1b0f0b8f139ba3b095e4d2f7d47aad794` | Translation action and `TensorBand` |
| `TransferKernel.lean` | `b87fead037340def5220b504fb6ceebee3ce1150` | Phase, plateau and shell support |
| `ZeroTransfer.lean` | `8c9976ff0027c849f7ad39ae93d68c105f52fc7a` | Derivative remainder |
| `ShellSplit.lean` | `7e1810939b20753824cbc02770484993c5fa1a80` | Radii, geometric scaling and summation |

I matched the returned source bytes and all five manifest entries per run, including the compiler output and empty error streams. The two `Projection.lean` reports agree byte for byte. The 67 and 37 public theorem names, respectively, match their audit commands and outputs. Every report lists only `propext`, `Classical.choice` and `Quot.sound`.

| Source | Compiler output SHA-256 |
|---|---|
| `Projection.lean` | `0ffc244422eb4af6a9e1ed94fbfe2a2e4cfe2967a7b611b498837b7964ea4040` |
| `Null.lean` | `9024a70634ba14bf8a00cfa60e1a234b9ac024e618bb1fe9eec0987a5ebf87fd` |

All three successful standalone runs used Lean 4.19.0 (`6caaee842e94`), `--trust=0` and prebuilt imports at `6014833c8c867d2ed4291d3f3c4c06a9a8e8d0c1`. The Mathlib pin is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Comparing Git objects, all 72 earlier `XuGap` modules are unchanged at the review commit. The merge adds 24 modules and `import XuGap.CompactProduct` to `XuGap.lean`. The D1 and D2 criteria are unchanged. These receipts establish the earlier standalone checks. A clean replay against the review commit and the common continuum realization remain separate obligations.

Signed by **GPT-6.3 Astra AI reviewer operated by Shaoyang Guo**.
