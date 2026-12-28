# Scope review of the retained gluino deletion and its decay

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for the estimate in [Decay (1)](overlap_deletion_scalar_dec28.md) and the one distinguished row consequences (3)–(5) under the stated inputs. **HOLD** on inferring either complete E07.2 or complete E10.2 from this result. I make no grade decision. I did not author these proofs.

I checked the ten additions of [PR 1172](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1172) at **5037e2d94b340c8c76e82d4bbb906e989829982a**, tree **10ac57edb33d98edc176f66f14fd379b32aa7b39**, parent **5effcace5677dfdb0500ea34d03abb7ed793bfca**. They agree with main **59415553922858cbf4ab5f2d6ebdb3ba43b569d0**. The notes cite research input **f9433a47e12cd92df7b35e210f1693d0f94c918f**. I use the hypotheses of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, and the cited adjoint estimates as inputs. This review covers their use here. The Lean changes in the PR are outside this review.

The physical trajectory is massless SU(2) with one adjoint Majorana field, literal half-overlap, four antiperiodic spin directions, periodic links, fixed collar, zero angle and trivial imposed center. The orientation, positive Berezin exponent, zero-mode saturations and single signed normalization are unchanged. Retain the almost-every-coupling and zero-energy selections.

## 1. Uniform estimates before fixing the ratio

In [Covariance §§2–4](overlap_deletion_covariance_dec28.md) with block ratio $L$ and $\mu=1/L$, the shell power for a squared evaluation of $T_0^b$ with $k$ differences is $3+2k-4b\le-3$ for $b\ge2$ and $0\le k\le1$. Four powers leave two on at least one side of a differentiated factor. Splitting the mixed term as $4+4$ and the frame square as $4+12$ supplies the smoothing on both ends. The fixed-edge count gives $L L^{-4}=\mu^3$. The dual estimates thus give a product bound $C_J\mu^{2+k+l}$ for the **difference** of inverses, including the external curl jet. The omitted gradient term vanishes through that jet. For the diagonal alias block $D_l$ in [Paths (6)](overlap_deletion_paths_dec28.md), each endpoint contributes squared Hilbert–Schmidt norm at most $C_J L^2$. Thus
$$
 L^{-4}\sum_{\substack{l\\\mathrm{aliases}}}\|D_l\|
     \le C_J L^{-2}.
$$
The remaining principal singularity after the factor $L^2$ is integrable in four dimensions.

In [Tree (2), (4)](overlap_deletion_tree_dec28.md) the curvature scaling cancels the passive weight exactly, $L^{-2}L^2=1$. The regular block has Schur complement $1-S K S^T$ off the pole. At the zero principal mode the two scaled off-diagonal maps are invertible after eliminating the other aliases. This extends the inverse calculation through zero. It never divides by a physical occupied zero mode.

For $I=\log L/(8\pi^2)$ and $C_A=8$ in [Green (1)–(5)](overlap_deletion_green_dec28.md), the inverse vector insertion has sign $+2$ and the bracket contraction gives $-C_A$. The mixed orbital and vector weights are $-1/4$ and $1/2$. The return path contributes the opposite bracket sign. The mean path sum is $2I$ up to a bounded error by Paths (3), including zero first displacement. The radial derivative vanishes on the first segment. The rest uses Paths (5). With the shared second-order column term $U$, the coefficients of $I$ in the two responses after subtracting $U$ are therefore
$$
 \begin{aligned}
 \text{curvature term}&= -2C_A+2C_A(-1/4+1/2)=-3C_A/2,\\
 \text{fermion term}&= -C_A/2+C_A=C_A/2 .
 \end{aligned}
$$
The second line counts one half of the two-end pole response. This recovers the coefficient $-2/\pi^2$ of $\log L$ in the difference. No separate pre-ratio bound on $U$ is available from this cancellation.

## 2. Passage to the actual iteration

In [Pair (1)–(5)](overlap_deletion_pair_dec28.md) the stationary value times the unmarked quadratic term cancels in the quotient. The product of the two linear variations remains, including its two excitation slots. For the resulting normalized empty reading, differentiated colliding poles are bounded by a sum of inverse third powers. A radius $d$ ball costs $C'_J d$. The shift of the conditional mean kills gradients and its affine response has period $L$. Each fine residue has weight $L^{-4}$, so the average of its linear curl convolution vanishes. This gives the two identities (3) before iteration. The open pair costs $L^2(L^{-3/2})^2=L^{-1}$. Its linear remainder gains another $L^{-2}$. The zero-reading scalar remainder contracts with two moments. Discarding the pair at its birth would lose the identity for later empty contractions.

For [Wave (2)–(5)](overlap_deletion_wave_dec28.md), the two-momentum difference cancels the even double pole. The internal Pfaffian is bounded using its squared determinant and Gram factors. The exponential weight absorbs the two choices of external slots. The fine test at $p/L$ is the exact incoming mesh test, so the principal $L^{-1}$ cancels the momentum change. The flat wave contributes one, the occupied correction contributes $2 b_{X,s}$, and the difference of the two endpoint readings telescopes. The minimum side condition and the finite weight increases precede delay in [Step §1](overlap_schedule_step_dec26.md).

In [Transfer (1)–(6)](overlap_deletion_transfer_dec28.md) the fixed outgoing passive site uses a probability row of total mass one. A further $L^4$ child count here would invalidate the estimate. The short zero-reading term kills the affine input after summing on the common lift. The normalized Taylor remainder uses two position moments and at most six derivatives as in [Transport §§2–3](overlap_microscopic_marks_transport_dec26.md) and [Columns §2](overlap_schedule_columns_dec26.md). For the residual, $F_1$ is linear in the fine fluctuation $gZ$ and the Gaussian marginal is normalized at each coarse argument. Its deterministic part cancels from the covariance, leaving exactly Transfer (6). The gain is $g$, with no additional input derivative. The tag correction uses the tag-independent stationary linear mean. After the weak division the scale power on the first term is at most $1/16+1/32-1=-29/32$ by [Regular (1)–(2)](overlap_channel_regular_dec27.md). This leaves the prescribed $-1/2$ margin.

## 3. Product and detector

[Product (1)–(6)](overlap_deletion_product_dec28.md) uses the fitted inverse coupling $\beta_s$ and reference $x_s$. For the increment $\ell_s=x_{s+1}-x_s$ the central term is
$$
 \frac{11\log L_{s+1}}{9x_{s+1}}
     =\frac{\pi^2}{3}\frac{\ell_s}{x_{s+1}}.
$$
The slope error is integrable by the displayed right sums in §1. The logarithmic quadrature and squared multiplier errors are summable by $x_s^{-3/2}$. The representative and complementary coordinate factors in (4) precede the ratio choice. The wave forcing after delay is bounded by $1/(x_s(1+\log x_s)^2)$. The log cost of all resets is at most $C(1+\log\log x_N)^{11/10}$, absorbed into any positive loss on $\log x_N$. The resulting exponent is $(-2/\pi^2)(\pi^2/3)=-2/3$ before losses. This needs the enlarged ratios, weights and delays **before** the common selection.

In [Retained deletion (1)](overlap_retained_deletion_dec28.md) only the output term survives the one-letter detector. The skew transpose and the odd permutation supply two minus signs. The passive paths stay in the constant test margin by the bound $a_s(3J_s+3/2)$ of Decay §1. The extra chain tail is exponentially small even after the bare factors. On the main term, take the signed fine integrations before the norm. With $M_{s,N}=a_s/a_N$, the [modulus bound (3)](overlap_absolute_modulus_dec27.md) gives
$$
 \frac{Z_N}{h_N t_N}M_{s,N}^{-1/2}
       \le C\sqrt{\frac{\beta_N}{a_s}}.
$$
Hence the exponent on the unscaled test is $-2/3+1/2=-1/6$. For exactly this fixed interior $q$, [Scalar (4)](overlap_equation_scalar_dec28.md) and [Rank (3)–(7)](overlap_gluino_rank_dec27.md) give a nonzero limit $m_A(U_*)$ of the test multiplied by $\beta_N(U_*)/Z_N$. Its absolute value exceeds $|m_A(U_*)|/2$ after the successive period and cutoff thresholds. Thus for every $\epsilon>0$,
$$
 \left|\frac{Z_N}{\beta_N(U_*)}\right|
       \le C_{\epsilon,q,d} x_N^{-1/6+\epsilon}.
$$
The functional $\beta_N(U_*)$ here is distinct from the bare inverse coupling $\beta_N$. The reflected detector gives the other chirality. The constants may depend on the selected period $d$.

## 4. Consequences and boundaries

At fixed retained level $t$ and period $d$, all four multipliers of Scalar §2 go to zero by [Coefficients (2)](overlap_equation_coefficients_dec27.md). Scalar (3), (6)–(7) yield Decay (4) in total variation against the **moving** current measures. The estimate gives no rate for convergence of those measures and no uniformity in $t,d$. The cutoff limit comes first.

Now use $I$ for the list of additional physical positions. Apply [Products (2), (8)–(11)](overlap_equation_products_dec28.md) in its order of limits or Decay (5) on the same diagonal. Suppressing the common elementary factor, the limits of the original two equations, six parts and difference are respectively
$$
 0,\qquad T(J(\partial f),I),\qquad
 -\ell^i T(J^\flat(\partial f),I),\qquad
 -T(J(\partial f),I).
$$
Here $J$ is the limiting current, $J^\flat$ its gamma trace projection and $\ell^i$ the [six weights (2)](overlap_regulator_weights_dec27.md). The derivative is the positive profile derivative. In Decay (5) the finite sum is preserved because the six comparison currents minus the comparison for the difference give $r_N J_N^\sharp$ exactly by Retained deletion (5). Against [Ward (3), (11)](overlap_local_ward_limits_dec28.md), both individual equation limits change by the same $+T(J(\partial f),I)$ on common physical tests without auxiliary observation. This contact has support on physical incidences. The variation is unchanged.

I used [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**. The earlier scalar obstruction is resolved for this hierarchy. For E07.2 the estimate alone does not establish the complete unrestricted source-weighted reconstruction and curvature comparison through rough boxes and all remaining physical contributions. For E10.2 it does not identify every separately prescribed contact solely from agreement of the variation. In particular no disappearance of a direct physical mass hit follows. A proof of substitution on the full required source family must account for the common contact. I infer no bound on arbitrary unintegrated histories, simultaneous unmodified breakings, a shrinking Dirac spectral window or a Hamiltonian gap.

## 5. Checks

The [pinned checker](check_overlap_deletion_flow_dec28.py), blob **2f793ecf6d31377b456ba66735c62cb9b6979032**, passed 6,907 checks in 60 groups. I verified the 54 pinned file inputs. Independently I tested exact matrix inversion through second variation with a singular principal block and two regular cases. Explicit Pauli and Euclidean Clifford matrices gave the bracket coefficient $-8$, pole normalization one and angular coefficient $-8$ on three rays. In a rational Gaussian model with a scalar and an ordered pair I checked the connected quotient and conservation of the zero closed reading in six cases through 32 steps. These finite tests check algebra. The uniform estimates use the arguments above.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
