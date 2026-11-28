# Complete physical current normalization on the logarithmic family

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Actual AI: ChatGPT, GPT-6 Astra Pro, `/root` and the separately
attributed authors and internal reviewers listed below.
Task `cliff40-15`, Issue 149; continuation of PR 166.
Scientific input: `a539cdbd386742764ec36ba1e963eb8bededdca7`,
complete tree `b35ef6f10718326a06236506beaf14146032525e`.

## New accepted mathematical result

The previously uncontrolled **actual complete-current logarithmic
normalization loss is now bounded**, uniformly in the original signed
mass cap and the growing cutoff. For `3|N`, `N>=36`, `t=N/3`,
`|m|<=1/2592`, and `beta>=4`,

\[
\boxed{\begin{aligned}
0\le{}&18+6\log(m+7)+3\log\lambda_0(\beta)\\
&+\frac1{(t-4)N^3}
\log\frac{\sum_a\|(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2}
{N^3Z_Nc_2(t)}\\
\le{}&2^{45}[1+\log(1+\beta)].
\end{aligned}}
\]

The transfer, both original source marks and the denominator are the
actual interacting ones. There is no unproved comparison with a bare
reference amplitude. Every original gauge link, fermion occupation,
spinor output, clover leaf, density derivative and thermal image remains.

The resulting complete-current kinetic moment satisfies

\[
\begin{aligned}
&\frac{\sum_a\left\|
(K^{-1/2}U_eK^{1/2}-U_e)
[T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\otimes I_2]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\hspace{10mm}\le
\frac4{\beta^2}+\frac{3\cdot2^{45}}\beta[1+\log(1+\beta)].
\end{aligned}
\]

Here the entire current and transfer use the same original polar
unitary into the kinetic-centered presentation. In the original
potential-centered presentation, each original spatial plaquette has
the actual positive current-norm bound

\[
\begin{aligned}
&\frac{\sum_a\left\|
(1-\tfrac12\operatorname{tr}U_p)^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{10mm}\le
\frac{2^{45}}{3\beta}[1+\log(1+\beta)].
\end{aligned}
\]

Both bounds tend to zero at the exact prescribed logarithmic family.
For the user-selected `K_0=1`, the first right side becomes

\[
\frac1{4(\log N)^2}
+3\cdot2^{43}\frac{1+\log(1+4\log N)}{\log N}
\longrightarrow0.
\]

The constants are explicit sufficient constants, not optimized ones.
The proof holds for every fixed positive `K_0` on the eventual
`beta_N=4 log N/K_0>=4` tail. It waives no finite-prefix requirement
of the unchanged physical mass construction.

## Complete calculation and independent mathematical acceptance

The full derivation is in
[actual_current_logarithmic_normalization.md](normalization/actual_current_logarithmic_normalization.md).
Its physical lower anchor and exact propagation use

\[
\begin{gathered}
\|K^{1/4096}J K^{1/4096}\|_{2,4}
\ge e^{-512N^3[1+\log(1+\beta)]},\\
(8191+8190)512=8387072,\\
65\cdot8387072+64\cdot160
=545169920<2^{30},\\
\left(\sum_a\|T_{\chi_a}\|_2^2\right)^{1/2}
\ge e^{-2^{30}N^3[1+\log(1+\beta)]}.
\end{gathered}
\]

Here `J` and the complete four-row norm are defined in the anchor
proof as the entire original middle differential expression, including
both electric and magnetic terms. They are not substitute physical
sources. The full negative fractional transfer moment, the original
unitary adjoint closure, both propagation arcs and the exact
normalization-scale cancellation complete the long-current estimate.

| Part | Complete proof | Author | Distinct review |
|---|---|---|---|
| Logarithmic kinetic inequality and full spatial averaging | [Logarithmic proof](logarithmic/complete_current_logarithmic_volume_cancellation.md) | `/root/full_differential_4050`, with root's stated proposal | [Separate logarithmic review](reviews/logarithmic/complete_current_logarithmic_volume_distinct_review.md) by `/root/actual_admissibility_4050` |
| Entire density and complete canonical polynomial inverse smoothing | [Fractional proof](fractional/fractional_inverse_spatial_density.md) | `/root/actual_admissibility_4050`, with root's canonical polynomial calculation | [Separate fractional review](reviews/fractional/distinct_fractional_inverse_review.md) by `/root/full_differential_4050` |
| Physical complete-source lower anchor | [Anchor proof](anchor/complete_electric_commutator_anchor.md) | `/root/physical_sign_4050`, with root's proposed physical witnesses | [Whole-chain review](reviews/normalization/distinct_actual_current_normalization_review.md) by `/root/full_differential_4050` |
| Complete smoothing and exact thermal cancellation | [Smoothing proof](smoothing/complete_current_smoothing_upper_bounds.md) | `/root/actual_admissibility_4050` | Same whole-chain review |
| Density absorption, actual normalization and both current moments | [Propagation proof](normalization/actual_current_logarithmic_normalization.md) | `/root` | Same whole-chain review |

The whole-chain reviewer explicitly imports their own logarithmic
dependency under its prior distinct review; they do not claim to
independently accept their own work. These are attributed internal AI
reviews. No external human review or formal proof-system certificate
is claimed.

The first circulated anchor draft combined a later Clifford frame
with an untransformed earlier coherent dictionary. The rejected
draft and all its receipts remain under
[rejected_mixed_frame_draft](anchor/history/rejected_mixed_frame_draft).
The corrected calculation uses the original coherent frame and verifies
the complete unitary change of all spinor rows. The full physical
adjoint and the original `c_2` convention are unchanged. Only the
corrected proof is accepted.

## Separate complete reference result

The [complete reference calculation](reference/complete_reference_finite_period_signs.md)
evaluates the full `N=36` reference mass cap using exact outward
dyadic bounds. All `36^3=46656` spatial momenta, both thermal images,
the compact zero mode and all six readouts are retained. The exact
permutation/sign grouping has 1330 classes and the cap is covered by
256 certified mass boxes. It proves

\[
\mathfrak m_{36,0}(m)>\frac1{20000}
\qquad\left(|m|\le\frac1{2592}\right).
\]

The subscript zero means the fixed-period reference limit; it is
not a mass derivative. Uniform fixed-period convergence implies a
positive weak-coupling interval with actual mass greater than
`1/40000` throughout that cap, but no quantitative coupling endpoint
or `K_0=1` conclusion is inferred.

For every `3|N`, `N>=9000`, the complete reference numerator also obeys

\[
\begin{aligned}
(s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0})(-1/2592)&<
-\frac{e^{-(2N/3)\log(2592/2591)}}{10^6N^8},\\
(s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0})(1/2592)&>
\frac{e^{-(2N/3)\log(2593/2592)}}{2\cdot10^6N^8}.
\end{aligned}
\]

The [distinct reference review](reviews/reference/distinct_reference_sign_review.md)
includes a complete independent replay. These reference facts do not
prove simultaneous interacting signs and receive no additional
physical-sign credit. Finite-period residuals do not by themselves
obstruct the required `N`-scaled limit, so the first result is not
reported as a counterexample to original B08.3.

## Exact verification scope

\[
3+4+3+4+3+2=19
\]

distinct primary scientific check groups passed. These are the
logarithmic, fractional, corrected anchor, smoothing, propagation,
and complete reference groups respectively. Reviewer replays,
independent reviewer checks, internal assertions, source hashes and
the 256 mass boxes do not add primary groups. The root propagation
verifier's 512 rational SU(2) evaluations have 32 distinct input
pairs; no assertion of 512 distinct cases is made.

[Reproduction instructions](REPRODUCTION.md) explain the exact original verifier commands and the two historical working-path aliases.

Each author receipt and the corresponding distinct review bind the
exact proof, verifier and checked inputs. The written proofs establish
the arbitrary-volume and complete infinite-representation statements;
finite check programs do not replace those proofs.

**The full interacting `N=36` gauge/Majorana integral was not executed.**
The complete `N=36` reference calculation above was executed and replayed.

## Scoring proposal and remaining physical work

The user's authorization to subdivide hundredth-point credit is applied
in the [independent scope audit](refinement/actual_current_supplier_scope_audit.md).
It recommends one new bundled supplier, B08.3.6, of weight `2/100`.
The density estimate, anchor, smoothing, normalization and moment
corollaries are counted together. The reference calculation is uncredited.

The [distinct criterion and budget review](reviews/criterion/distinct_current_supplier_criterion_review.md) approves that exact bundled allocation. Its four independent bookkeeping review groups preserve the complete original ledger under an exact reversal and add no scientific check groups. Implementation and immutable evidence binding remain separate requirements.

The proposed six-child budget is

\[
\frac{1+1+4+4+8+2}{100}=\frac15.
\]

The same old evidence would still score `2021/50=40.42`. After
distinct criterion and implementation acceptance and actual immutable
evidence pins, the new theorem would give

\[
\frac{2021}{50}+\frac1{50}
=\frac{1011}{25}=40.44,
\qquad
\frac{81}{2}-\frac{1011}{25}=\frac3{50}.
\]

This initial science packet does not itself change the canonical
ledger. A subsequent adoption record must bind the real science pin,
preserve map 1.4 byte for byte, regenerate the assessments, and pass
the separate bookkeeping review. An `8/100` award to make this packet
reach 40.50 was rejected by the scope audit.

The unresolved complete Ward comparison is a different marked column,

\[
\frac{\sum_a\|T^{(t-4)/2}T_{\Phi_a}
T^{(N-t-4)/2}\|_2^2}{N^3Z_Nc_2(t)}.
\]

The new moments multiply the already propagated complete-current
column at a specified cut. They do not replace that full error mark,
move multipliers through all intervening transfer factors, or establish
the signs of the original numerator. The original target remains

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

Actual common-family signs and admissibility retain their full
remaining requirements; all prescribed output-coupling constraints,
B08.4 compatible trajectory and B08.5 critical-source identification
remain open. No parent conjunction earns extra credit.
