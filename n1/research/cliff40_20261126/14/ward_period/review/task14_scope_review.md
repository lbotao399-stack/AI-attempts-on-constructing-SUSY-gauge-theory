# Independent scope and mathematical review: Cliff40-14 period-48 Ward conditioning

Date: 26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `cliff_task_audit` agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `terminal_normalization` agent.
This is a separate internal AI review within the same model family; it is not independent human review or formal verification.

Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Author scope: `n1/research/cliff40_20261126/14/ward_period/`.
Issue 148; frozen gate C16. No change to the frozen criterion or route scores is proposed.

## Decision and precise accepted result

The period-48 specialization, exact rational conditioning margins, complete source/error interface, coupling-direction estimate, and unchanged-coordinate mass-chart obstruction are acceptable at their stated scope. Numerical certification concerns the complete inherited finite reference expression. A statement about actual positive coupling additionally uses the independently audited, imported fixed-period compact convergence theorem, or directly verified complete normalized channel bounds.

Combining the reviewed imported theorem with the strict new margins establishes a unique original finite Wilson Ward root on the stated cap for every `0 < g < g_48`, for some positive `g_48`. This is a qualitative fixed-period conclusion; the new computation supplies no numerical value of `g_48`. An arbitrary effective factor or blocked history must still satisfy its stated complete intake.

On the full mass cap `[-1/2592,1/2592]`, the certificate asserts `7506 < D* < 8615`, `|H*| < 2047`, `|partial_m D*| < 62152`, and `237905 < partial_m H* < 548518`. The reference quotient slope is bounded below by `829244893/1781237400 > 9/20`. Its negative and zero-mass numerator signs imply exactly one reference root in `(-1/2592,0)`, with no second root on the cap. Complete scaled-channel errors of `1/20` in value and `1` in first mass derivative preserve a quotient slope greater than `79309527025/174569703882 > 2/5`.

Period 48 satisfies the original four-divisibility and three-divisibility requirements. These arithmetic facts do not prove the October calendar's size, patch, physical-size, or Fits predicates.

## Independent audit of the imported full compact limit

I read the actual PR81 derivation at commit `43e9be571916c970549ea327bff3f362dd98b2b1`, not only its final free-pole formula:

- `n1/research/wilson_thermal_mass_root/README.md`, section 2, Git blob `e6828b86d42b4f9b2b3f33d1103c8f7bcbf0c371`;
- `n1/research/wilson_thermal_mass_root/local_plaquette.md`, proof of equation (7), Git blob `cce1e12159c94d112a8cd261641fcd7944cec2bf`;
- `n1/research/wilson_compact_ward_root/README.md`, section 1 and its finite-period consequence, Git blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`.

The first source treats all commuting flat holonomies after the rooted gauge quotient. Away from the sixteen central holonomy tuples, the regular flat locus has six dimensions and the normal Hessian has `9(V-1)+6` positive directions. The regular flat contribution is polynomial in the coupling; the argument does not incorrectly assign a positive action gap to this whole region. Only the genuinely off-flat compact complement has such an action gap.

In a central chart the source uses the longest constant row, six perpendicular coordinates, and all mean-zero transverse coordinates. Its action comparison supplies an integrable Gaussian after the two distinct transverse rescalings. The core is one logarithm smaller than the central annulus, whose nonzero logarithmic residue dominates. All sixteen central sectors give the same original adjoint and clover data. The rooted Haar identity imported from the earlier native-regulator note is used only as a gauge-geometric identity; the Wilson action and constant-mode Gaussian are derived for the present regulator.

Every open-index fermionic insertion is an oriented complementary Pfaffian minor. It and all fixed mass derivatives are smooth polynomials on the compact link domain, including at exceptional noncentral fermion kernels. Thus no inverse bound or positive pointwise Pfaffian at negative mass is assumed there. At the central field the period-48 antiperiodic free matrix has no zero temporal sine, and its positive orientation continues over the compact mass cap. Its central vacuum value supplies the nonzero normalized residue.

The two clover rows obey the global action domination required to gain two powers of the coupling in numerator integrals. The same domination covers displaced leaves and mass derivatives. The constant commutator covariance, averaged over the complete longitudinal and color directions, is `delta_AB/N^4`. Adding it to the nonconstant separated covariance yields precisely the retained spatial-zero weights `-2/N` on electric planes and `+1/N` on magnetic planes. The all-plane full-spinor formula follows by polarization. The Guo noncentral-flat obstruction and polynomial upper bounds in PR163 are consistent with this qualitative analysis.

I therefore accept the imported fixed-period, uniform-on-the-mass-cap `C^1` limit at its stated analytic scope. This audit does not produce a numerical coupling threshold, constants uniform in a growing period, or a renormalization-group trajectory. The interval executable does not prove this analytic result.

## Other mathematical and scope checks

1. **Complete finite expression.** The original full probe, six scalar channel contractions, all spatial momenta, both finite temporal images, all six clover planes, and the full Clifford traces are retained. The inherited value and analytic-derivative programs are byte-pinned separately. Whole-cap derivatives are interval evaluations of exact differentiated formulas, not sampled finite differences.
2. **Signed physical normalization.** The source comparison uses the actual normalized signed Wilson integral and its positive thermal-transfer partition bound. It does not turn that signed functional into a positive probability measure. All original source coefficients, source-only contacts, internal degrees, and derivative terms remain in the complete factor and dictionary. The error budgets shrink with `g^2` at fixed external source radii, as required by the channel rescaling.
3. **Coupling derivative.** The exact original action satisfies `0 <= S_W <= 48V`. Centering its beta score at `6V` gives the factor `6V A_terminal(1+A_terminal)`, retaining the signed functional norm. The quotient calculation uses `partial_beta <1> = 0` before estimating its denominator. The explicit scaling contributes `2 H*/beta`, which cancels only at a root. Equation (28) is a conditional continuity bound for one mass branch, not coupled endpoint orientation.
   Real analyticity of the branch requires analytically parameterized data, as in the original finite Wilson family. General admitted jointly `C^1` factors give a `C^1` branch; the final proof preserves this distinction.
4. **Mass chart and bare gap.** The exact bound `|m_{*,0}| > 59/548518` excludes direct insertion in the inherited sufficient radius `R <= [2^20 pi^2]^{-1}/(2L)`, `L >= 3`, in that unchanged coordinate. This is not a physical singularity or a prohibition on a separately proved recentered chart. The all-compact bare lifted gap `1/2592` concerns `D_W+Q^dagger Q`; it does not identify the blocked operator with a bare Wilson operator.
5. **Nonempty endpoint data.** The whole-soul class and thermal-transfer lower bound are explicitly attributed to earlier work. Their intersection with the new complete error budget contains the original Wilson endpoint and nonzero real gauge-invariant quartic perturbations. This is an endpoint class on the full original fields, not proof that a generated history enters it. The exact first block retains its Pfaffian scalar, complete source mean/contact, and the actual transformed operator.

## Executed frozen replay

I executed the following command on the final frozen author files from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/14/ward_period/verify_ward_period.py --check
```

The replay began at `2026-11-26T02:27:05.566589+00:00` and finished at `2026-11-26T02:27:52.744536+00:00`, with exit code zero. The complete certificate values matched, including all exact dyadic interval endpoints, all six channel and derivative intervals, the three endpoint evaluations, exact interface algebra, and unchanged proof/verifier/registry hashes. Runtime provenance also agreed. Before/after hashing confirmed all ten author files were unchanged.

The replay included all 2925 spatial representatives, with multiplicities totaling 110592, full exact spatial-zero values and derivatives, and both source-pinned upstream programs. Its controls rejected the period-42 four-divisibility claim, direct use of the N48 root in the existing sufficient small chart, omission of source normalization or source-only contacts, and the incorrect Wilson-action range. The original action range was checked on complete compact center-link plaquette backgrounds.

The certificate SHA-256 is `c35916de5950c370a416822f36a2a8ffad2fde9fad47e729bca66176d8c2d5e5`; the proof SHA-256 is `4bd79e9daf0cf210f93b95e10a1e71c21120c58400b60e380354bcc67f31eacf`. Exact remaining file and source hashes are recorded in `task14_review_receipt.json`. The separate replay log has SHA-256 `cff7a1759fe4c6151982ad0b00d14074c033ea3caec80d2669913e84d8897171`.

## Remaining obligations

No numerical positive-coupling threshold, period-uniform compact comparison, admitted blocked density/source history, full coefficient-to-Ward defect bound, actual October calendar, coupling/wavefunction reset or simultaneous tuned trajectory is supplied. The scalar Ward root controls neither every supersymmetry-breaking coefficient nor the complete irrelevant remainder. This packet alone completes neither Issue 148 nor frozen C16 and supplies no score increase.

Signed: ChatGPT, GPT-6 Astra Pro, `cliff_task_audit`, under Li Botao.
