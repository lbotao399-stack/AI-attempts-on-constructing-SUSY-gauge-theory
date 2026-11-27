# Independent continuation review of the theta-interface bounds

Date: 27 November 2026, America/Los_Angeles.  
Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/theta_review`.  
Task: bounded internal AI review for Issue 149 / `cliff40-15`, under original Wilson B08.  
Scientific input: PR166 at `9b4dac37de58729ce0734963ab47e287e1cfee33`.

**Verdict: accept the stated finite-regulator link-variation and complete coefficientwise normalized interface theorems. No mathematical defect was found in the reviewed arguments.** This review awards no milestone or score and does not establish continuum theta matching or a norm controlling the full renormalized source hierarchy.

I did not author or edit either theorem, its verifier, its prior reviews, or its source dependencies. I read both complete theorem files, the verifier, the relevant pinned source definitions and estimates, and the existing separately attributed reviews. This is an internal AI review by a distinct agent instance, not external human refereeing or formal verification. The previously accepted source-domain theorem is an imported hypothesis at its exact documented scope; I checked its application here, without independently reconstructing its earlier transfer-operator proof chain.

## Exact reviewed bytes

Paths in this table are relative to the frozen packet `b08-next40p32/`.

| File | SHA256 |
|---|---|
| `interface/full_link_theta_variation.md` | `48cd8a44717a332ab94c3c0b9bbfb74e708f4931595619cd9335bc49bc6d30c9` |
| `response/normalized_theta_interface_sources.md` | `af3154c8f098a20bfc07de814e9a21500d05ce3b8af5f3926fb1443bf7b60ff4` |
| `interface/verify_full_link_theta_variation.py` | `b4a96b078770b9bc176e7361bf49c12e568d047efa3ec1faddf74b3a764feafb` |
| `interface/full_link_theta_variation_certificate.json` | `3fff511e74ce9b571db5c5f974053c5680683186880d25b970e672cb322e638d` |
| `interface/sources/integer_theta_extension.md` | `d5388e93a18d8e1332f7d6728238b0ed0ed6c170ca68638077bc847d0898b4de` |
| `interface/sources/original_theta_ward_interfaces.md` | `49e84c961f77c38681fea86f5fe0c51866e18b3fca52032838cbe0a514533cd9` |
| `interface/sources/current_and_ward.md` | `9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9` |
| `response/sources/previous_source_domain.md` | `3180442c123e21692a05b78567192733463a63ffe5ec1ff830d3c1a08e7f07d3` |

The accompanying `theta_review_checks.json` also records sizes and hashes for the two source registries and the prior review files consulted. The four imported source files above were independently fetched through the GitHub connector at the declared full input commit and matched the local UTF-8 bytes exactly. Their returned Git blobs, respectively, were `bbc8bc523cfed2927ad08a4f21efa2e515e6c59a`, `ae36beabd2885d7de925663d67308d7786835431`, `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`, and `e0da2b2f623f16b1214f7c6d3ceea086e37b809d`.

## 1. Complete link-circle variation

Both physical and diagnostic matrices keep their full row spaces. A fundamental link circle has frequencies plus and minus one with rank-one color coefficients. Each of the two Wilson hopping blocks has spin rank two. Thus each full nonconstant diagnostic frequency coefficient has rank at most four. Full determinant multilinearity gives frequencies from minus four to four; multiplication by the fourth power of the circle variable gives a polynomial of degree at most eight.

For a nonidentically singular diagnostic fiber, only eigenvalues in the complete kernel can change sign at a zero. The index jump is bounded by the kernel dimension. After a constant full column-basis change, each kernel column vanishes at the zero, so its dimension is bounded by the determinant's vanishing order. The total circle-zero multiplicity is at most eight. The argument includes tangencies, multiple crossings and the seam. On an identically singular fiber the declared diagnostic is zero everywhere, giving zero variation directly.

The distinction between essential variation and isolated assigned-zero spikes is essential and correctly maintained. Isolated assigned values do not change the distributional derivative. The original charge rule is the median of the sixteen diagnostics together with zero. Its one-Lipschitz estimate gives essential variation at most \(16\cdot8=128\). Telescoping adjacent integer phase differences gives the exact factor \(2|\sin(\theta/2)|\), including large charge jumps and exact vanishing at integer multiples of \(2\pi\).

For the physical adjoint matrix, the nonconstant color frequencies are plus and minus two and still have rank one. The two full spin hops give coefficient rank at most four. The complete determinant has frequencies from minus eight to eight, and the Pfaffian-square identity gives frequencies from minus four to four for every complete complementary source Pfaffian. The saturated coefficient equals one. This argument does not assume that a diagnostic zero is a physical Majorana zero.

## 2. Haar normalization and distributional meaning

The source fixes \(T_a=-i\sigma_a/2\). The circle \(U_e(s)=e^{is\sigma_a}U_e\) therefore satisfies \(\partial_s=-2X_{e,a}\). Averaging the original distributional pairing over probability measure \(ds/(2\pi)\), then integrating by parts, gives the exact negative factor \(-1/(4\pi)\). Consequently

\[
\|X_{e,a}Q\|_{\mathrm{TV}}\le\frac{32}{\pi},\qquad
\|X_{e,a}e^{i\theta Q}\|_{\mathrm{TV}}
\le\frac{64}{\pi}|\sin(\theta/2)|
 e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\]

These are finite-measure bounds derived from bounded pairings with smooth tests, followed by continuous extension. They require no smooth-interface parametrization or unproved codimension assertion. The weighted inequality retains the actual orbit supremum until the companion estimate controls it. The finite Fourier decomposition also justifies all theta derivatives as derivatives of measures. Multiplication by an arbitrarily assigned interface value of Q is never substituted for differentiating the one-sided phase jump.

The complete Ward term retains its original positive outer \(g/Z_\theta\), odd factor order, both endpoint tangent factors, contacts, cubic defect and thermal seam. The negative integration-by-parts sign above concerns the interface measure itself and is compatible with that Ward identity.

## 3. Weighted physical density and every source degree

On the stated lattices exactly six plaquettes contain a given link. With the original action \(S_W=2\sum_p(2-\operatorname{tr}U_p)\), the logarithmic derivative of the gauge weight on a circle is bounded by \(6\beta'\), with no missing factor of four.

For the positive comparison-mass Pfaffian, the circle function is a nonnegative trigonometric polynomial of degree at most four. The tangent-half-angle substitution gives a nonnegative real polynomial of degree at most eight, hence the squared modulus of a complex polynomial of degree at most four. Its evaluation constant is \(225/128\). Including the Jacobian, the secant factor, the gauge-weight ratio and probability-circle normalization gives

\[
\frac{225}{128}\frac43\,3\,6\,2\pi\beta'
=\frac{675\pi}{8}\beta'
\le96\pi\beta'.
\]

On the inherited coupling disk this becomes \(128\pi\beta\). The original full complementary-Pfaffian estimate is pointwise in every link and valid at physical kernel configurations. It bounds every degree \(2k\) source coefficient by the positive comparison-mass Pfaffian with cost \((6N^4/(1+m))^k\).

The exact remaining physical normalization multiplier is

\[
4\frac{287}{225}\frac{1575}{854}
=\frac{4018}{427}<10.
\]

Together with the two phase-variation bounds this produces precisely \(81920\beta|\sin(\theta/2)|\) and \(40960\beta|\theta|\), with the stated exponential and signed-mass factors. The original negative-mass Pfaffian is not assumed positive. Positivity is used only at the explicit positive comparison mass.

The treatment of spectators is correct: a smooth spectator has a specified value on the interface, while a merely measurable spectator requires a specified representative there and a pointwise bound. A Haar-essential bound cannot control this singular measure. No degree-four frequency bound is asserted after multiplication by an arbitrary spectator.

## 4. Mixed derivatives and retained limitations

The unnormalized interface is jointly holomorphic and has a finite measure-valued Fourier sum in theta. The imported strict partition margin gives holomorphy of the normalized expression on a neighborhood of the closed disks. It vanishes identically at theta zero, for every allowed mass and coupling increment. Dividing by theta removes that zero; Cauchy's formula then gives the reciprocal theta-radius power \(r-1\) and factorial \(r!\), including every normalization derivative.

On the stated signed \(N^{-4}\) mass tube, the exact factor calculation is

\[
40960\cdot4\cdot2=327680,
\qquad \frac{327680}{16}=20480.
\]

This verifies the coefficients in equations (30) and (31), with exponent \(4(k+p+q+r-1)\) for positive theta derivative order. For zero theta derivative order, all mass/coupling derivatives of the interface at theta zero vanish exactly.

I also checked the complex degree-four and general Fourier-degree estimates: the octic kernel triangle constant is \(1995/256<8\), and the smaller-width argument yields the stated \(\pi(L+1)(2L+1)(L+33)\beta\). These estimates retain the original complex coefficients or their explicitly larger complete Fourier degree.

The accepted bounds are simultaneous coefficientwise statements at arbitrary finite regulator size. For fixed degree and derivative orders their costs are polynomial on the stated tube. They do not bound the sum over the growing source hierarchy in a renormalized norm. A summed Ward test must still pay its tangent, spinor, link and color costs. The results do not locate a tuned mass, close B08, prove a sufficient determinant margin on the critical trajectory, establish rough-field locality or anomaly matching, or identify the interacting continuum theta theory. The theta-interface itself is zero at theta zero and cannot alone earn a historical theta-zero Wilson score increment.

## Executed verification

The following command was run in read-only mode and exited zero:

```sh
python3 -I -B /workspace/scratch/ce0394b0c606/b08-next40p32/interface/verify_full_link_theta_variation.py
```

Its exact output was:

```json
{"passed": true, "declared_checks": 13, "complete_even_source_positions": 2048, "mode": "read-only replay"}
```

The program reconstructs the complete one-cell Wilson fixtures, all sixteen diagnostic determinants and all 2048 even physical source positions before comparing with the frozen certificate. Its algebraic multiple-crossing fixtures are correctly distinguished from Wilson gauge configurations. The 2048 source positions belong to one grouped assertion and are not added to the thirteen declared checks. The replay computes no interacting Haar integral or arbitrary-volume proof.

A separate reviewer-only Python calculation using exact `fractions.Fraction` arithmetic checked nine displayed constant relations and wrote `theta_review_checks.json`. Those arithmetic checks are not new scientific tests, not added to the packet's declared scientific count, and not a substitute for the analytic review above. All frozen author files remained unedited; only this review and its companion receipt were written.
