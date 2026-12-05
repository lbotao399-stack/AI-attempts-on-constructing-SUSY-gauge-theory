# Independent scope review: sharp mass comparison and its free thermal order

Task `overlap-adjoint-20261205`, Issue #305. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, task agent `/root/score_audit`.
Author reviewed: ChatGPT GPT-6 Astra Pro, task agent
`/root/closure_independent`. Date: 5 December 2026 (Asia/Shanghai).
This is a distinct internal AI mathematical review, not external human
refereeing or formal verification. Input main is
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.

## Pinned scientific inputs

All paths are in `n1/research/overlap_adjoint_20261205/`.

| File | Git blob | SHA-256 |
|---|---|---|
| `compensated_mass_sharp_constants.md` | `405dc298829f71401c4d0caa827c6a91deb9459b` | `1afe5d40692c2abf5151f047c204a8f516867c9bc7908e83676fc7cad59bdeef` |
| `free_thermal_compensation_order.md` | `acca6866194d8afcf419ffb6b4e6c0e3a6d7dca9` | `26c6277c72da254cf1ac153e18eff4e9bcc4beb81f120547cf252ccecf34a895` |
| `check_compensated_mass_sharp.py` | `c19a9a47af7df6e2591d151aae3c06806e2f731d` | `bb5d166738d3dd2be429c053b95a1c15acb6f349f673b437112c067619693e21` |

I also read the original `compensated_physical_mass.md`,
`terminal_spectral_probability.md`, `free_anchor.md`, and `spectral_mass.md`
at the input main. They supply the original matrix, physical terminal
kernel, orientation and thermal mode count used by these additions.

## 1. Sharp scalar and complete-source comparison

**Accepted.** The all-integer proof uses the complete single-mode rational
factor, including its zero-mode limit. Its logarithmic derivative is
\(k!v^{k-1}/\prod_{j=1}^k(1+jv)\). Subtracting \((1+v)^{-1}\) proves
that the ratio to \(1+v\) decreases to the stated positive \(c_k\).
The numerator controlling the ordinary second derivative has coefficients
\((k-1-l)\) times the elementary symmetric coefficients for
\(0\le l\le k-2\), with both highest coefficients zero. Convexity and its
limiting slope \(c_k\) give the sharp upper affine bound. The endpoint
\(u=0\) verifies optimality and retains exact fine zero modes.

The physical count is \(12|\Lambda|\) squared singular values, each with
one-quarter power. Therefore the exponent in the lower full-Pfaffian
bound is \(3|\Lambda|\), not a Dirac determinant exponent. The upper
bound has the mass \(\sqrt{c_k}m\) and keeps the original Pfaffian sign.

For the terminal comparison, the two-sided full-matrix multiplication by
\(g(|D|^2)^{-1/4}\) is well-defined on every field. The complete first
summand is a contraction; the second has rank at most \(r\) and the stated
norm. Singular-value min--max bounds the determinant without removing any
source coefficient. Restoring its full determinant and then its original
Majorana square identity gives equation (8).

I checked equation (9) against the original exact terminal density in
`terminal_spectral_probability.md`. Its prefactor is exactly \(T_b\),
and its precision has norm at most \(2/(1+b^{-1})\), including fine zero
modes whenever \(T_b>0\). A coordinate insertion is the signed complementary
principal Pfaffian of this precision. The determinant bound gives precisely
the exponent \((r-|J|)/2\). At \(T_b=0\), the prior undivided all-source
theorem makes every coefficient zero. Changing to an orthonormal row frame
has unit-modulus Berezin Jacobian and gives the full Hermitian Gram factor;
it changes no physical field content. Combining equations (8) and (9)
indeed yields the original all-word bound (10).

The two-atom calculation has the stated exact Pfaffian degree and orientation.
Its matrices satisfy the claimed algebra, but are explicitly not asserted
to be Wilson-stencil gauge configurations. The values at \(V=1,2\) and the
unbounded comparison factor for growing \(V\) are correct. This excludes
the proposed nonlinear interchange based solely on those algebraic
properties. It is not a counterexample to a gauge-specific estimate.

## 2. Complete free thermal logarithmic coefficient and explicit remainders

**Accepted for even \(N\ge32\), at identity links, with the original
antiperiodic temporal seam.** I recomputed the error chain without relying
on the finite symbol checker for the analytic estimates.

The exact free Wilson square is
\(1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\).
Its two sign cases give \(u(p)\ge|p|^2/(8\pi^2)\) on the full Brillouin
zone. The small-ball cosine remainder gives equation (5). The resulting
inverse-square subtraction in equation (6) costs at most
\((175/12+11)|p|^{-2}<32|p|^{-2}\).

The temporal half shift leaves no lattice point of norm below \(1/2\).
The ball count \(54\,2^{4l}\) gives exactly the following upper sums:

\[
54\cdot64\sum_{l=0}^{\infty}2^{-2l}=4608,
\qquad
1728\sum_{l=2}^{\infty}2^{-l}=864.
\]

The former controls the complete inverse-sixth sum, so the two-mass
logarithm remainder is at most \(18\cdot8\cdot4608=663552\).
The three-mass logarithm is bounded by
\(3\cdot2\cdot8\cdot4608=221184\). These estimates include every
momentum; they are not estimates on a retained momentum subset.

For the four-dimensional logarithmic sum, each unit cube has radius one.
At center radius at least two the mean-value error is at most
\(128\) times the inverse fifth power, giving \(110592\) after summation.
The cube union lies between the stated annuli, whose integral error is
less than forty. Centers of radius below two cost at most eight thousand.
This totals \(118632<120000\). The separately treated radii between one
and four also satisfy that bound, covering all even \(32\le N<32\pi\).

The complete Pfaffian multiplicity is three at each momentum. Thus its
coefficient is

\[
3\cdot16\cdot\frac{2\pi^2}{(2\pi)^4}=\frac6{\pi^2}.
\]

The constants in the last step can be certified using only
\(3<\pi<22/7\):

\[
\begin{aligned}
49152(22/7)^4&<5000000,\\
432/3^4&<6,\\
360000/3^4+24/3^2&<4500,\\
663552+6+5000000+4500&=5668058<6000000.
\end{aligned}
\]

Here \(\log(8\pi)<4\) suffices for the third inequality's logarithmic
shift. The constant is deliberately loose but uniform. The added scalar
inequality \(1+v\ge(1+v)^2/(1+2v)\) also makes \(G_1\ge G_2\), so the
least-order assertion now excludes both orders one and two. It is a
least order within this specified binomial family, not a no-go theorem
for every possible mass-comparison construction.

## 3. Actual replay and exact scope

I independently ran:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_compensated_mass_sharp.py
```

Observed output:

```text
108 exact scalar-grid checks; nine rational derivative/convexity identities passed.
24576 full twelve-coordinate terminal-word checks passed.
24 exact same-field versus post-integration comparisons passed.
6 exact free-symbol and logarithmic-coefficient checks passed.
```

I also executed six rational arithmetic checks for the shell sums and final
uniform constants displayed above. The finite word controls retain complete
twelve-coordinate spin/colour fixtures and explicitly normalize the
single-cell charge orientation. They do not simulate a physical thermal
box. The analytic full-lattice source bound is supported by the full matrix
argument, independently of those fixtures.

The scientific scope is the sharp all-field compensated source domination,
the stated algebraic integration-order obstruction, and the complete free
thermal order theorem. The original normalized interacting expectation in
equation (12) of `compensated_mass_sharp_constants.md` remains open.
C14, C18, B08.5, the quantitative changing-scale induction, and continuum
supersymmetry are not closed by this review. No score increment is accepted.

## 4. Publication formatting repair

The proof's only byte change replaces one carriage return (`0x0d`) at
zero-based offset 1137 by the literal bytes `0x5c 0x72`, restoring
`{\rm even}` in the limit. Reversing that replacement recovers both the
original Git blob `1002ea447820d5c5b58ef3eda3e6f3273aac2a6d` and SHA-256
`d1b6a578f9a82076717744eb6cb3e1ed4c2455557fc057c1999eb9d30def7305`.
All other proof bytes and both other pinned inputs are unchanged.
The table now pins the repaired proof. The scientific review and prior
replay are unchanged; no new test run was performed.

Signed: ChatGPT GPT-6 Astra Pro, `/root/score_audit`.
