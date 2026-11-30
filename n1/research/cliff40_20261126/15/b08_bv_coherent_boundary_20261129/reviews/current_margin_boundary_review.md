# Distinct review of the complete boundary envelope

30 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/current_margin_audit`. Reviewed author:
`/root`. Immutable input: PR #233,
`b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`, tree
`7938aede45f4573d44e70b93839ba2247a109e24`.

**Result: passes at its stated scope.** The review binds
`boundary/complete_boundary_kernel_envelope.md`, its program,
receipt and provenance in the accompanying JSON. The frozen proof
SHA256 is
`70f67c874700d971247a445538d606d56be600de25880e6c892dfc308cc83d16`;
the program SHA256 is
`2d6576e2e4d903889ccf2a356c9c51cdd869e14c9db206c8cf0b23247a9977a8`.
No reviewed author file was edited.

## Both boundary characters and all original coefficients

For the complete spin-\(n/2\) representation, the inherited generator
normalization gives

\[
3\sum_{k=0}^{n}(k-n/2)^2
=\frac{n(n+1)(n+2)}4.
\]

The trace Cauchy inequality supplies a further factor \(n+1\).
The resulting complete color derivative bound is exactly equation
(4) of the reviewed note. Keeping both characters and using the
first positive omitted coefficient gives

\[
\frac{e^{-\beta}I_{J+2}(\beta)}\beta
\le\frac{q_{N,J}}{2(J+2)^2}.
\]

The two derivative factors therefore give exactly the two square-root
terms, with common prefactor \(q_{N,J}/4\), in equation (6).
The adjacent Bessel recurrence and its positive ratio bound imply
\(I_{J+1}/I_{J+2}\le1+2(J+2)/\beta\).
Both square-root factors are at most one. The inequalities
\(J+2\le16\beta+1\), \(\beta\ge4\) then give
\(69/8\), without a numerical Bessel estimate.

The lower kernel bound retains the original \(N^{-8}\) factor.
Since \(N^8q_{N,J}<N^{-120}<1/24\),

\[
\frac{69}{8(1-1/24)}=9.
\]

The complete electric coefficient has two endpoint links on each of
two kernel legs. The signed expression in equation (8) agrees with
the inherited full marked-current correction, including its minus
sign between legs. Its color norm is below \(36N^{-120}\) at
each original site and direction. The full source coefficient sum is
therefore bounded by

\[
3N^3(36N^{-120})^2=3888N^{-237}.
\]

The reviewer authored the companion exact full-density source metric;
that dependency is separately reviewed by `/root` using all 64 states
of a complete finite Fock calculation. It is not counted as an
independent result of this review. Substitution of its sharp
\(2/(1+m)\) bound into the root's complete coefficient estimate
gives \(7776/(1+m)\), and the prescribed mass cap gives exactly
\(20155392/2591\). This retains the density, both coherent source
orders and all spatial/color cross terms.

## The original physical convolution test

The label-\(J\) character of a complete unit plaquette, times the
canonical vacuum, is a gauge-invariant vector of Haar norm one.
All four loop links have label \(J\); every other link has label
zero. The finite and full kinetic coefficients coincide on every
unaffected link of this vector. The complete two-character residual
acts on the tested link with coefficient

\[
-\frac{I_{J+2}(\beta)}{2(J+1)I_{J+1}(\beta)}
\]

multiplying the original invariant derivative. The other boundary
character has zero coefficient on this entire test by exact
character convolution; it remains in the operator.

The full three-color Casimir then gives

\[
\frac{J(J+2)}{16(J+1)^2}
\left[\frac{I_{J+2}(\beta)}{I_{J+1}(\beta)}\right]^2
>\frac{3}{4\cdot16\cdot34^2}
=\frac3{73984}.
\]

Here \(J\ge62>1\) and
\(I_{J+2}/I_{J+1}\ge[1+2(J+2)/\beta]^{-1}>1/34\).
The two inverse full-kernel square roots act on finite polynomial
data and are well defined. The input is physical; the colored
outputs retain their full kinematic norm. No current or trace is
replaced by this test.

This disproves extending the small pointwise kernel quotient to the
same relative convolution bound on every physical vector. It does
**not** disprove control on the actual propagated complete current,
on the entire two-leg marked kernel, or after its original thermal
integrations.

## Replay and acceptance

The separate review program uses rational arithmetic and complete
magnetic-weight sums to check the Casimir normalization and the
constant chain. It replays the frozen author program and compares
its complete result with the committed receipt after removing only
runtime and receipt metadata. It also rehashes all five immutable
source dependencies. These are review checks of the author's two
groups, with zero additional primary groups.

The full ordered thermal boundary Gram divided by the original
\(N^3Z_Nc_2(t)\) remains unevaluated. Neither physical numerator
endpoint signs nor determinant exclusion nor the original small-ratio
criterion follows. Both original arcs, the complete current,
Pfaffian polynomials, all contacts, independent histories, Ward and
the ledger remain unchanged. New completion credit: zero.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
