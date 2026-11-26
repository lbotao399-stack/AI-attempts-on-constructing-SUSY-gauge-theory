# Distinct review of the complete reference transverse defect

26 November 2026, UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
Issue149 / PR166, original Wilson–Majorana B08.

**Decision: accepted within the stated fixed-period compact-reference
scope.** This is a separate internal AI review, not a human mathematical
review. I independently checked the analytic estimates below and ran
the frozen verifier read-only. No correction was requested.

## Frozen inputs and replay

| File | SHA256 |
|---|---|
| `reference_transverse_defect.md` | `06eb500c820c978abd74502ac9e91728c209cfc3476624b80294660ff17ebb23` |
| `verify_reference_transverse_defect.py` | `36547b5f5fdd9c0d044bc173fea013b0aa00c7b90490e2ad5f1cb81385e10e25` |
| `reference_transverse_defect_certificate.json` | `a989964e2a3899ceeb3b6d659ecba5564b286462b9e98dae05b7e4e995d83b95` |
| `source_registry.json` | `bf0e616adc737caddccf35f3be8d5e080295da82f269af14a65da4f77e67c370` |

The reviewed scientific parent is
`49e9dd7a2ae46c0b26485fc66c6e12b85be8a299`; the source registry also
retains the exact historical references of the imported determinant,
compact Ward, and original B08 statements. I compared the formulas
used here with those imported texts. The verifier checked all six
source byte counts, SHA256 values and Git blob hashes.

Command executed from this directory:

```text
python3 -I -B verify_reference_transverse_defect.py --check
```

Result: **PASS, 1,018 exact checks**, with an exact match to the frozen
certificate. The finite checks complement the analytic all-period
argument; they do not establish an interacting comparison.

## Exact original mass subtraction

I rederived the full nonzero-spatial source table from the imported
six-plane current table. The checker separately evaluates all 36 plane
pairs for each of the six displayed current traces, retaining four
spinor and three color coordinates. The mixed electric–magnetic terms
in the second trace remain.

With the dispersion variables already defined in the proof, direct
algebra gives

\[
(b-\cosh\omega_f)-\frac{(1+m)-(1+m)^{-1}}2
=\frac{w^2+\sum_j(1-\cos k_j)^2}{2b}
 +\frac{m^2w}{2(1+m)b}.
\]

The zero-spatial formulas contain both powers
\((1+m)^{N-t-1}\) and \((1+m)^{t-1}\). Their exact centered time
differences give the factor
\(((1+m)-(1+m)^{-1})/2\), with the signs stated in the proof. This
cancels both zero-spatial residuals identically, including the full
harmonic electric and magnetic entries. Consequently every mass
derivative of these zero-spatial residuals vanishes. Replacing this
factor by the bare mass leaves exactly
\(m^2c_{i,0}/[2(1+m)]\); the verifier includes this nonzero negative
control.

For every original spatial momentum, I checked

\[
E-B=\sum_{i\ne j}(1-\cos k_i)
 [w+1-\cos k_i]\cos^2(k_j/2),
\]

and the positive remainders establishing

\[
0\le E-B\le4w^2\le\sinh^4\omega_b,
\qquad 0\le E+B\le4\sinh^2\omega_b.
\]

These estimates use the full spatial cube and do not discard a
high-momentum contribution.

## Complete temporal mass convolution and residual prices

Reversing all four gamma signs in the original Wilson matrix gives
the exact scalar product
\(2b(\cosh\omega_f-\cos k_0)I\). Therefore the scalar Green function
times the spin identity is the convolution of the two complete
inverses. At the published coefficient radius \(1/(4N)\), the
weighted supremum 4 and weighted time sum \(4N\) give

\[
\sum_{n\ge0}\frac{|\partial_m^nH(u)|}{n!(4N)^n}
\le16N e^{-\omega_f\min(u,N-u)/2}.
\]

The coincident inverse contact remains in both factors. This is
essential: deleting it fails the exact scalar convolution. The
verifier checks the full 12-coordinate convolution, its mass
coefficient equation through order two, and that contact negative
control. The proof uses the entire coefficient convolution rather
than differentiating a zeroth-order absolute bound.

I checked the scalar coefficient estimates (24)–(27), using
\(1+m-1/(4N)>1/2\), \(b-1/(4N)>1/2\),
\(|m|+1/N\le1/8\), and \(w\le6\). For the first residual, the
complete discrete product rule gives the bracket

\[
32+\frac{56\sinh\omega_f}{\sinh\omega_b}
 +\frac{16|m|}{\sinh\omega_b}
 +\frac{148}{N\sinh\omega_b}.
\]

The imported full-grid bound for \(\sinh\omega_f\) changes this to
the displayed constants 1544, 3040 and 148, and multiplication by
the full clover factor gives 18528, 36480 and 1776. In particular,
the temporal-contact term \(148/N\) is included.

For the second residual I independently checked both centered
differences and the exact separation of its second bracket into
the electric–magnetic difference, the mass-subtracted scalar, and
the remaining energy factor. The coefficient prices

\[
4(|m|+1/N)w+14w^2,
\]

and

\[
32(|m|+1/N)^3\sinh^2\omega_b
 +116(|m|+1/N)\sinh^4\omega_b+171\sinh^6\omega_b
\]

follow with nonnegative remainders throughout the stated domain.
Their multiplication by the original propagators yields precisely
the constants 768, 1344 and \(384N\) in (34).

## Full spatial sums and all-order residual estimate

The complete max-norm shell cardinality is \(24j^2+2\). On each
shell \(j\le|\boldsymbol n|<2j\); the original dispersion bounds
give the geometric majorant \((2/3)^j\). I checked the six moment
constants in (35), including the factors \(16^r2^r\), and their
insertion into the two residual sums. The resulting bounds after
multiplication by \(N^7e^{N|\log(1+m)|/6}\) are

\[
186459273962717184+775306944184320N|m|
\]

and

\[
448200722991808512(1+N|m|)
 +662112829440(1+N|m|)^3
 +\frac{230408182725385880862720}{N}.
\]

For \(N\ge10^6\), each is bounded by
\(10^{18}(1+N|m|)^3\), with the exact rational rounding given in
the proof. Thus the complete residual-series estimate (38) has
the claimed \(N^{-7}\) scale. The analytic argument controls all
coefficient orders at radius \(1/(4N)\); the first two derivative
claims are consequences, not a claim of a fixed mass radius.

## Margin, quotient derivatives and uniform domain

I compared (39) directly with equation (28) of the imported
all-period determinant theorem. Its prefactor and exponential
are bounded using

\[
1+\frac1{2592}+\frac{2\pi^2}{81}<\frac54,
\qquad
\frac{2\pi}{\sqrt{1-1/2592}}
 +\frac{2\pi^2}{9(1-1/2592)}
<\frac{26741}{3150}<9.
\]

Together with \(\sinh(2/3)\ge2/3\),
\(\sinh^2\pi<3^7/4\), and \(e<3\), the exact surviving
constant is greater than

\[
\frac{49152}{25\cdot3^{16}}
=\frac{16384}{358722675}>\frac1{25000}.
\]

This proves the stated positive denominator floor with no hidden
period dependence. The exact mass subtraction cancels from the
mixing numerator. Both complete current products give
\(8\cdot10^{27}N^{-11}(1+N|m|)^3
e^{-N|\log(1+m)|/3}\). Dividing by the floor gives the constant
\(2\cdot10^{32}\) and the \(N^{-2}\) scale in (4).

The denominator coefficient bound imported from the preceding mass
theorem gives the relative budget
\(2\cdot10^{29}(1+M)e^M\). I rederived the first and second quotient
rules, retaining all four second-derivative terms. Their prices are
respectively \(4[1+2\cdot10^{29}(1+M)e^M]\) and
\(32[1+2\cdot10^{29}(1+M)e^M]^2\) times the zeroth
numerator-to-floor budget, as stated in (5)–(6).

Finally,
\(N\ge10^{17}(1+M)^2e^{M/2}\) implies both \(N\ge10^6\)
and the signed mass cap, since \(M/(1+M)^2\le1/4\).
It gives \(|A_{\rm ref}|\le1/[50(1+M)]\). The exact current and
Ward identities then yield the strict Wronskian floor,
the relative defect bound \(1/99\), the determinant comparison,
and the two displayed chain-rule prices. No unproved interacting
mixing bound is used in this deduction.

## Scope decision

The accepted result concerns the complete compact reference limit
at each fixed period, followed by the explicit uniform scaled-mass
estimates in the stated domain. It is stronger than a calculation
of a selected momentum: all momenta, all six clover planes, the
harmonic curvature and both thermal images are included before
the estimates.

It does not control the original interacting source-factor error,
the full physical six-fermion defect square, or either independent
coarse integration. No conclusion here replaces the fixed bare
trajectory \(g_N^2=K_0/\log N\), supplies its endpoint signs, or
establishes the required physical slope. The common physical
partition still cancels from the Ward ratio; no quantitative
partition floor or new C15 prerequisite was introduced.

**Original B08 remains open. Accepted Wilson score: 40.**
