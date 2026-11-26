# Distinct review: actual physical first-response Gram inequality

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/b08_determinant_signal.

**Decision: PASS as an exact finite-regulator physical response inequality.**
This is a separate internal AI analytic review and read-only verifier replay,
not external human refereeing or a formal proof. During development the
reviewer required the underlying real Hilbert form, the complete source
derivatives, and an actual coupling differentiability argument for the
kinetic square root. The author supplied the frozen derivation reviewed here.
These interactions are disclosed; this was not a blind review.

The accompanying receipt pins the proof, verifier, certificate, source
registry, and review. I ran the frozen --check command independently. It
passed 1,519 certificate checks and the separate certificate comparison,
for 1,520 read-only checks. All nine imported source identities passed.

## Physical source normalization and domain

I compared the complete coherent source convention with the imported
canonical mass-response and four-step source theorems. The canonical
matrix B_m is independent of the hopping normalization; the pairing
matrix is independent of the mass. Multiplication by 2 kappa changes the
full density by exactly its 6 N cubed scalar power. The corresponding
source-degree factor cancels the canonical field conversion for every
complete ordered monomial, including contacts. The full Berezin Jacobian
then cancels the common density scalar. Differentiating the canonical
marked kernels consequently accounts for every original response; no
additional degree-dependent hopping derivative is missing.

The four-step source kernels and their adjoints are the complete physical
strip objects already proved in the parent. The exact centered differences
remain the two ordered products with T squared. Their derivatives must hit
the complete source kernels as well as every propagating transfer factor.
The stated separation 5 through N minus 5 makes the two marked strips
disjoint. For t=N/3 this requires N at least fifteen and divisible by three.

The local positive-matrix estimate is valid for fixed finite N on compact
parameter rectangles inside beta positive and m greater than minus one.
In the unpaired occupation density, every eigenvalue is a product of a
subset of the eigenvalues of B_m, so its lower bound is
min(1,1+m) to the power 6 N cubed. Conjugation by the full pairing
exponential gives precisely the stated exponential norm factor. I checked
the Sylvester integral for its square-root derivative. This proves finite
existence; it is not a cutoff-uniform estimate or a physical energy bound.

The actual Wilson kinetic eigenvalue is

\[
\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta}
=e^{-\beta}\left(\frac\beta2\right)^l
\sum_{k\ge0}\frac{(\beta^2/4)^k}{k!(l+1+k)!}.
\]

The ratio identity between successive summands gives the claimed bound on
its logarithmic beta derivative. The polynomial representation dimensions
times the square root of the factorial majorant are summable. Thus the
half kinetic kernel and its first derivative are bounded continuous
kernels and Hilbert–Schmidt. This argument retains every character and
does not assume a uniform lower kinetic eigenvalue.

## Complete integer products and real first marks

The factors in equation (11) multiply by their adjoints to exactly T to
the stated integer power. The derivative is a finite ordered product sum,
and all trace-ideal assertions follow from the half kinetic kernel and its
derivative. No physical spectral decomposition or inverse physical transfer
is needed. I checked the normalization and orientation of equation (14)
against the parent's full graded trace: its squared chi norm is exactly
N cubed times Z_N times c_2. The same positive scalar normalizes every
complete source column, so the partition cancels before estimation.

The real inner product takes the real part of the full complex trace. It
keeps both real and imaginary matrix coordinates. Differentiation of the
unit chi norm therefore gives precisely the orthogonality used in equation
(17). Treating the complex inner product itself as zero would be false;
the verifier contains an explicit complex negative control for that error.

I expanded all sixteen terms of the two-copy first-mark norm. After the
unit-norm derivative identity, its five surviving terms are exactly those
of equation (17), including both negative squares and the negative mixed
term. For the gamma-zero companion, self-adjointness and the square-one
identity give equation (21). These are nonnegative complete real Gram
expressions, with no field coordinate removed.

The full pairing of the two antisymmetric tensor expressions equals minus
twice the original determinant divided by c_2 squared. Differentiating
both factors gives the two terms in equation (20); applying Cauchy–Schwarz
at this stage proves the claimed inequality. It does not follow from
differentiating the earlier value-only inequality. Taking the original
centered T current gives the physical determinant response. Taking the
centered S current and the original Ward identity gives the actual defect
response with its correct minus sign.

The c_2 positive chart is explicit. On a nonzero original determinant
domain it is automatic from the positive mixed-source form. At c_2 zero
the normalized assertion is not made; positivity instead forces all the
relevant chi readouts to vanish. No quantitative partition floor is added.

## Connected cancellations and scope

I checked the common positive scalar normalization cancellation at the
complete column level, including its derivative. I also expanded the
parameter-dependent affine source cancellation: both the mass derivative
of its coefficient and the implicit derivative of chi appear before they
cancel in the full two-copy expression. The parent's physical Ward strip
identity supplies this cancellation for the actual complete B_0 source.
Its implicit action and thermal responses remain in the first-mark Gram.

The fixed bare-beta derivative and the fixed output-beta_0 directional
derivative remain separate. The latter is used only where the originally
defined coupling coordinate has nonzero beta derivative. No trajectory
domain or inverse-coupling estimate is inferred from this algebra.

The verifier's 128-state calculation is explicitly an auxiliary complete
thermal algebra fixture. It keeps six complex modes, all 64 occupation
states, two auxiliary gauge states, all four spinor positions, three colors,
and all six clover planes. It independently computes the full thermal
readouts, their derivatives, and their partition cancellation. Its 10,752
source entries and 43,008 marked entries are all retained. Omitting the
complete source-kernel derivative fails the included negative control.
The fixture does not replace the physical compact gauge Hilbert space;
the physical differentiability proof is the analytic argument above.

The result supplies an actual physical inequality, but its complete first-
mark Grams have not been shown uniformly small at the B08 signal scale.
No critical-mass matching, endpoint signs, or physical slope is inferred.
No correction to the frozen component was needed. B08 remains open and
the accepted Wilson score remains 40, with no physical spectral-gap or
infinite-volume clustering prerequisite.
