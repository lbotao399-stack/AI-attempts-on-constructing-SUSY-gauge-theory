# A uniform one-quarter matrix margin with the complete compact contribution

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Author: OpenAI ChatGPT, GPT-6 Astra Pro, coordinating research agent.
Task cliff40-16, Issue #150, Wilson–Majorana B08. This supplement concerns
the complete compact leading covariance in
[compact_negative_thermal.md](compact_negative_thermal.md), not an estimate
for the interacting matrix at a specified finite stiffness.

The original Maxwell comparison and its source normalization remain as
proved in [wide_negative_thermal_comparator.md](wide_negative_thermal_comparator.md).
Here the compact electric and magnetic zero contributions are retained in
the proportions derived by the pinned
[compact source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d1780556db6877e8de47bc1bfd4e7d08b2d101c/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_period_compact_ward_sign.md).
The nonzero spatial modes are unchanged. All physical clovers, both
fermion arcs, both photon arcs and the full spatial sum are kept.

## 1. Statement and exact certificate

Use the original two complete current norms and mixed readings, with
the original centered time difference, at mass \(-1/2\) and time \(N/3\).
For every integer \(N\ge96\) divisible by three, the matrix

\[
\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}
\]

has determinant less than \(-7/16\) and squared Frobenius norm less than
\(49/16\). The Frobenius norm is the square root of the sum of the four
squared entries. The product of the two singular values is the absolute
determinant, and the larger singular value is at most the Frobenius norm.
Consequently its smaller singular value is strictly greater than

\[
\frac{7/16}{7/4}=\boxed{\frac14}.
\tag{1}
\]

The [exact verifier](verify_compact_uniform_matrix.py) proves these
inequalities uniformly on four intervals of reciprocal period. It uses
only integer and rational outward arithmetic. These are intervals of the
continuous variable \(1/N\), including its limiting value zero, not
samples of finitely many periods.

Every entry in the next two columns is an outward rational upper bound,
with the displayed integer divided by \(10^{12}\).

| Period interval | Upper bound for determinant, multiplied by \(10^{12}\) | Upper bound for squared Frobenius norm, multiplied by \(10^{12}\) |
|---|---:|---:|
| \(96\le N\le128\) | \(-459815026167\) | \(3039666369581\) |
| \(128\le N\le192\) | \(-460767317986\) | \(2734538586095\) |
| \(192\le N\le384\) | \(-455660505375\) | \(2469263457347\) |
| \(384\le N<\infty\) | \(-449220494249\) | \(2220629110577\) |

Thus the two strict tests in (1) follow from exact integer comparisons.
The entire finite prefix \(N=36,39,\ldots,93\) is checked separately by
[verify_compact_negative_thermal.py](verify_compact_negative_thermal.py).
There its determinant is less than \(-1/2\) and its squared Frobenius
norm is less than four, again giving a smaller singular value greater
than \(1/4\). The combined margin therefore covers every required period.

## 2. The complete spatial complement

The verifier encloses every momentum with centered integer coordinates
\(|n_i|\le32\) explicitly, using exact permutation and independent sign
multiplicities. Since \(2\cdot32<96\), no such coordinate is a Nyquist
coordinate at any period in this argument. These multiplicities cover
\(65^3-1=274624\) nonzero modes. The complement is bounded in absolute
value below and added to every row; no spatial mode is removed from the
observable.

Use the inherited notation \(r=|n|\),
\(w=2\sum_i\sin^2(\pi n_i/N)\) and
\(\omega=2\operatorname{arsinh}\sqrt{w/2}\).
For the entire centered spatial cube,

\[
w\ge\frac{8r^2}{N^2},\qquad 0\le\frac{2r}{N}\le\sqrt3.
\]

The function \(\operatorname{arsinh}(s)/s\) decreases on positive
arguments. The exact rational series estimate

\[
\frac{\sinh(3\sqrt3/4)}{\sqrt3}
=\frac34\sum_{j=0}^{\infty}
  \frac{(27/16)^j}{(2j+1)!}<1
\]

is checked by summing through \(j=11\) and bounding the remaining terms
by their geometric majorant with ratio \((27/16)/(26\cdot27)\).
It implies \(\operatorname{arsinh}(s)\ge3s/4\) for
\(0\le s\le\sqrt3\). Hence

\[
N\omega\ge3r.
\tag{2}
\]

Equation (2) sharpens the exponential factor in the complete single-mode
bound of Section 4 of the earlier proof. The contribution of any nonzero
mode to either full norm, and the absolute value of its mixed reading,
are bounded by

\[
1160r e^{-r}N^{-4}2^{-N/3}.
\]

Each centered derivative multiplier has absolute value less than 63,
by the original bounds \(e^{E_{\rm f}}<9\) and \(e^\omega<14\).
For the shell with \(q=\max_i|n_i|\), there are at most \(26q^2\)
momenta and \(q\le r<2q\). Since \(e^{-1}<3/8\), the complete
complement contributes at most

\[
60320\sum_{q=33}^{\infty}q^3(3/8)^q
=\frac{1245406750845874976184579}
        {38685626227668133590597632000}
\tag{3}
\]

to each full norm after multiplication by \(N^4 2^{N/3}\).
It contributes at most 63 times (3), in absolute value, to either
centered derivative row. The norms use the interval from zero to (3),
because each original full-current mode weight is nonnegative; the
derivative rows use the symmetric interval with both signs. The
weighted-variance proof of that nonnegativity is retained from the
earlier theorem.

## 3. Enclosing the explicit modes for a whole interval of periods

All pole and clover variables in this section have the meanings in
equations (7)–(12) of the earlier proof. Write the coefficients as
functions of \(1/N\) before evaluation, so that no indeterminate product
of zero and infinity is used at the limiting endpoint.

In particular \(N\sin(\pi n_i/N)\) extends continuously there with value
\(\pi n_i\). The function \(\sin z/z\) decreases on
\([0,\pi/2]\): the numerator of its derivative has derivative
\(-z\sin z\le0\) and value zero at zero. Its extrema therefore give
the coordinate intervals. The intervals for \(\cos^2(\pi n_i/N)\)
follow from the same endpoint sine enclosures.

The original exact Wilson identity is

\[
\cosh E_{\rm f}-\frac54
=\frac{w/2+w^2-\sum_i y_i^2}{2A}\ge0.
\]

Integrating the derivative of the inverse hyperbolic cosine gives

\[
\frac{N(\cosh E_{\rm f}-5/4)}{3\sinh E_{\rm f}}
\le\frac N3(E_{\rm f}-\log2)
\le\frac{4N}{9}(\cosh E_{\rm f}-5/4).
\tag{4}
\]

The two bounds in (4) extend continuously to zero as \(1/N\to0\).
Likewise the exact integral for the inverse hyperbolic sine yields

\[
\frac{2N\sqrt{w/2}}{3\sqrt{1+w/2}}
\le\frac{N\omega}{3}
\le\frac{2N\sqrt{w/2}}3.
\tag{5}
\]

After the same positive factor \(2^{-N/3}\) is extracted from every
row, the two fermion arcs are exactly

\[
e^{-N(E_{\rm f}-\log2)/3},\qquad
2^{-N/3}e^{-2N(E_{\rm f}-\log2)/3}.
\]

The two photon arcs are \(e^{-N\omega/3}\) and
\(e^{-2N\omega/3}\). Both thermal divisors are retained.
In the four intervals, the backward fermion factor \(2^{-N/3}\) lies
between zero and, respectively,
\(2^{-32},2^{-42},2^{-64},2^{-128}\). The fermion vacuum divisor lies
between one and, respectively,
\(1+2^{-96},1+2^{-128},1+2^{-192},1+2^{-384}\).
Zero is an enclosure endpoint, not an instruction to omit the backward arc.

The centered derivative is evaluated algebraically as

\[
-\sinh(fE_{\rm f}+g\omega)
=-f\sinh E_{\rm f}\cosh\omega
 -g\cosh E_{\rm f}\sinh\omega,
\qquad f,g\in\{1,-1\}.
\]

The program sums all four orientations and both original spin rows using
the complete clover coefficients. For the compact spatial-zero
contribution, the electric term is two thirds of the old electric arc
in that spin and the magnetic term is one third of the old arc in the
opposite spin. The full norm contains both; the electric mixed reading
contains its electric part. The centered derivative is applied before
forming either complete determinant.

## 4. Arithmetic, dependencies and scope

The certificate imports only the reviewed interval arithmetic, Machin
identity and sine remainder from
[verify_wide_negative_thermal.py](verify_wide_negative_thermal.py), binding
that file to SHA-256
`aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25`.
Interval endpoints have the original 176-bit dyadic denominator.

For each nonnegative exponential argument, the program divides the
argument by powers of two until its upper bound is at most \(1/8\),
sums the alternating exponential series through degree 31 and adds
the positive degree-32 remainder enclosure. Repeated outward interval
squaring restores the original argument. Integer square roots use
outward floor and ceiling. Every operation includes its rounding loss.
The displayed decimal-looking outputs are integer fractions with
denominator \(10^{12}\); no floating-point value decides an inequality.

Reproduce from this directory:

```sh
python -I -B verify_compact_uniform_matrix.py
```

The [execution receipt](compact_uniform_matrix_receipt.jsonl) records
all four complete uniform enclosures. Distinct internal AI review is in
[compact_uniform_matrix_review.md](compact_uniform_matrix_review.md).

Together with the finite prefix, the proved tolerance for preservation
of the negative compact determinant is \(1/4\) in operator norm.
The [actual current-domain proof](compact_mass_domain_and_current_positivity.md)
makes the actual normalized matrix well defined at mass \(-1/2\) for
every positive stiffness. Its comparison with this compact matrix at
\(\beta_N=4\log N\) is still unproved. No scoring change follows from
the uniform compact margin alone.
