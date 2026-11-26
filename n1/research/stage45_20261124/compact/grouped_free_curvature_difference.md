# One fine difference of the complete grouped curvature mean

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This is the derivative companion to
[grouped_free_curvature_mean.md](grouped_free_curvature_mean.md).
All its symbols, full aliases, exact noises, strip and Fourier
normalizations are unchanged. A fine forward difference multiplies
its complete curled alias by \(e^{iq_\rho}-1\). In a flat compact
frame this is exactly the linearization of the full covariant
difference of curvature. It does not remove an alias.

## 1. Complete nonzero-alias estimate

For a nonzero alias with
\(m=\max_\mu|\ell_\mu|\), the extra factor has the established bound
\(20m/L\). Applying it before the sum in equation (10) of the
curvature-mean proof gives
\[
 353894400\,M_KL^{-3}
       \sum_{\ell\ne0}
                    \frac1{\prod_\mu(1+|\ell_\mu|)}.
 \tag{1}
\]
The finite alias cube obeys the exact positive bound
\[
\begin{split}
 \sum_{\ell}
       \frac1{\prod_\mu(1+|\ell_\mu|)}
 &=\left(1+2\sum_{s=1}^{(L-1)/2}\frac1{s+1}\right)^4\\
 &\le(1+2\log L)^4
 \le16(1+\log L)^4 .
\end{split}
 \tag{2}
\]
Indeed the harmonic sum is at most \(\log((L+1)/2)\le\log L\).
Thus all nonzero aliases together are bounded by
\[
 5662310400\,M_K(1+\log L)^4L^{-3}
                         <2^{33}M_K(1+\log L)^4L^{-3}.
 \tag{3}
\]

## 2. The physical alias and the complete strip

In the near-zero formula (15) of the cited proof the extra factor is
\[
                e^{iz_\rho/L}-1=
                       \frac{e^{iz_\rho}-1}{L\,t_L(z_\rho/L)}.
 \tag{4}
\]
It is holomorphic through the same removable zeros. The near-zero
bound there consequently gives \(8L^{-3}\) as a sufficient row bound.

On the away domain its modulus is at most
\(3|\operatorname{Re}z|_2/L\). Multiplying the first expression in
equation (17) of that proof gives
\[
                 15552\pi^2M_KL^{-3}<2^{18}M_KL^{-3}.
 \tag{5}
\]
The complete mean remains periodic. If a fine difference crosses an
\(L\)-cell boundary, the Fourier formula already includes its actual
coarse translation; no boundary term is discarded.

Combining (3)--(5) proves the complete holomorphic row estimate
\[
 \boxed{\quad
  \|\text{one fine difference of the curvature mean}\|_{\rm row}
   \le2^{36}(1+M_K)(1+\log L)^4L^{-3}.
 \quad}
 \tag{6}
\]
It annihilates coarse gauge gradients. The same exact closed-current
filling used in the cited proof therefore gives an actual connected
representation in coarse plaquette curvatures.

## 3. Full rooted support bound and joint fixed grouping

Use \(M_{\rm curvature}(a)\) from equation (21) of the cited proof.
The four possible fine difference directions cost a factor four.
The full simultaneous rooted coefficient bound, for every fixed
fine-cell offset, is therefore
\[
 \boxed{\quad
       4M_{\rm curvature}(a)(1+\log L)^4L^{-3}.
 \quad}
 \tag{7}
\]
All periodic windings and all three adjoint coordinates are retained
as in that theorem.

For a scalar term with one curvature and one covariant curvature
difference, freeze its remaining coefficient at the flat field.
After substituting the complete linear mean, the original support
and the two attached mean supports give three root placements.
The exact four-dimensional site count and (7) then give
\[
       3L^4[M_{\rm curvature}(a)L^{-2}]
       [4M_{\rm curvature}(a)(1+\log L)^4L^{-3}]
       =12M_{\rm curvature}(a)^2(1+\log L)^4L^{-1}.
 \tag{8}
\]

Here is an explicit noncircular choice making both this bound and
the cubic bound at most \(1/32\). First set \(a_0=\sigma/8\) and
evaluate \(M_{\rm curvature}(a_0)\), independently of \(L\).
Choose \(L=3^k\), with the integer \(k\) satisfying all three
conditions
\[
\begin{split}
 k&\ge64,\\
 3^{2k}&\ge128M_{\rm curvature}(a_0)^3,\\
 2^k&\ge31104M_{\rm curvature}(a_0)^2 .
\end{split}
 \tag{9}
\]
They specify a finite explicit choice, for example
\[
 k=64+
 \left\lceil\log_3[1+128M_{\rm curvature}(a_0)^3]\right\rceil+
 \left\lceil\log_2[1+31104M_{\rm curvature}(a_0)^2]\right\rceil.
 \tag{10}
\]

To verify the logarithmic condition without an unspecified limit,
\(1+k\log3\le3k\) for \(k\ge1\).
For every integer \(k\ge64\), \(k^4\le2^{k/2}\):
it holds at 64, and its induction follows from
\((65/64)^8<2\). Also \(3/\sqrt2>2\).
Hence
\[
 \frac{3^k}{(1+k\log3)^4}
 \ge\frac{3^k}{81k^4}
 \ge\frac{2^k}{81}
 \ge384M_{\rm curvature}(a_0)^2 .
 \tag{11}
\]
This proves that (8) is at most \(1/32\).
The second condition in (9) gives the same bound for
\(4M_{\rm curvature}(a_0)^3L^{-2}\).
After fixing \(L\), any further decrease of the support exponent
preserves both positive majorants.

## 4. Scope of the nonlinear use

The exact complete scalar word decomposition in
[full_word_curvature_and_difference.md](full_word_curvature_and_difference.md)
has precisely the two remainder types treated by the linear bounds.
Their actual nonlinear mean composition is not asserted by (8).
That step needs the two-curvature error in the stationary map,
the complete supports of all unmarked coefficients, and the uniform
budget of the generated classical reference.

In particular a fixed classical remainder divided by \(g^2\)
does not become a small interaction merely because (8) is less than
one. Its exact value must remain in an admitted classical reference
or a proved coefficient-energy component. Global positive cuts and
normalized rough histories are separate requirements.
