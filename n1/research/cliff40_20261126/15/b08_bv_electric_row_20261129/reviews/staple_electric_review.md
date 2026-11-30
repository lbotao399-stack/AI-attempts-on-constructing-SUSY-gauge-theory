# Distinct review of the complete integrated electric-row bound

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #236: `f029481e684c69c9d0a0d69da4dccae9fedb08a9`;
tree `b67e0620e3d8ee4b0f5e31a34314987b7a4732df`.

**Decision:** accept the complete integrated magnetic derivative bound and
the resulting strict negative lower bound for the original electric row,
with the scope stated in the [author proof](../electric/complete_integrated_electric_row_bound.md).
No correction to the frozen author files is requested. This is a distinct
internal AI analytic review and independent exact algebra replay, not
external human review or formal proof verification.

## Complete source square

I checked the full magnetic source against the original four-leaf clover,
the original temporal-clover electric mark and the complete normalized
source theorem. The creation and annihilation orders in equations (4)
and (6) are unchanged. The full pairing density stays inside the source
and transfer factors. Its cancellation from the normalized
anticommutator is an exact identity, not a deletion from the source.

The unitary magnetic adjoint relation makes the sums of the two orders
of the four-spinor square equal. The complete spinor anticommutator
therefore gives exactly
\[
\sum_a
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
 \widehat{\sum_x\chi_a^B(x)}
=2\sum_{\substack{i<j\\x,y,c,d}}
 F_{ij}^{\,c}(x)(B_m^{-1})_{xc,yd}F_{ij}^{\,d}(y)\,I.
\]
The same expression is obtained in the reverse order. Every spatial and
color entry of \(B_m^{-1}\) is retained. The three distinct spatial
Clifford pairs have full four-spinor trace \(4\delta_{(i,j),(k,l)}\);
division by the two equal orders gives the coefficient \(2\).

For four original plaquette color vectors, the exact Cauchy identity is
\[
4\sum_{p=1}^{4}|u(p)|^2-
 \left|\sum_{p=1}^{4}u(p)\right|^2
=\sum_{p<q}|u(p)-u(q)|^2\ge0.
\]
Each full plaquette has \(|u(p)|^2\le1\), and the original curvature
vector is minus one half their sum. Thus its squared norm is at most

\[
\frac14\cdot4\cdot4=4,
\qquad
2\cdot3\cdot4=24.
\]

Together with \(B_m\succeq(1+m)I\), this proves the author's exact
complete-source bound \(24N^3/(1+m)\). It needs no independence of
neighboring plaquettes and no removal of cross-site terms.

## Both thermal arcs and the actual integrated bound

I independently differentiated both original thermal arcs. For retained
positive transfer eigenvalues \(r>s\), the unordered pair has coefficient
\[
\frac12(rs)^{t-3}(r^2-s^2)(r^t-s^t),
\qquad N=3t.
\]
The complete ordered state sum therefore has coefficient \(1/4\).
Expansion of \(r^t-s^t\) gives precisely both finite sums in the author's
equation (9), with smallest transfer exponent \(t-3\ge9\). The complete
electric anticommutator mark remains inside each commutator. No principal
derivative is substituted for it.

Both magnetic transfer factors multiply this weight by \((rs)^2\).
With the already retained eigenvalue ratio \(x=s/r\), its exact value is
\[
\frac12r^N x^{t-1}(1-x^2)(1-x^t).
\]
All equal-eigenvalue states remain with zero centered derivative. Every
equal-momentum state sector is included; independent momentum and history
labels of products of observables remain independent.

The derivative of \(x^{t-1}(1-x^2)\) is
\[
x^{t-2}\big[(t-1)-(t+1)x^2\big],
\]
so its maximum on \([0,1]\) is exactly
\[
\frac2{t+1}\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\]
The remaining factor \(1-x^t\) is strictly less than one. The complete
magnetic row bound can now be summed over all physical eigenstates.
Only at this last step do \(N^3\) and the original physical partition
cancel:
\[
\frac1{2N^3Z_N}\frac2{t+1}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}
\frac{24N^3}{1+m}\sum_r r^N
=\frac{24}{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\]
Inherited strict derivative positivity supplies a nonzero unequal-energy
magnetic transition and makes the upper inequality strict. This argument
uses neither a kinematic partition nor a different-period partition.

## Exact row consequence and its limitation

Expansion of the complete real derivative Gram gives
\[
\begin{aligned}
A+C={}&-\partial_0^c
 \left\langle\chi^E+\tfrac12\chi^B,
                 \chi^E+\tfrac12\chi^B\right\rangle_t
 -\tfrac14[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]\\
>{}&-\frac6{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\end{aligned}
\]
The first term is strictly positive by the inherited full real
two-source derivative theorem. The real combination used to expand this
square does not replace the current or the probe. Both mixed terms are
included, and the argument imposes no sign on \(C\).

The mass-cap arithmetic is exactly
\[
\frac{6\cdot2592\cdot3}{2591(N+3)}
=\frac{46656}{2591(N+3)}.
\]
The complete argument keeps the actual positive divisor \(c_2(t)\).
The resulting lower bound is negative. On the possible-zero set,
\[
\frac{\delta}{c_1\partial_0^cc_1-c_2\partial_0^cc_2}
=\frac{A+C}{G_+},
\]
and division by \(G_+>0\) does not turn that negative bound into a positive
determinant margin. The actual positive electric-row margin, physical
numerator endpoints, determinant margin and original small-ratio family
remain open. The conclusion does not require the stronger condition

\[
C>0.
\]

## Distinct exact replay and frozen bindings

The [review verifier](verify_staple_electric_review.py) imports no author
verifier. It independently checks all four spinor outputs, all three
magnetic Clifford pairs, eighteen generic curvature coefficients and all
twenty-one entries of a symmetric two-site/three-color metric. A nonzero
off-diagonal coefficient explicitly checks retention of cross-site/color
terms. These are generic algebraic variables; no physical field, source
coefficient or spectrum is assigned.

It checks both exact thermal arcs and every finite commutator term at the
additional admitted periods \(N=42,45\), the exact critical-point values,
the real square expansion and the signed-mass constants. These checks
supplement the analytic all-\(N\) proof; they are not a numerical
approximation or an evaluation of an interacting Haar center.

The frozen author verifier was replayed read-only with `python3 -I -B`.
Its entire JSON output equals its frozen receipt. All six original source
copies match their Git blobs in the complete PR #236 input tree. The
[review record](staple_electric_review.json) binds the four author files,
the six complete source copies and the review document/verifier bytes.

The author has one primary exact method group. This review contributes
zero additional primary groups and zero completion credit. Original
Pfaffian polynomials, electric boundary terms and density/source/cubic
contacts, both arcs and independent histories, actual normalization,
Ward and ledger remain unchanged. Reviewed score: \(1011/25=40.44\).

Signed: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
