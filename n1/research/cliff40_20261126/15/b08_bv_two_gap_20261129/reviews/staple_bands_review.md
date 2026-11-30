# Distinct review of the complete two-gap bounds

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #238: d2523fc3f19e31023578dde473d782831036443c;
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.

**Decision:** accept the [complete two-gap theorem](../bands/complete_actual_two_gap_bounds.md)
with its explicit scope. The current-relative exponential moment,
complete tails, two-orientation magnetic budget and improved negative
electric-row lower bound are established. No positive lower value for
the shifted square in a prescribed middle band is supplied. No author
correction is requested. This is a distinct internal AI analytic review
and independent exact replay, not external human review or formal
proof-system verification.

## 1. Actual-current moment and both arc weights

The short-source ratio in author equation (5) is the original complete
physical-source supplier. Its kinematic top norm is used only as an
upper scale for the original physical transfer eigenvalues; it does
not replace the physical partition or source trace.

I independently checked the complete paired ordinary weight
\[
\frac12\left(u^{t-2}v^{2t-2}+u^{2t-2}v^{t-2}\right).
\]
For \(u\ge v>0\), its order-\(t-1\) transition moment is exactly
\[
\frac12\left(u^{N-3}v^{-1}+u^{2t-3}v^{t-1}\right).
\]
The difference from the two complete inverse moments, multiplied by
\(2uv\), is
\[
u(1-u^{N-3})+v(1-u^{2t-2}v^{t-1})\ge0
\qquad(0<u,v\le1).
\]
The exchanged orientation has the same bound. The inherited bilateral
Jensen estimate for the denominator has exponent \(N-4\). The upper
inverse moment contributes one additional power, giving \(N-3\).
Since \(N-3=3(t-1)\), concavity at every \(0\le q\le t-1\) proves
the exact exponent \(3q\) in author equation (6). The denominator
throughout is \(N^3Z_Nc_2(t)\) for the same complete current and mass.

The ordered derivative coefficient is exactly
\[
\frac14(rs)^{t-3}(r^2-s^2)(r^t-s^t).
\]
For an unordered pair it is one half; on the middle source the two
outer transfer factors add \((rs)^2\). The derivative/ordinary ratio
is therefore \(\sinh E\,\tanh(tE/2)\), as stated. Every equal-energy
state retains its ordinary-current contribution and zero derivative.
Every common-momentum sector remains in each trace; independent
histories and momenta in products are not identified.

The low-tail monotonicity and both high-tail estimates follow with the
stated factors \(1/4\) and \(1/2\). At the supplied upper threshold,
\[
(N-3)-4(t-2)=-(t-5),
\]
so the current-relative high-tail exponent is correct. The source
inverse already supplied by the inherited theorem is the only inverse
moment used.

## 2. Full magnetic budget and exact optimization

The complete magnetic square is bounded by \(24N^3/(1+m)\) in both
coherent orders. Pair symmetry consequently gives one complete budget
\[
\sum_{r>s,a}(r^N+s^N)
|\langle r|\widehat{\chi^B_a}|s\rangle|^2
\le\frac{24N^3}{1+m}Z_N .
\]
Combining this with the exact paired derivative weight proves the
coefficient \(12/(1+m)\) and denominator \(1+e^{-3tE}\). The maximum
of the two band suprema for a union correctly spends this one row
budget once. Adding two separate complete magnetic budgets would
give a weaker estimate.

The scalar function is exactly
\[
\frac{e^{-(t-1)E}(1-e^{-2E})(1-e^{-tE})}{1+e^{-3tE}}
=\frac{2\sinh E\,\sinh(tE/2)}{\cosh(3tE/2)}.
\]
Its logarithmic derivative is strictly decreasing from positive
infinity to \(-(t-1)\); hence there is one interior maximum.
The low-tail estimate \(tE_-^2\) retains the full denominator.
The high-tail bound \(e^{-(t-1)E_+}\) is also valid.

I independently verified the \(t=12\) maximum by an exact Sturm
calculation, importing no author code. After removing the endpoint
factor from the derivative numerator, the remaining polynomial has
degree 48 and exactly one root in \((1/2,1)\). Independent rational
root isolation gives
\[
\frac{5654004465921013}{6401191453628274}
<
e^{-E_{\mathrm{maximum}}}
<
\frac{19548255439036731}{22131592998188561}.
\]
Exact interval evaluation reproduces
\[
\frac{42973550118824234273955}{10^{24}}
<
\sup_{E>0}\frac{2\sinh E\,\sinh(6E)}{\cosh(18E)}
<
\frac{42973550118824234273956}{10^{24}}.
\]
These values concern only the universal weight function, not physical
transfer eigenvalues.

For fixed \(u=tE/2>0\), the derivative of \(t\sinh(2u/t)\) is
\[
\sinh(2u/t)-(2u/t)\cosh(2u/t)<0.
\]
The all-\(t\) estimate \(13/(25t)\) therefore follows from the exact
\(t=12\) upper value. I checked all constants:
\[
12\cdot\frac{13}{25}=\frac{156}{25},\qquad
\frac14\cdot\frac{156}{25}=\frac{39}{25},\qquad
\frac{39}{25}\cdot3\cdot\frac{2592}{2591}
=\frac{303264}{64775}.
\]
The new negative row bound is strictly stronger than the previous
one: the previous \(t\)-scaled quarter budget exceeds
\(6(12/13)e^{-1}>24/13>39/25\).

## 3. Complete combinations and the remaining margin

On every part of the original transition partition,
\[
\chi^E=\chi-\chi^B,\qquad
\chi^E+\chi^B/2=\chi-\chi^B/2.
\]
The positive derivative forms and these exact full-source relations
justify both triangle bounds, with both mixed entries retained.
They do not restrict the state space or replace a physical source.

The complete square identity remains
\[
[A+C]_{\mathrm{part}}
=
\left[-\partial_0^c
\langle\chi^E+\chi^B/2,\chi^E+\chi^B/2\rangle_t
\right]_{\mathrm{part}}
-\frac14[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{\mathrm{part}}.
\]
Strictness of the inherited total derivative Gram does not locate a
positive amount of shifted-source weight in a prescribed band.
The certified middle-band lower bound is zero. Tail control and
the improved negative row estimate consequently do not establish
positive \(A+C\), numerator endpoints, a determinant margin or the
original small-ratio criterion.

All bounds retain the actual \(c_2(t)\), full density and Pfaffian
sources, both electric orders, every contact and both thermal arcs.
Ward and ledger are unchanged. Reviewed score: \(1011/25=40.44\);
zero completion credit.

## Frozen replay and bindings

The read-only author command uses python3 -I -B and returns its entire
receipt. Its stdout was compared byte for byte with the frozen
receipt. All six complete source copies match the Git blobs at
their original paths in the fresh PR #238 tree.

The [independent verifier](verify_staple_bands_review.py) checks both
original arcs at additional admitted periods \(N=45,48\), the positive
inverse-moment remainder, every normalization exponent, the exact
Sturm root and maximum interval, the mass-cap constants and complete
original Gram expansion. It imports no author program. Its default
stdout is a compact pass/binding summary.

The [review record](staple_bands_review.json) binds four author files
and six complete source copies, with separate hashes for this review
and its verifier. The author contributes one primary exact method
group; this review contributes zero additional primary groups.

Signed: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.

