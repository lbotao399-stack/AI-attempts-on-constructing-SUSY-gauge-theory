# Relative high-gap removal for the physical spatial Ward plane

Use the two genuine projected plane measures \(G_\sigma\) and their
original signed-vacuum normalization in
[physical-time propagation](full_spatial_physical_clock.md).
Here \(m\in[-b/\beta,C_0/\beta]\), \(b<77/100\), \(t=N/3\),
and \(R\) is the stated multiple of \(\beta^{1/64}\). For the
common signed transfer energy \(E\) there are positive matrix
measures \(d\mathcal{G}_{\sigma,t}(E)\), propagated to lag
\(t+v\) by \(e^{-vE}\). Both thermal sides and both spin
projections are kept.

Take \(s=\lfloor N/12\rfloor\). For any matrix element in a bounded
source direction and a weight satisfying \(|f(E)|\le C e^{|E|}\),
the contribution from \(|E|>K/R\) has operator norm at most
\[
 C e^{-(s-1)K/R}
   \big(\|G_\sigma(t-s)\|+\|G_\sigma(t+s)\|\big).
\]
This follows from
\(e^{|E|}1_{|E|>K/R}\le e^{-(s-1)K/R}(e^{sE}+e^{-sE})\),
and polarization of the positive matrix measure. In particular,
ordinary sources and centered-difference sources, whose exact
multipliers are \(1\) and \(\sinh E\), are covered. No extrapolation
from fixed fine lags is used for the tail step. The original two
spatial plane marks have bounded canonical norm (up to the
explicit polynomial cutoff factors if using a different fixed
normalization). Thus the ordinary rows and the moved-clock
rows here are at most polynomial in \(N,\beta\), uniformly
in the stated window. Real bounded changes of spin and source
basis do not change this conclusion.

Apply the bound to each complete one-history input before taking
any of the original quadratic signed wedges. For fixed \(K\),
telescoping the product incurs one such high-gap error and
one row with polynomial upper bound. This does not replace
the independent histories by a pointwise product. With a fixed
sufficiently large \(K\), for example \(K=1024\), the error is
exponentially small also relative to the *proved* comparison
scale
\[
 \lambda_{\min}\mathcal W(t)
   \ge c g^4 R^{-17}\exp[-64(t-R)/R].
\]
Indeed \(sK/R\) has coefficient \(K/12\) in \(N/R\), exceeding
\(64/3\) from that lower bound; all polynomial factors are
absorbed by the strict exponential difference. The result is
an additive cutoff with explicit relative accuracy against the
positive full-current Wronskian scale.

The retained gap range is only \(O(1/R)\), not \(O(\log N/N)\).
The original signed numerator can be much smaller than the
Wronskian, and the physical signed determinant and its margin
are still unproved. This comparison cannot sign the surviving
low-band wedge. It does not apply at the fixed negative endpoint
\(m=-1/2592\), which eventually lies outside this shrinking window.

## Relative moments of each physical Gram

The same proof gives genuine matrix bounds, not just entry estimates.
The forward band lower in the same projected spin reads
\(G_\sigma(t)\succeq c g^2R^{-8}e^{-32(t-R)/R}I\).
Comparison to the neighboring clock upper bounds above therefore
implies, for any fixed sufficiently large \(K\) and all \(y\ge0\),
\[
 \int_{|E|\ge(K+y)/R}d\mathcal G_{\sigma,t}(E)
 \preceq C e^{-cN(1+y)/R}\,G_\sigma(t).
\]
This is Loewner order: apply the two Laplace weights to each fixed
vector and use the same lower for its existing Gram. Polynomial
factors are absorbed by choosing \(K\) strictly above the exponent
needed for \(32(t-R)/R\). Integrate the tail on each vector to get
\[
 \int |E|^j e^{c_1R|E|}\,d\mathcal G_{\sigma,t}(E)
       \preceq C_{j,c_1} R^{-j}G_\sigma(t)
\]
for each fixed \(j\ge0,c_1\ge0\) and sufficiently large \(N\);
the low region contributes the stated constant, and \(N/R\to\infty\)
absorbs \(e^{c_1 y}\) on the tail. In particular the absolute
quadratic form of a centered first difference is \(O(R^{-1})\)
in the **same physical plane Gram**, and its centered second
difference is positive and \(O(R^{-2})\) there. The constants are
independent of the plane test vector, including the mixed electric–
magnetic direction. This improves an absolute entrywise difference
estimate but does not establish signs for signed wedges.

For a sharper estimate of the reversed image alone, the original
[coherent spin reversal](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md)
identifies its negative \(E\) projection with the conjugate opposite
spin at positive \(E\), and relative weight \(e^{-(N-2t)E}\).
Hence for \(j>0\) its absolute \(j\)-moment is bounded by
\((j/[e(N-2t)])^j\overline{G_{-\sigma}(t)}\).
This is relative to the *opposite* spin Gram, not a claim about the
forward band of the original spin. Degenerate gaps have zero
weight for \(j>0\).

The cutoff also controls the omitted positive pair in the Wronskian
matrix itself. Write \(h=N/2-t\). In the original midpoint
representation its positive coefficient is
\(2(\sinh E_i-\sinh E_j)\sinh[h(E_i-E_j)]\).
It is bounded by
\[
 (|E_i|e^{|E_i|}+|E_j|e^{|E_j|})
   (e^{h(E_i-E_j)}+e^{-h(E_i-E_j)}).
\]
Each summand is a product of the two true physical-clock orientations,
one with a derivative weight. For a retained/dropped pair the preceding
exponential derivative-weighted tails therefore apply, giving
\(0\preceq\mathcal W_{\rm tail}\preceq Ce^{-cN/R}\mathcal W\)
after paying the explicit lower eigenvalue bound. For the signed
secants one multiplies back by their original pair weight first,
cancelling the apparent inverse slope. The electric ratio numerator
\(|A_i d_i|\) is bounded by \(C\operatorname{tr}H_i\) by positivity
of the source plane; no bounded ratio \(d_i\) is required when
\(A_i\) is small. This is why the signed numerator and determinant
cutoff estimates do not need separate amplitude-ratio hypotheses.

Finally the same donor's fine growing-clock mass calibration implies
\(R^4\mathfrak m_N=21/2+o(1)>0\) uniformly for
\(-b/\beta\le m\le0\) when \(R=o(\beta^{1/64})\), since
\(|m|R^4\to0\). Even a formal cancellation with the bare negative
term would require \(R\) of order \(\beta^{1/4}\), outside that
proved clock regime. This says nothing about its sign at \(N/3\).
