# Root-independent local terminal positivity screen

This is a local consequence of the inverse-free derivative envelopes in
[#282](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/282),
not a construction of the original Wilson root. Use its supplied common
RG comparison at fixed coarse cutoff, with normalized terminal
\(B=Z/Y\) and nonnegative absolute Berezin envelope \(M\).
Assume the depth-uniform center anchor \(B(0)/M(0)\ge\theta_*>0\)
and its existing bounds \(|B'(x)|\le C V M(x)\),
\(M(x)\le M(0)e^{D V|x|}\). The second bound follows from the body
log derivative and soul norm triangle along a fixed chart with
the same Berezin norm and gauge normalization. These hypotheses
do not require a Ward root.

Integrate the first bound from the center before taking any inverse.
For \(D>0\) and where its bracket is positive, one obtains
\[
 \frac{B(x)}{M(x)}\ge e^{-DV|x|}
 \left[\theta_*-\frac CD(e^{DV|x|}-1)\right].
\]
For \(D=0\) this reads \(\theta_*-CV|x|\).
Using \(e^{y}\le(1-y)^{-1}\) for \(0\le y<1\), or
\(e^{-y}\ge1-y\), the simpler lower is
\(\theta_*-V|x|(C+D\theta_*)\) while positive.
Thus \(|x|\le\theta_* /[2V(C+D\theta_*)]\) guarantees a lower
\(\theta_*/2\) if the original fixed chart exists throughout.
This can replace the full-path positivity input locally. The center
ratio and radius can be very small. No proof puts the physical
signed Ward root in that neighborhood, and a supplied RG history
is still needed. Even a bounded derivative with positive center
does not give global positivity: a skew factor
\((\theta+x)\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\)
gives a real zero at \(-\theta\).
