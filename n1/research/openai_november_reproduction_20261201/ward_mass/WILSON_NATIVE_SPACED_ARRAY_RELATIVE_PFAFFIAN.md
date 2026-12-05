# Relative determinant and mass-score factorization for true compact spaced arrays

This extends the full-real-mass one-spatial-bond AP Pfaffian
orientation result to a quantified **normalized reference comparison**
on the actual many-bond family. Use even isotropic \(N^4\) with
\(N\ge36\), real \(m\ge-1/2\), \(|m|\ge\mu\) for
\(0<\mu\le1/2\). Release any sets of time levels on \(M\) spatial bonds
whose origins have max-distance at least \(R\); all other adjoint links
are flat identity. The fixed fundamental exterior may consist of any
center links. All varied SU(2) links have their whole compact Haar
domain; both AP images and faithful complete Majorana Pfaffian are
unchanged. This is a restricted physical family, not the unrestricted
Wilson measure.

Let \(p\) be its physical vacuum, \(p_0\) the free AP vacuum, and
\(p_a\) the same free-exterior vacuum with only the actual \(a\)-th
chain varied. The previously proved full compact array bound gives
all of them positive for separation \(R\ge t^{-1}\log(10^{10}/\mu)\),
\(t=\mu/24\), \(R\le N/4\). On the compressed spin-color bond
endpoints, write \(B=\operatorname{diag}(B_a)\) for the actual hopping
updates and \(H=(H_{ab})\) for the true free Green compression. Set
\[
 J=\operatorname{diag}(I+H_{aa}B_a),\qquad
 K=J^{-1}(H-\operatorname{diag}H_{aa})B .
\]
Then \(I+HB=J(I+K)\) algebraically. In particular
\[
 \log\frac{p/p_0}{\prod_a(p_a/p_0)}
   =\tfrac12\operatorname{Re}\operatorname{Tr}\log(I+K).
\]
Here the real-part formula is for the **exact** positive Pfaffians,
not discarding their phase. Norm convergence follows from the
same-bond bound \(\|H_{aa}B_a\|<.996\) and the spatially weighted
off-diagonal bounds, increasing the fixed constant inside the stated
spacing logarithm if necessary to guarantee \(\|K\|\le1/2\).
No angular cutoff, trajectory proximity or low-rank saddle expansion
is used, and there is no division by a Pfaffian on an arbitrary
unrestricted gauge background.

With the true max-distance on periodic space and the same fixed
weight \(e^{t d_{\rm sp}}\), \(\|H_{ab}\|\le C\mu^{-1}e^{-t d(a,b)}\)
and \(\|\partial_m H_{ab}\|\le C\mu^{-2}e^{-t d(a,b)}\) for
\(a\ne b\), from the weighted free inverses \(D_0^{-1}\) and
\(-D_0^{-2}\) respectively. The diagonal inverse \(J^{-1}\) is
uniformly bounded (at most 250), and the diagonal derivative is
bounded by the already proved \(\|H'_{aa}\|<2\); hence the same
bounds, with larger absolute constants, apply to \(K,K'\).
Any off-diagonal bond block has rank at most \(12N\). The spacing
and polynomial shell-count imply
\[
 \|K\|_{\rm HS}^2\le C\mu^{-2} N M e^{-2tR},\qquad
 \|K'\|_{\rm HS}^2\le C\mu^{-4}N M e^{-2tR}.
\]
For example, use the bound \(\#\{b:jR\le d(a,b)<(j+1)R\}
\le 10^4(j+1)^3\); the exponential sum has the first-shell factor
\(e^{-2tR}\) with a uniform remainder. All terms are independent of
the active time set within a chain.

Both \(K,K'\) have exactly zero block diagonal, so the linear trace
vanishes. The convergent trace logarithm and two HS factors give
\[
 \left|\log\frac{p/p_0}{\prod_a(p_a/p_0)}\right|
   \le C\mu^{-2} N M e^{-2tR},\qquad
 \left|\partial_m \log\frac{p/p_0}{\prod_a(p_a/p_0)}\right|
   \le C\mu^{-3} N M e^{-2tR}.
\]
For the derivative subtract the vanishing linear term
\(\operatorname{Tr}K'\) and use
\(-\operatorname{Tr}[(I+K)^{-1} K K']\). This is directly the genuine
mass-score of the full versus detached vacuum; no fitted mass point
or perturbative change of limit is taken.

## Genuine normalized measure comparison and its limit

At the fixed fundamental exterior, the original Wilson gauge
action is a sum of the independent *spatial-chain* actions. A plaquette
cannot contain active links from two distinct spaced bonds; the
temporal plaquettes with two levels on the same bond remain coupled.
Thus multiply those exact compact block actions by their actual
\(p_a/p_0\), then normalize their product (the reference is not the
pure gauge path law), calling the resulting conditional \(\nu_{\rm det}\).
The original conditional \(\nu\) uses \(p/p_0\).
If \(\epsilon=C\mu^{-2}N M e^{-2tR}\), the actual relative-normalizer
factor lies in \(e^{\pm\epsilon}\), so
\[
 e^{-2\epsilon}\le \frac{d\nu}{d\nu_{\rm det}}\le e^{2\epsilon},\qquad
 d_{\rm TV}(\nu,\nu_{\rm det})\le
 \min(1,e^{2\epsilon}-1).
\]
The same pointwise estimate holds after assigning any fixed original
outside center lift. If one sums outside centers, the comparison is
to the identically center-summed comparator with detached Pf factors,
not to independent center variables; the above uniform bound survives
the positive integration.

For \(\mu\asymp1/\log N\), spacing of order \((\log N)^2\) with
sufficiently large constant beats any chosen fixed power of \(N^{-1}\)
even for arrays containing a growing \(O(N^3/R^3)\) number of bonds.
This is an absolute comparison of the true compact gauge/Pfaffian
law on such arrays, with a separately identified mass-response
score. A heavy separated signed Ward signal can be exponentially
smaller than this bound, so transferring its sign requires an additional
source-relative AP/time-cut or space-time covariance estimate.
No ambient positivity or score follows.

