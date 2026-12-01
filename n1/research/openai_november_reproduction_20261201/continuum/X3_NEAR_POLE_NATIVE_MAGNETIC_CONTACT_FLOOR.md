# A true near-pole magnetic coherent contact floor

This is an interacting same-mass normalization result at a literal
**spatial contact**, not a separated odd norm lower. It complements
x3_sparse_spatial_replica_locks.md. No Curie-like identification of a
thermal Liouvillian gap with a Wilson singular value is made.

Fix the original Wilson–Majorana cubic AP time family, \(\beta=4\log
N/K\) for fixed \(K>0\), and any real \(m_N\to0\) within the canonical
transfer interval. In particular \(m_N=-b_N/\beta\) for bounded real
\(b_N\) across the candidate one-loop pole is included. Retain the
original signed denominator and real spatial seam. Let \(f_B(U)\) be
the finite spin/color coefficient row of one nonzero canonical
annihilation channel of the **complete spatial magnetic** clover.
Its coefficient lies on one native slice, is gauge-covariant, and
has no continuum engineering prefactor in this statement. The
quantity \(\|f_B\|^2\) is gauge invariant. It is neither a single
plaquette substitute nor a claim for the full electric-plus-magnetic
covariance at separated times.

Define the bounded local spatial marker
\[
     h_\beta(U)=\min(1,\beta\,\|f_B(U)\|^2).
\]
For every fixed t, add \(t\sum_{x}h_\beta(U_x)\) to the logarithm of the
spatial gauge multiplication **on every time slice**, with the same
orientation and no altered fermion terms. Denote the pure partition
by \(Z_{\rm g}(t)\) and the original signed physical one by \(Z_m(t)\).

## 1. A bounded local tilt preserves the massless determinant pressure

The [pinned signed pressure proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/fermion_pressure_comparison.md)
gives the free determinant pressure at t=0. The following items show
it gives the **same pressure constant** for each fixed bounded local
tilt. No use of negative-mass fixed-field signs occurs in this step.

* At \(m=0\) work with the two positive gauge probabilities with and
  without \(P_0=\operatorname{Pf}(CD_0)/\operatorname{Pf} C\).
  The original orientation gives \(P_0\ge0\) by continuation
  from positive m. Fix the marker \(h_\beta\) when the *action
  stiffness* on the reference side is changed to \(\beta/2\).
  Under either positive tilted law Jensen bounds the mean of the
  total gauge defect by \(2/\beta\) times the half-stiffness
  logarithmic partition ratio. Since the tilt changes either log
  partition by at most \(|t|N^4\), the un-tilted half-stiffness
  bounds give \(E/N^4=O_t(\beta^{-1})\) in mean.
* In the [one-link cap and cube-gap proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md),
  for fixed exterior a varied link meets only O(1) translated
  copies of the local bounded \(h_\beta\). Thus the conditional
  density of any one varied link is increased by at most
  \(\exp(C|t|)\) relative to the corresponding untilted
  conditional density, under both probabilities. The proof's
  uniform sphere-cap density \(D(\beta)=O(\beta)\) is merely
  multiplied by that fixed factor, and the threshold \(d_0\)
  is reduced by a fixed t-dependent factor. The same tower
  bound with its private plaquette edges, and boxes of
  length comparable to \(\sqrt\beta\), gives an exceptional
  probability \(O(N^4e^{-c_t\beta^2})\) under both tilted laws.
  On the common good event \(s_{\min}(D_0)\ge c_t/\beta\).
  This is a massless-bare comparison, not a spectral assumption
  on the actual negative-mass candidate.
* The all-field small singular-count bound at \(m=0\), and the
  now uniform good-event lower edge, let one clip the determinant
  logarithm at a fixed small r with error per site bounded by
  \(C(r^2+N^{-4}\log\beta)\). For each fixed r the clipped trace
  is approximated by finite Wilson hop polynomials. Their
  difference from the free traces has mean \(O(\beta^{-1/2})\)
  by filling each fixed loop and the first item. Good-event
  conditioning costs \(o(1)\) on the bounded clipped trace.
  Jensen conditioned on the good event gives the lower determinant
  pressure, and relative entropy of the mass-zero positive
  signed-to-pure reweighting gives the corresponding clipped
  upper pressure. Taking \(N\to\infty\) then \(r\downarrow0\)
  gives exactly the original free constant \(f_0\).
* The same original canonical mass sandwich works with the
  tilted spatial gauge multiplication untouched. It bounds
  \(\left|\log[Z_{m_N}(t)/Z_0(t)]\right|/N^4\le C|m_N|\)
  in this regime. This follows from operator comparison of
  the full B occupation factors and compact transfer
  eigenvalue min–max, not a comparison of unrelated Pfaffian signs.

Consequently at every fixed t the true signed \(Z_{m_N}(t)\)
satisfies
\[
    N^{-4}(\log Z_{m_N}(t)-\log Z_{\rm g}(t))= f_0+o(1).
\tag{1}
\]

## 2. True one-slice expectation by convex pressure secants

For clarity only an *upper* pure log-Laplace estimate at both
signs is needed. Let \(h_G=\min(1,\|f_B^{\rm lin}\|^2)\) for
the original color Maxwell curl field at the same rooted
local spatial clover. The scaling of the real quaternion
\(\sqrt\beta\,\operatorname{Im}U_p\) fixes this Gaussian
normalization in the pinned pure comparison; changing
conventions consistently only changes the positive constant.
The pure open-box Gaussian numerator comparison in
../curvature_coordinates_window.md applies to this bounded
Lipschitz test of a fixed number of scaled clover leaves.
In detail, the test is globally bounded and Lipschitz after
the linear sum and clipping; each translated test uses a
fixed number of face coordinates. Boundary removal costs
\(O(|t|/b)\) per site for box size b. The geometric projection,
quartic action, and fixed transport errors tend to zero
per site, for each fixed t, in that comparison. The same
pure untilted Haar/Gaussian denominator lower is used.
Under the normalized Gaussian curl law, the sum of
translated tests has squared Lipschitz norm \(O(N^4)\)
when the curl projection has operator norm one, and its
mean divided by \(N^4\) tends to \(\mathbb E h_G\).
Gaussian concentration gives, at either sign of fixed t
near zero,
\[
 N^{-4}\log\frac{Z_{\rm g}(t)}{Z_{\rm g}(0)}
          \ \le\ t\,\mathbb E h_G+C t^2+o(1).                \tag{2}
\]
No lower pressure estimate for a tilted Pfaffian has been
used to prove (2). The original complete spatial magnetic
clover is a nonzero finite stencil in this free curl law:
take a single transverse plane wave with momentum along
one spatial axis and gauge polarization on a different
spatial axis, on which the spatial clover has a nonzero
linear curl coefficient at small nonzero momentum. The
finite Fourier multiplier is nonzero on an open set, so
the Maxwell expectation \(\mathbb E h_G\) is strictly positive
for a corresponding projected canonical row.

The true signed logarithmic pressure \(P_m(t)=N^{-4}\log
Z_m(t)\) is convex in t **at each cutoff** for this spatial
tilt. In kinetic-centered variables \(Z_m(t)=
\|e^{tL/2}A^{1/2}K^{1/2}\|_{2N,{\rm p}}^{2N}\), with
\(L=\sum_{\mathbf x} h_\beta\) and \(A\) the original
positive spatial multiplication/Fock density. The commutation
of the scalar L with A and the physical gauge projector
ensures this equality; imaginary multiplication
\(e^{iyL/2}\) is unitary, so Banach-valued three-lines gives the
log norm convexity. Its derivative at zero is the **original
physical single-slice** gauge expectation
\(P_m'(0)=\omega_m(h_\beta)\), by differentiating the actual
transfer trace and using spatial translation along the slice.
This expectation is nonnegative as a trace of spatial
multiplication (no fixed-gauge sea sign claim).

Apply (1)–(2) to the two convex secants at \(t=\pm u\):
\[
 \mathbb E h_G-Cu
 \ \le\ \liminf_N \omega_{m_N}(h_\beta)
 \ \le\ \limsup_N \omega_{m_N}(h_\beta)
 \ \le\ \mathbb E h_G+Cu .
\]
Send the fixed u to zero. Hence \(\omega_{m_N}(h_\beta)\)
converges to the stated positive Maxwell constant.

## 3. Exact original contact and no inference about long propagation

For the literal coherent pin \(F_B=f_B\cdot\psi\), put
\(a_B=F_m^{-1/2}c(f_B)F_m^{1/2}\) in the native slice
multiplication frame. The established exact source map gives
\[
 \{a_B,a_B^\dagger\}
       =(f_B^\dagger b^{-1} f_B) I,\qquad
 \omega_{m_N}(\{a_B,a_B^\dagger\})
   \ge b_{\max}^{-1}\frac{\omega_{m_N}(h_\beta)}{\beta}
   \ge \frac{c}{\beta}
\]
for all sufficiently large N. This is the real original
coherent contact, equivalently the discrepancy between
the ordered norm product and the literal coinciding
Grassmann source in the #268 contact calculation. The
claim does not substitute the operator product for the
literal contact. In particular it does not give positive
reflection norms in the full fixed-slice Grassmann algebra.

This anchors a true local odd-source normalization across
the near-pole mass without \(\log(F_1/Z)=o(N)\). The thermal
spectral weight may still all lie at large physical energy:
the earlier verified subpole odd-vanishing example is
compatible with precisely this kind of contact floor.
A mixed lower at separated physical times remains
indispensable. No continuum odd witness or score change
is claimed.
