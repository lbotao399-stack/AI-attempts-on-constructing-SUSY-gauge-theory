# The native AP state suppresses the screened cubic's diffusive Gram window

The screened covariant Green source has a flat free low-mode benchmark,
but that benchmark does not persist for its unpinned Gram cutoff on the
original Wilson–Majorana thermal ensemble. At \(\beta=4\log N\), with
probability tending to one in the native positive canonical state, the
spatial adjoint Laplacian has **no** eigenvalue in a widening diffusive
window. This result concerns a gauge-covariant one-slice Laplacian and
this particular dressing, not the physical time-transfer odd spectrum.

Take the ordinary cubic spatial torus of side \(N\), \(V=N^3\), or a
fixed-volume-fraction coordinate box inside it with a graph Neumann
Laplacian. Use the original finite signed Wilson–Majorana AP regulator,
its invariant physical canonical Hilbert space and kinetic-centered
transfer \(X=K^{1/2} A K^{1/2}\), \(A=vF\), where \(F\) is the positive
native Fock multiplier. Work on the same real mass cap
\(-1/2592\le m\le0\), uniformly. All gauge probabilities below are
expectations of gauge-invariant multiplication projections in the
canonical state \(\omega(\cdot)=\operatorname{Tr}_{\rm phys}
(X^N\cdot)/\operatorname{Tr}_{\rm phys}X^N\).
We never identify these with a positive classical Pfaffian measure.

## A fractional electric moment in the original state

Normalize each Wilson kinetic convolution so its scalar \(\ell=0\)
eigenvalue is one. Write \(K=e^{-H_K}\).
On each active link, the character eigenvalues satisfy
\[
 k_\ell\le1,\qquad k_\ell\le 2^{-\ell}\quad(\ell\ge 3\beta),
 \qquad C_e=\ell(\ell+2)/4.
\]
Here \(\ell\) is twice the SU(2) spin, not the box width. The second
bound is the positive Bessel series/factorial bound of the physical
Casimir moment donor. It implies the operator inequality
\[
 \sum_e(1+C_e)^{1/2}\preceq C[H_K+(1+\beta)V I].
\]
The operator \(H_K\) commutes with all gauge transformations.

Define for real \(t>0\) an auxiliary pressure probe
\(Z(t)=\operatorname{Tr}_{\rm phys}(K^{t/2} A K^{t/2})^N\).
It is used only to bound a derivative at the original \(t=1\).
The function \(\log Z(t)\) is convex: \(Z(t)^{1/(2N)}
=\|A^{1/2}K^{t/2}\|_{2N}\). In a complex strip the imaginary
part of \(K^{z/2}\) is a commuting unitary factor on the right.
Three-lines applied in the Schatten class (or by trace duality on
finite spectral cores followed by trace convergence) gives
log-convexity. Trace differentiation for \(t>0\) gives
\[
 (\log Z)'(1)=-N\omega(H_K),
\]
since \(X'(1)=-\{H_K,X\}/2\) and kinetic smoothing makes these
terms trace class. Thus
\(\omega(H_K)\le2[\log Z(1/2)-\log Z(1)]/N\).

The original compact gauge factor satisfies
\(e^{-C\beta V}\le v\le1\) after a scalar normalization. The
native Fock factor and its inverse have norm at most \(e^{CV}\)
uniformly on the mass cap: the triangular formula has a uniformly
positive bounded single-particle \(b\), a bounded-norm pair matrix
with \(O(V)\) modes (so its second-quantized generator norm is
\(O(V)\)), and at most \(O(V)\) determinant factors. This also
follows by singular-value reduction of the finite pair form.
Hence \(e^{-C(1+\beta)V}I\preceq A\preceq e^{CV}I\).
The kinetic ground vector consisting of constant gauge function
and the invariant Fock vacuum is in the physical subspace. Min–max
therefore gives \(Z(1)\ge e^{-CN(1+\beta)V}\). For the other end
\[
 Z(1/2)\le e^{CNV}\operatorname{Tr}_{\rm phys} K^{N/2}
 \le e^{CNV+CV}
       \left[\sum_{\ell\ge0}(\ell+1)^2 k_\ell^{N/2}\right]^{3V}.
\]
Dropping the Gauss restriction here is only an upper bound on the
auxiliary pressure; the bracket is \(O((1+\beta)^3)\) by the
displayed kinetic tail. The preceding secant proves
\[
 {1\over V}\sum_e\omega((1+C_e)^{1/2}) \le C(1+\beta).
 \tag{1}
\]
No order comparison of physical transfer powers, pointwise signed
slice density comparison, or cutoff on the original kinetic index
is needed. Only the indicated fractional moment is asserted.

## A thermal upper bound on the density of bad tags

At each admissible site \(x\), choose the same two transverse
based plaquette shapes, with distinct private pivot links (for
example two different positive plaquettes sharing their first
link and using their opposite links as pivots).
All chosen paths have bounded length, and each link occurs only
boundedly often in the collection over \(x\). For a finite box
exclude a fixed-width boundary layer from the sites tested.
Let \(B_x(\tau)\) be the bad event
\(\lambda_{\min}\sum_{j=1,2}(1-H_{x,j})^*(1-H_{x,j})<\tau\)
for their two adjoint holonomies. At fixed exterior links the
map of each private pivot to its plaquette holonomy is a
left/right translate, possibly inversion; the two resulting
holonomies are independently Haar when measuring **volume** on
these two pivot coordinates. If their SU(2) angles are
\(\theta_1,\theta_2\) and axes \(n_1,n_2\), the tag threshold is
at least \(4\min(\sin^2\theta_1,\sin^2\theta_2)
(1-|n_1\cdot n_2|)\). The dot product of independent axes is
uniform on \([-1,1]\), whereas each angle has radial density
\(2\sin^2\theta/\pi\). In particular
\(\mathbb E_{\rm Haar} \sin^{-2}\theta=2\).
It follows that the Haar volume of \(B_x(\tau)\) is at most
\(C\tau\), uniformly in every frozen exterior. This is a volume
estimate, not a replacement for the original gauge distribution.

On the two pivot SU(2) coordinates (real dimension six), Hölder
and the fractional Sobolev embedding \(H^{1/2}\hookrightarrow
L^{12/5}\) give for any smooth vector-valued physical section
\[
 \int_{B_x(\tau)}\|\psi\|^2
 \le C\tau^{1/6}\langle\psi,(1+C_{p_x}+C_{q_x})^{1/2}\psi\rangle.
\]
For a Hilbert-valued section use the positive scalar kernel of
\((1+C_{p_x}+C_{q_x})^{-1/4}\), obtained by the heat integral, and
the scalar Sobolev mapping bound after taking the Hilbert norm.
The bound holds before exterior integration, with a uniform
constant. It therefore holds on the common form domain after
integration, and on the native positive thermal state by its
spectral expansion. The right side is bounded using (1) and
\(\sqrt{1+C_p+C_q}\le\sqrt{1+C_p}+\sqrt{1+C_q}\)
for the commuting separate link Casimirs. Denote the bad **site
fraction** in the graph by \(\mathcal B(\tau)\), counting a
box's untested boundary as bad. Bounded pivot incidence gives
\[
 \omega(\mathcal B(\tau))\le
 C(1+\beta)\tau^{1/6}+O(N^{-1}).
 \tag{2}
\]
There is no independence claim for events at different sites
under the physical state and no union bound over all sites.

## Delocalization forbids low eigenvalues when most tags are good

Let \(f\) be a normalized eigenvector of the spatial adjoint
covariant Laplacian \(L_U\) on the chosen torus or box, with
\(\lambda\le A/N^2\), \(A\ge1\). The local diffusive spectral
estimate in SCREENED_CUBIC_LOCAL_THREE_COLOR_WINDOW bounds
\[
 \sup_x |f(x)|^2\le {C(1+A^{3/2})\over V}.
\]
The constants absorb the fixed volume fraction for the box. This
uniform local bound follows by heat domination, not a presumed
eigenvector distribution. The site fraction of bad tags therefore
bounds the total \(f\)-mass on them by
\(C(1+A^{3/2})\mathcal B\). If
\(\mathcal B\le [2C(1+A^{3/2})]^{-1}\), at least half the mass
is at good tagged sites. Summing the two-loop transport
inequalities at those sites, using bounded path incidence,
gives \(\lambda\ge c\tau\).
Hence if \(A/N^2<c\tau\), a low eigenvalue forces the bad
fraction above this threshold. Markov and (2) yield the native
gauge-invariant probability estimate
\[
 \omega({\bf1}_{\{\lambda_{\min}(L_U)\le A/N^2\}})
 \le C(1+A^{3/2})\big[(1+\beta)\tau^{1/6}+N^{-1}\big].
 \tag{3}
\]
Take \(\tau=N^{-7/4}\), \(A=N^{1/7}\), and
\(\beta=4\log N\). Then \(A/(N^2\tau)=N^{-3/28}\) and
the right side of (3) is
\(O((1+\log N)N^{-13/168})\). The diffusive window is thus
absent with probability tending to one, without proving a
gap on every box or needing growing mixed moments.

On the event in which there are no eigenvalues in that window,
the entire unpinned screened Gram \(S_{r,s}\) is bounded by the
uniform spectral tail \(C_s A^{3/2-2s}\), simultaneously at
all roots of the chosen graph. The cutoff \(\chi\) of the AP
cross witness has zero support on this event for large \(N\)
at any fixed positive threshold. Consequently \(\omega(\chi)\to0\);
the proposed screened-column overlap witness with fixed Gram
cutoff is ruled out on the original trajectory, uniformly in the mass cap.
The polar mark tends to its local pin in the original thermal quadratic
norm, via the uniformly gapped pin and (3), and separated diagonals
have the corresponding absolute comparison. More explicitly,
for \(s=1\) the squared thermal difference is
\(O(N^{-1/14}+(1+\log N)N^{-13/168})\); for larger fixed
\(s\) its good-event term is \(O(N^{(3/2-2s)/7})\).

This excludes the specific long-range screened dressing as a method
of proving odd propagation by a nondegenerate fixed Gram cutoff.
It does not exclude other dressings or a polynomially renormalized
rare-event witness, and the local pinned odd spectrum, physical
Ward tuning, and \(X3\) remain open. No scoring gate is closed.
