# X2b/X5: rooted large-field norm with the actual signed-source denominator

This is an exact marked-sector estimate inside the original physical
positive Wilson–Majorana transfer for reflected words and
gauge-invariant spatial cutoff events. It is not a global Pfaffian
absolute-value replacement or a claim that every spacetime cutoff
admits this transfer representation. The final source hierarchy in
this estimate includes the finite stress/current collision terms of
`NATIVE_MAJORANA_COINCIDENT_STRESS_SOURCE.md`.

## Physical root channel and its actual normalization

Let \(T\ge0\) be the original physical transfer on the projected
complete Hilbert space, with the original antiperiodic trace
\(Z=\operatorname{Tr}T^N\). Dividing by \(Z\) recovers the signed
Wilson–Majorana source law, not an average against \(|\operatorname{Pf}|\).
Place the cutoff on a spatial slice in its multiplication frame,
and choose an empty collar of length \(a\) on both sides of that slice.
An exactly ordered marked word \(V\) (possibly multiple supercurrents,
stress or coincident contacts after combining original slice marks)
and its reflected adjoint give the positive rooted amplitude
\[
 A_V=T^a V T^b V^\dagger T^a,\qquad 2a+b=N.
\]
Any known transfer steps inside the root word have to be subtracted
from \(b\) and included in the Hölder accounting. In the proof below
\(V\) denotes its relative bounded marked factors at their assigned
cuts; for the displayed formula no additional powers are included
inside V. All assertions hold termwise for a finite bounded cutoff
as supported by the original Ward insertion map. An unbounded
electric-generator word requires its own form bound or higher source
moment; no uniform bound for it is assumed.

Let \(S_V=Z^{-1}\operatorname{Tr}A_V>0\), the actual uncut physical
reflected source coefficient, and let \(0\le P\le I\) be the spatial
gauge-invariant cutoff operator. The exact relative error in the
positive diagonal for removing this event is
\[
 \epsilon_V(P)=\frac{\operatorname{Tr}(P A_V)}{Z\,S_V}.
\]
There is no lower bound for \(S_V\) in this note. In independent
histories, retain each corresponding physical Gram and signed
normalization; replacing by the bare theory's autocurrent changes
this ratio.

## A collar-dependent relative estimate

For \(0<\theta\le2a/N<1\) put \(p=1/(1-\theta)\),
\(p'=1/\theta\), and use
\(\rho_0=T^N/Z,\ \rho_V=A_V/(Z S_V)\). An exact inequality is
\[
 \epsilon_V(P) \le
 \omega(P)^\theta\,
 \mathcal R_p(V),\qquad
 \mathcal R_p(V)=
 \left\|\rho_0^{-\theta/2}\rho_V\rho_0^{-\theta/2}\right\|_p ,
 \quad \omega(P)=\operatorname{Tr}(P\rho_0).
 \tag{1}
\]
The inverse on the vacuum kernel is interpreted on the positive
support by spectral cutoff, and the explicit expression after
cancellation of powers has no negative exponents:
\[
 \mathcal R_p(V)=
 \frac{ \|T^{a-N\theta/2} V T^{b/2}\|_{2p}^2}
      {Z^{1-\theta} S_V}
 \le \frac{\|V\|^2}{S_V}. \tag{2}
\]
The bound uses exactly
\(2(a-N\theta/2)+b=N(1-\theta)\); factor the three powers with
Schatten Hölder, using \(\|T^s\|_{N/s}=Z^{s/N}\).
Zero length factors cost operator norm. For a word with additional
empty segments, apply the same proof with those factors and lengths
explicitly included. No power order between unrelated transfers is used.

To prove (1), write the trace as the pairing of the two sandwiched
operators; Hölder reduces it to bounding
\(\|\rho_0^{\theta/2}P\rho_0^{\theta/2}\|_{p'}\).
The nonzero spectrum equals that of \(P^{1/2}\rho_0^\theta P^{1/2}\).
ALT with \(p'\ge1\) bounds the \(p'\)-power trace by
\(\operatorname{Tr}(\rho_0P^{p'})\le\omega(P)\), including
non-projection \(P\). Approximate on positive support and monotone
limit for the trace domains gives the assertion. If \(a=0\) this
proof has no positive exponent and is only the trivial relative
bound, so a contact at the cut itself needs a new input.

For the actual cutoff \(P=\mathbf1_{\max_{f\in F}(1-q_f)>\delta}\)
on a set \(F\) of spatial plaquettes on its slice, Markov and #53's
actual signed one-slice pressure estimate give
\[
 \omega(P)\le
 \min\left(1,\frac{C |F|}{\beta\delta}
          [1+(N^{-1}+N^{-4})\log\beta]\right)
\]
throughout that pressure theorem's mass and logarithmic window.
This gives an actual local gauge cutoff estimate (1), with the
explicit original source quotient still to control. If \(P\) is
a terminal event across several slices or depends on source
derivatives, identify its positive transfer insertion first;
the one-slice bound cannot be substituted.

## Multi-source and signed off-diagonal coefficients

For exact reflected words \(V_i\), form the physical Gram \(G\)
and cutoff Gram \(G_P\) of their thermal root states. If each admitted
span combination \(V(c)=\sum_i c_i V_i\) obeys
\(\mathcal R_p(V(c))\le M\), then (1) gives
\(0\le G_P\le\omega(P)^\theta M G\) as a form on the true Gram
quotient (its nullspace is annihilated by \(G_P\)). This bounds all
off-diagonal correlated errors by \(M\omega(P)^\theta
\sqrt{G_{ii}G_{jj}}\) by positivity and Cauchy–Schwarz; it does
not bound an individual mixed entry relative to its potentially
canceling scalar \(G_{ij}\). For a genuinely signed contraction
\(\operatorname{tr}(L G)\ne0\) with \(L=L^\dagger\), the rigorous
scalar consequence is the extra measurable condition factor
\[
 \frac{|\operatorname{tr}(L G_P)|}{|\operatorname{tr}(L G)|}
 \le M\omega(P)^\theta
       \frac{\|G^{1/2} L G^{1/2}\|_1}{|\operatorname{tr}(L G)|}.
\]
Use the status of the actual spin/arc source determinant, not a
comparison one. This is why a Gaussian or vacuum positivity bound
cannot close X5 by itself.

## Scale gate against #268

The #268 joint RG packet gives a same-shell scalar conditional log
with the genuine shell denominator and an exact oriented quadratic
telescoping identity. Equations (1)–(2) identify a different input:
a source-relative **rooted** estimate on the true reflected
conditioned states, after all physical coarse variables are
integrated. In a finite retention collar with \(a=O(1)\) but
thermal period \(N\), (1) gains only the power \(2a/N\); an
\(O(\beta^{-1})\) bound on a fixed-slice bad event then gives
no asymptotic suppression. To obtain a genuinely summable RG
bound one therefore needs either an intrinsic rooted local
conditioning with the *short block* collar replacing the full
thermal allocation, or a same-history rooted \(\mathcal R_p\) and
dynamical localization estimate that does not spend the ratio
\(a/N\). The Ward determinant condition factor is a separate gate.
This scopes the necessary next bound in physical marked variables;
it does not claim it is obtained from finite source algebra.

## Intrinsic zero-collar improvement for gauge-multiplication source words

There is a genuine stronger estimate for one physically important class
that does not spend \(a/N\). Use the spatial slice multiplication frame
of the original positive transfer. Suppose the *complete coincident*
marked word \(V(U)\) is fiberwise multiplication by a local Fock operator,
with its \(A\)-relative normalization and every finite collision/contact
in that same frame. This includes fixed-degree purely spatial magnetic
clover–gluino source products under the original coincident Wilson
source-map estimate, and allows a spatial gauge stress or local
spatial fermion stress if its marked relative fiber norm satisfies the
bound below. It does not include electric kinetic derivatives or the
complete spacetime supercurrent without a separate transfer argument.

Take a finite set \(M\) of faces containing the cutoff and every curvature
used to control the source. Put
\[
 B(U)=\beta\sum_{P\in M}(1-q_P(U)),\quad
 V(U)^\dagger V(U)\preceq C_d(1+B(U))^d I
\]
pointwise. This power follows for a fixed number of complete magnetic
insertions from the \(g^{-1}\) clover-square estimate,
\( -2\operatorname{tr}F_P^2/g^2\le C\beta\sum_{f\in{\rm clover}}(1-q_f)\),
and the coherent finite-row norm bound after inserting all rows
together. The allowed spatial gauge stress given by \(\beta\)
times a fixed plaquette defect has squared cost \(O(B^2)\); a bounded
fermion spatial stress costs a fixed factor. Do not infer such a power
for a blocked stress if its actual fiber contact has not been matched.

For \(a=0,b=N\), \(P=\mathbf1_{\max_{f\in F}(1-q_f)>\delta}\)
commutes with \(V\), and trace cyclicity is exact. It gives the
same-denominator bound
\[
 \boxed{\displaystyle
 \epsilon_V(P)
 =\frac{\omega(PV^\dagger V)}{\omega(V^\dagger V)}
 \le \frac{C_d\,\omega((1+B)^{d+k})}{(\beta\delta)^k S_V}
 \quad (k\in\mathbb N_0).
 }\tag{3}
\]
Indeed \(P\le (B/\beta\delta)^k\) pointwise, and the right side is
a one-slice positive trace. In the actual #53 narrow signed UV mass
window with fixed rooted support, the [strict subpole seam comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_curvature_clusters.md) and the [all-AP checkerboard comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md), together with the [one-face temporal transfer estimate, equations (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md), bound \(\omega((1+B)^{d+k})\) uniformly for every fixed
\(d,k\). Use the cofinal cubic tiling and strict subpole mass window of that comparison. A single spatial face can be rotated into the transfer-time plane at the all-AP seal, using the exponential estimate there and the seam TV error back to the physical spatial marginal; the bounded exponential costs at most \(e^\beta\) against \(Ce^{-c\beta^2}\). For a fixed union of faces, convexity gives the polynomial moment from the single-face bounds. Weak Maxwell convergence by itself does not give these moments. Thus if \(\beta\delta\to\infty\), the unnormalized bad part is
smaller than every fixed inverse power of \(\beta\delta\), including at
zero empty collar. This bound uses the physical signed trace and an
actual source polynomial at its cut, not bare vacuum gauge concentration.
For the relative error it still needs a scale-sharp positive \(S_V\)
bound; for a fixed microscopic word with a proved nonzero limiting
ordinary norm that lower bound is supplied by its matched moment.
For a scale-growing hierarchy it is a separate requirement, and for a
signed contraction the Gram condition factor above remains.

The spectral location is essential: (3) applies only after identifying
both the event and contact-complete word as multiplication operators in
the **same** frame. Sliding a generator-supported electric mark across
\(P\) gives an additional derivative-on-cutoff contact and invalidates
the shortcut. Also \(M\) has fixed fine cardinality in the use of #53;
(3) alone is not a multiscale large-field polymer bound.
