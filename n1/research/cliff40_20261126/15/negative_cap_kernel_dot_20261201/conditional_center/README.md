# Complete negative-side transported curvature: symmetry and actual compact orbit obstruction

Dot, independent BV/QME lane. Original Wilson–Majorana B08.3.3.
Uses the [complete inside-clover recurrence and Pfaffian contact][inside]
at the original signed mass \(-1/2592\) and the same \(\beta_N=4\log N\).
This does not claim that the original unconditioned Haar law has an
incorrect sign, nor that its physical integral has been evaluated.

## 1. Charge and parity do not sign the complete insertion

In \(SU(2)\), \(U^*=(i\sigma_2)U(i\sigma_2)^{-1}\) link by link.
Hence fundamental complex conjugation alone is globally a proper
adjoint color rotation; it preserves the complete gauge-invariant
source readouts, Pfaffian and orientation. It is not an involution
with an odd transported-curvature readout.

For spatial inversion \(x=(x_0,\mathbf x)\mapsto\bar x=(x_0,-\mathbf
x)\), forward spatial links become reversed links at the reflected
base, while temporal links are unchanged up to the change of base.
With the four complete clover leaves, \(F_{0i}\) changes sign and
\(F_{ij}\) does not. The fermion map is \(S=i\gamma_0\).
It obeys \(S^T C S=C\) and commutes with \(\gamma_0\), by the
original charge relation \(\gamma_0^TC=-C\gamma_0\).
The summed \(\chi,\gamma_0\chi^E\) and \(\Phi\) transform by \(S\):
for \(\Phi\) this follows directly from the exact Wilson
product recurrence, because \(D_W\lambda\) is covariant and the
temporal difference is unchanged. No term of that recurrence is
dropped to infer the transformation. The contact transforms with
\(S C^{-1}S^T=C^{-1}\). The full Pfaffian polynomial and both
\(\operatorname{tr}(C\mathcal G)\) and
\(\operatorname{tr}(C\gamma_0\mathcal G)\) are invariant. If an
exterior pin is parity invariant this relates identical signed
readouts; if it is not, parity maps it to a different pin, again
without a relative minus sign. Spatial reflection therefore cannot
be used to eliminate the mixed-source insertion by antisymmetrization.

The same conclusion in a concrete Euclidean Clifford representation
can be checked antiunitarily. Choose \(\gamma_0,\gamma_1,\gamma_3\)
real, \(\gamma_2\) imaginary and \(C=\gamma_2\), as in the checker.
Let \(A=\gamma_0\gamma_1\gamma_3\). Then \(A\) is real orthogonal,
\(A\gamma_\mu^*A^{-1}=\gamma_\mu\), and \(A^T C A=C^*\).
The adjoint shift and curvature coefficients are real, so complex
conjugation of every full marked matrix is intertwined by \(A\).
For example on an invertible chart \(\mathcal G^*=A^{-1}\mathcal
G A^{-T}\); the undivided Pfaffian version extends polynomially to
singular charts, with the same orientation since \(\det A=1\)
and its action intertwines \(C\) as above. Together with the two
charge matrices in the traces this gives reality, not a sign flip.
No physical transfer basis choice or sign of a particular spin
component is assumed.

## 2. Original \(N=36\) compact field whose conditioned overlap has
the wrong sign

Set \(N=36\), \(t=12\), \(b=1+m=2591/2592\).
Take all temporal links and spatial links except direction 2 to
be identity. In direction 2 at time \(j\), independently of spatial
position, set \(U_2(j)=\operatorname{diag}(z_j,\overline z_j)\).
With \(z_0=1\), choose \(z_{j+1}=z_j z^{s_j}\) with
\(s_j=+1\) for the first nine sites of each period 18 and \(-1\)
for the other nine. Take any sufficiently small nonreal rational
unit phase \(z\), for example
\[
z=(K^2-1+2Ki)/(K^2+1),\qquad K=10^6 .
\]
The link configuration is exactly periodic. The only nonzero
curvature is the complete color-3 electric clover in plane 02.
Up to the unchanged common color normalization, it is
\(F_{02}(j)=\operatorname{Im}(z)(s_j+s_{j-1})/2\), since the
four leaves consist of two plaquettes with each of these two
base times. All spatial curvature differences in \(\Phi\) vanish
on these particular links by spatial constancy, commutativity,
and trivial adjoint action on color 3. Both temporal transported
curvature terms remain.

The full neutral color-3 spatially summed sink sees only its
zero-spatial Fourier sector; the other momenta and two charged
colors enter the same full oriented Pfaffian. Adjacent time shifts
of the original link field do not change that Pfaffian or the
plaquette action. It is legitimate to use the original normalized
readouts on the finite temporal-translate orbit; it is not the
unconditioned Haar ensemble. In the neutral sector the original
Wilson operator is \(bI-P_-T-P_+T^{-1}\), \(P_\pm=(1\pm\gamma_0)/2\)
and \(T^N=-I\), including the antiperiodic seam. The exact \(0\to
\ell\) kernel at \(0<\ell<N\) is
\[
K(\ell)=\frac{b^{N-\ell-1}P_+-b^{\ell-1}P_-}{1+b^N}.
\]
The coincident EOM contraction is \(I\), and the disjoint one is
zero because this \(K\) solves the exact inverse equation, not
because a pointwise fermion equation was imposed on a polynomial.

With \(f_j=(s_j+s_{j-1})/2\), the three normalized autocorrelations
\(A_\ell=N^{-1}\sum_h f_{h+\ell}f_h\) are
\[
A_{11}=-5/9,\qquad A_{12}=-1/3,\qquad A_{13}=-1/9.
\]
They are negative and have strict positive slope on these times.
This follows by writing the square-wave autocorrelation as
\(1-4\min(\ell\bmod18,18-(\ell\bmod18))/18\) and smoothing it
with coefficients \(1/4,1/2,1/4\). The resulting smooth has the
same affine values on all three displayed times. Keeping the
full color and four-spinor trace, one obtains
\[
u(\ell)=-\frac{4 b^{\ell-1}}{1+b^N}
   A_\ell(\operatorname{Im}z)^2,\qquad
v(\ell)=-\frac{4 b^{N-\ell-1}}{1+b^N}
   A_\ell(\operatorname{Im}z)^2,
\]
modulo a common fixed positive clover normalization. In particular
\(c_2(t),G_+,W>0\), as verified directly from \(u,v\) in the checker.
The reflection \(v(\ell)=u(N-\ell)\) holds. This conditioned orbit
need not obey a reflection-positive full transfer spectral theorem;
those hypotheses are not inferred from current positivity alone.

Because \(\chi=\chi^E\) on the orbit, \(\tau_1=-G_+\),
\(\tau_2=d=\partial_0^cc_1\), and the original independently
integrated numerator \(P/Z_N^2=G_+\tau_2+d\tau_1\) is zero there.
The complete transported-curvature insertion \(I\), evaluated
by contracting the two temporal terms with the above \(K(t\pm1)\)
and both spinor traces, consequently satisfies
\[
\frac{I}{W}
=\frac{A_{t-1}+A_{t+1}}{2A_t}\frac{2b}{1+b^2}-b
=\frac{13429153}{34815083040}
>\frac1{32000}.
\]
This is the exact value from the source recurrence and independently
replayed directly by the checker. In particular \(\Phi\) is not
odd on that ensemble. The code also checks a distinct rational
three-electric-direction link orbit with \(W>0\) and \(I/W<0\).
The latter corroborates that generic orbit sign is not an algebraic
consequence, without replacing any physical source in the main
positive counterexample.

## 3. Full Pfaffian, conditional Haar, and scope

For the arbitrarily small phase construction the entire full-color
Wilson matrix is invertible on the line of field phases from 0
to \(\arg z\). For the flat links, the squared singular values at
each momentum are the squared Wilson mass part plus
\(\sum_\mu\sin^2 p_\mu\), using the original antiperiodic time.
Consequently each singular value is at least
\(\sin(\pi/N)\ge 2/N\) (here \(N=36\) is even). The largest
power of \(z\) in the links is nine. The adjoint transport deviation
is at most twice the fundamental deviation, so a triangle estimate
on the two projected shifts gives
\(\|D_W(U)-D_W(I)\|\le 72/K<2/N\), uniformly on that interpolation.
To see the same bound at intermediate phases, chord distance to
one is monotone for these angles, and \(|z^q-1|\le q|z-1|\).
No nonzero physical color sector is neglected. Thus the oriented
Pfaffian keeps its flat sign and is nonzero on the complete finite
orbit and a neighborhood. The full polynomial contact remains
available; we used a regular orbit only to explicitly compute the
normalized test.

Take a union of small identical neighborhoods around the translated
orbit and any finite spatial parity/conjugation images. The domain
can be chosen invariant under these finite symmetries, with positive
Haar measure and fixed nonzero Pfaffian sign. Haar, the Wilson
weight, and absolute Pfaffian give equal mass to the translated
neighborhoods by exact symmetry. By continuity, shrinking those
neighborhoods gives precisely the finite-orbit normalized readouts;
parity and conjugation add only identical readouts. All nonlinear
products are formed *after* each single history's integration,
independently. Since \(W>0\) and the comparison fails strictly in
the limit, sufficiently small such open domains still have \(W>0\)
and \(I/W>1/32000\) at the same beta and mass. They lie in the actual
original link space, with regular Pfaffian and the full original
sources. An all-orbit, all-neighborhood, or symmetry-only conditional
one-sided bound at that scale is therefore false. This does not
exclude a signed bound on the particular fully integrated Haar
measure or on a more narrowly justified class of conditional pins.

Run `python -I -B check_negative_orbit.py`. It constructs
the actual rational plaquette phases and all nonzero spin
contractions with SymPy. It checks both antiperiodic orientations,
three original time differences, all spinor outputs, disjoint
and coincident EOM, and the all-color invertibility inequality.
The compact orbit and its small Haar neighborhoods are an
obstruction to a shortcut, not a physical endpoint or score proof.

[inside]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md

## 4. The obstruction survives complete conditional Haar center averaging

Keep the same small-phase adjoint link pins, then integrate **all**
fundamental lifts of every pin with their exact Wilson weights.
The normalized Haar disintegration for the \(SU(2)\to SO(3)\)
cover makes all link-center signs a priori uniform. Every adjoint
shift, the full Wilson–Majorana matrix and its Pfaffian are unchanged
under these independent sign flips. This is the original conditional
law, not a substitute for it. At fixed pins this keeps the complete
gluon action; both histories are still integrated separately.

A center sign field changes each plaquette by its mod-two
plaquette coboundary \(\eta_P\). All fibers of this finite homomorphism
have equal cardinality, including the nonempty vacuum syndrome.
Write \(q_P=\tfrac12\operatorname{tr}U_P\) for the original
positive-half-trace lift. It is \(1\) on every flat
plane and \(\operatorname{Re}z>7/8\) on the only nonflat plane.
Relative to the vacuum syndrome a defect set of size \(a\) has
Wilson weight at most \(N^{-7a}\): the exact individual penalty is
\(\exp(-2\beta_N q_P)\) at \(\beta_N=4\log N\). A one-plaquette
syndrome is excluded by elementary cube closure (choose any cube
containing it). For \(Q=6N^4\) unoriented plaquettes and
\(\rho=QN^{-7}=6/N^3\),
\[
 {\mathbb P}_{\rm center}(\eta\ne1)
 \le \sum_{a=2}^Q {Q\choose a}N^{-7a}
 \le \frac{\rho^2}{2(1-\rho)} .
\]
The first inequality keeps all allowed syndromes by upper bounding
each and includes the actual conditional denominator through its
vacuum term. No independent plaquette assumption is made. The last
inequality follows from \({Q\choose a}\le Q^a/a!\) and \(a!\ge2\).

Under any center signs, every spatial plaquette remains central and
has zero curvature, while the electric clovers remain color 3
with magnitude at most \(|\operatorname{Im}z|\) in the same common
normalization. Thus the probe still uses only the neutral gluino;
for nonvacuum syndromes its possible nonzero spatial momenta are
not discarded. It obeys the full free Wilson inverse norm
\(\le N/2\) from the neutral antiperiodic Fourier gap. Spatial
translation invariance of these adjoint pins and of either the
conditional law or its vacuum/defect restricted ensembles makes
the point-probe pairing \(N^{-3}\) times the two whole sheet
pairing in their respective ensemble mean. Each sheet coefficient
has squared Hilbert–Schmidt norm at most
\(4N^3|\operatorname{Im}z|^2\), with all four spinor outputs.
Cauchy–Schwarz therefore gives \(|c_i(\ell)|\le 2N
|\operatorname{Im}z|^2\) for each of the relevant restricted means.
The vacuum syndrome has exactly the same plaquettes and readouts
as the original representative. Averaging the translated pins and
subtracting the vacuum value, each signed full current row differs
by at most
\[
 e |\operatorname{Im}z|^2,\qquad
 e=4N\frac{\rho^2}{2(1-\rho)}<\frac1{800000}\quad(N=36).
\]
Temporal translation simply places the same rigourously bounded
conditional law at each shifted pin. The original centered time
derivative has the same \(e\) bound, by the triangle inequality on
its two rows.

The pure-electric identity \(p=0\) remains exact after complete
center integration; \(T_0=\gamma_0\chi\) as an original source for
every one of the lifts. Thus \(I/W>1/32000\) is checked by the
single strict test \(-J-(b+1/32000)W>0\) and \(W>0\).
In units of \(|\operatorname{Im}z|^2\) per current row, the vacuum
calculation gives the exact six rational rows from \(A_{11},A_{12},
A_{13}\) above. For every product \(xy\) of any two separately
integrated rows or first time differences, its error is at most
\(e(|x|+|y|)+e^2\). Apply this to the two products in \(W\) and
the four squares in \(J\) (with the factor \(1/4\)). The standard
library checker `check_center_negative_obstruction.py` verifies
the remaining scaled margin is >\(1/100000\), including the entire
error budgets of both products, and that \(c_2,G_+,W>0\) still.
The sign convention for \(c_1\) is preserved by the production
formula; reversing its sign alone throughout this scalar
verification would leave \(W,J\) unchanged.

Because the center sum is finite with positive conditional weight,
and cofactor and Pfaffian source integrals depend continuously
on local lifts of the adjoint links, the strict failed upper bound
also persists on an open neighborhood of the same temporal pin
orbit for the complete center-conditioned calculation. This is
stronger than a single fixed-field sign obstruction. It shows that
even complete center integration does not yield a uniform
\(I/W\le1/32000\) over these disintegrated pin neighborhoods.
It is still not a statement about the average over *all* adjoint
pins; a proof of that remaining signed step could use quantitative
cancellation across distinct pins with a shared physical budget.


## Scope and exact inputs

N=36, t=12, m=−1/2592, beta=4 log 36. Full Wilson–Majorana orientation and antiperiodic seam fixed. Sharp singleton exclusion uses cube coboundary parity and holds at all N≥3, including odd periodic spatial/temporal gauge sizes; the explicit period-18 fixture and quoted elementary free singular-value bound are only used at N=36. At fixed mass and orientation the signed Pfaffian is **exactly** ad-link dependent since its matrix is CD_W in the adjoint representation; the clover-derived marked rows are not, so the center average is mandatory. Immutable math input #239 9942eea8a4cdf52620a997b54ae41ccb4e47ddd1. SHA256 of original proof and checkers: bd9a5e29970d99d0d9a210e8c8c3fd88cd465ede2046bc28fab5dafd274cbd95, 4d2cae2ef389c39d60f90b80aec1890f7372ac2b5800d144c41333b7ad805ed1, e525c24c8cc9e101a05320d7ed982647cebd0ab482d2cc93edfbbd50fe5e7a68.

