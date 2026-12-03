# A nonzero rotation defect for two local cubic gluino sources on the thermal torus

On the isotropic \(2^4\) Wilson lattice, one proper quarter-turn turns a spatially separated local cubic gluino correlation into an exactly zero thermal correlation. At each fixed \(\beta\geq0\), the spatial numerator is a nonzero polynomial in \(d=m+4\) of degree 90. Thus the defect is nonzero at all but at most 90 masses among those where the original normalization exists. An explicit lower bound is

\[
 |\mathcal C_1-\mathcal C_0|\ \ge\ \frac{e^{-12\beta}}{16d^6}
 \qquad(d\ge 224 e^{6\beta}).
 \tag{T1}
\]

Both coefficients use the original Wilson action, the same signed Majorana normalization, and spacetime-rotated test polarizations. The bound uses unit lattice fields and the cubic normalization below. It rescales by the product of the external field normalizations. This is a separated two-point counterexample at finite cutoff, with explicit mass regime for its quantitative bound. The \(2^4\) example makes no fixed-physical-size continuum or large-volume claim.

## Source and physical rotation

Use the ordinary normalized Haar Wilson plaquette measure with action \(\beta\sum_p(1-\tfrac12\operatorname{Tr} U_p)\), one adjoint Majorana field, spatial P and temporal AP seam. The dimensionless canonical Wilson matrix with Wilson parameter one is

\[
 D=dI-K,\qquad K=\sum_{\mu=0}^3(P_\mu^-T_\mu+P_\mu^+ T_\mu^\dagger),
 \quad P_\mu^\pm=(I\pm\gamma_\mu)/2,\quad d=m+4.
\]

The adjoint shifts include the seam sign. The \(\gamma_\mu\) are Hermitian Euclidean Clifford matrices and \(C\) is unitary with \(C^T=-C,\ C\gamma_\mu C^{-1}=-\gamma_\mu^T\). The fermion weight is \(\exp(-\chi^TCD\chi/2)\). Use the onsite Pfaffian orientation. The original partition function is \(Z=\int e^{-S_g}\operatorname{Pf}(CD)\,dU\), up to a common fixed onsite factor. This uses the conventions of the [pinned original Wilson–Majorana packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/majorana_bare_pressure.md). The local alternating color volume is also used in the [PR 268 odd cubic analysis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/continuum/FLAT_CUBIC_PHYSICAL_GAP_BENCHMARK.md).

For a unit **chiral** spinor \(s\), put \(b_s^a=s^\dagger\chi^a\), \(\bar b_s^a=(\chi^a)^TCs\). Use \(B_s=b_s^1b_s^2b_s^3\) and \(\bar B_s=\bar b_s^3\bar b_s^2\bar b_s^1\). Each is a local color singlet by \(\det\operatorname{Ad}U=1\); the bar uses the same Majorana field. The reverse order makes the purely crossed Wick contribution a positive-sign determinant. Write \(\mathcal C_\mu=\langle B_{s_\mu}(0)\bar B_{s_\mu}(e_\mu)\rangle\).

Take a proper quarter-turn \(R e_1=e_0\) in the \(01\) plane, with lift \(S_R\). Let \(h\) flip axes 0 and 2, with spin lift \(H=\gamma_0\gamma_2\). Since \(H^2=-I\), \(H\) is unitary and commutes with chirality, a unit chiral eigenvector \(s_0\) exists. Use \(s_1=S_R^{-1}s_0\); the two spin tests then obey the physical rotation law, including its dual on barred indices. In physical units choose smooth radial bumps of radius less than \(a/4\) about \(0\) and \(a e_1\), each with sampled value \(a^{-4}\) at its center. Their rotated copies select \(0,a e_0\); \(a^4\) per smearing gives precisely the stated correlators. All four bump supports fit one lifted chart, for example \((-a/3,4a/3)^4\). They are fixed smooth tests at the chosen cutoff. Distinct endpoints exclude additive counterterms supported on the diagonal. Local cubic source mixing can change which observable is measured; (T1) is for these specified projected coefficients.

## Exact temporal selection rule

Use the covering lattice with fermionic deck character \((-1)^{n_0}\) for a period shift \(n\). The proper signed coordinate permutation \(h\) preserves this character, Haar measure and the Wilson–Majorana action. On finite Grassmann fibers the proper spin matrix has determinant one, moving 12-component site blocks has even parity, and an AP sign on a whole site also has determinant one. Hence the change of variables preserves even the undivided integral.

At half the temporal period, \(h y=-y=y-N_0e_0\). There is a factor \(-1\) on the three fields at \(y\), and no seam factor at the origin. If \(H s_0=z s_0\), the spin factors of the two cubic polarizations are \(z^3\) and \(z^{-3}\) (or the reversed powers with the inverse action). They cancel. Consequently the temporal numerator equals its negative, at every coupling and real mass, including singular backgrounds after integration. Thus \(\mathcal C_0=0\) for \(Z\ne0\). This selection rule holds on any even temporal extent at its half-period. It uses a seam-preserving half-turn; the quarter-turn \(R\) comparing the sources exchanges a P cycle with the AP cycle.

## The spatial coefficient in the actual normalized measure

Each \(P_\mu^-T_\mu+P_\mu^+T_\mu^\dagger\) is unitary on its two orthogonal spin blocks. Thus \(\|K\|\le4\), uniformly in the links. For \(d>4\), the inverse exists and its norm is at most \(1/(d-4)\). Along \(D_t=dI-tK,\ 0\le t\le1\), gamma-five Hermiticity gives real determinant; invertibility keeps its onsite sign. The Pfaffian quotient by the fixed onsite orientation is positive by continuity and its squared determinant relation. In this explicitly proved mass region the original signed measure itself therefore permits conditional expectations against a positive weight.

For fixed links and \(y=x+e_\mu\) on \(2^4\), the two directed edges reaching \(y\) are distinct integration variables. Write \(A=\operatorname{Ad}U_{x,\mu}\), \(B=(\operatorname{Ad}U_{y,\mu})^T\), with \(x=0\). The relative sign of the backward hop is \(\sigma_0=-1,\ \sigma_i=+1\). In the mixed contraction \(\langle b_x^a\bar b_y^b\rangle_U\), the matrix between the spin tests is \(D^{-1}_{xy}\), since \((CD)^{-1}C=D^{-1}\). Chirality gives \(s^\dagger P_\mu^\pm s=1/2\). Hence the leading color block in \(d^2\langle b_x\bar b_y\rangle_U\) is
\[
 M_\mu=(A+\sigma_\mu B)/2,\qquad \|M_\mu\|\le1.
\]
If \(A^TB=\operatorname{Ad}(q)\) for a unit quaternion \(q\), it has eigenvalues \(1,e^{\pm i\theta}\) with \(1+\operatorname{tr}\operatorname{Ad}(q)=4q_0^2\). Therefore
\[
 \det M_0=0,\qquad \det M_1=q_0^2.
 \tag{T2}
\]
For fixed \(B\) the latter has Haar mean \(1/4\) over the fundamental link giving \(A\), by the four-coordinate symmetry of Haar measure on the unit three-sphere.

Here are explicit errors for the spatial computation. Bipartiteness ensures that only odd hopping lengths connect \(x\) and \(y\); even lengths return to the same site parity. After scaling each contraction by \(d^2\), summing the Neumann tail gives
\[
 \|d^2\langle b_x\bar b_y\rangle_U-M_1\|
 \le u=\frac{64}{d^2(1-16/d^2)}.
\]
The length-zero same-site contractions of two identically polarized \(b\)'s (or two identically polarized \(\bar b\)'s) vanish by antisymmetry and diagonal color. Their remaining scaled entries have modulus at most \(v=16/[d(1-16/d^2)]\) by summing the even lengths \(\ge2\). The spin/color compressions and multiplication by \(C^{\pm1}\) have norm at most one. Multilinearity and the column norm bound give error at most \(3u(1+u)^2\) in the crossed determinant. The other nine Wick pairings each have one internal pair at each endpoint and one cross pair. Thus
\[
 \big|d^6\langle B_x\bar B_y\rangle_U-\det M_1\big|
 \le 3u(1+u)^2+9v^2(1+u) \le 3000/d^2 \quad(d\ge64).
 \tag{T3}
\]
Indeed \(u\le65/d^2,\ v\le17/d,\ 1+u\le17/16\). No background inverse is used outside this absolutely convergent, uniformly invertible mass domain.

To lower-bound (T2) under the **full** gauge and Pfaffian law, condition on all fundamental links except the one giving \(A\). Changing this link changes at most six plaquette terms, for a total action oscillation at most \(12\beta\). It changes \(D\) in two directed blocks with different row and column sites; each block has norm at most 2 and rank at most \(2\cdot3\). Thus \(\|\Delta D\|\le2,\ \operatorname{rank}\Delta D\le12\). Comparing two link values,
\[
 \det D'/\det D=\det(I+D^{-1}\Delta D),\qquad
 \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(CD)}
 \ge(1-2/(d-4))^6\ge 1/2\quad(d\ge32).
\]
At most 12 eigenvalues in the determinant differ from one, all within distance \(2/(d-4)\); the Pfaffian ratio is already known positive. Hence the conditional density with respect to normalized one-link Haar is everywhere at least \(e^{-12\beta}/2\). This proves \(\mathbb E_{\mathrm{full}}[\det M_1]\ge e^{-12\beta}/8\). Combine (T3) with the exact \(\mathcal C_0=0\) and \(3000/224^2<1/16\) to obtain (T1), taking the real part of the spatial coefficient if necessary.

For arbitrary fixed \(\beta\), integration of the finite Berezin polynomial gives polynomial numerators in \(d\), including through Pfaffian zeros. Uniformly on the compact link space \(\operatorname{Pf}(CD)/[d^{96}\operatorname{Pf}(C_{\rm all})]\to1\), since there are 192 Grassmann generators. Combining (T3) with dominated convergence gives \(d^{-90}N_1(d)\to\operatorname{Pf}(C_{\rm all})\int e^{-S_g}\det M_1\,dU\ne0\), where \(N_1\) is the undivided spatial numerator. The nonzero leading coefficient follows from Haar positivity of \(q_0^2\) on an open set and strict positivity of \(e^{-S_g}\). This proves the degree and exceptional-mass assertion. At \(\beta=0\) this leading coefficient divided by the leading coefficient of \(Z\) is exactly \(1/4\).

This calculation identifies an actual seam-sensitive, separated source coefficient even with full gauge integration. It rules out exact quarter-turn covariance for these finite-regulator tests. A physical-volume comparison for tests and their rotations in expanding charts, and control of local mixing on the tuned hierarchy, are still needed. The theorem neither locates the exceptional masses nor identifies the critical trajectory.


The companion [exact checker](verify_thermal.py) verifies the two spin lifts, the complete quaternion determinant polynomial, the nine internal Wick pairings, and the constants in (T1)–(T3). It also gives the flat \(m=0\) control \(\mathcal C_1=(19/325)^3,\ \mathcal C_0=0\); this last control uses flat links only. Run `python3 -I -B verify_thermal.py` from this directory for the finite algebra checks.
