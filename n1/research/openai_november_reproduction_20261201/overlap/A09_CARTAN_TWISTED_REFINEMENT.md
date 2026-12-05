# A09: full center covariance and finite index on every admitted Cartan chart

Input main \(\mathtt{a905311}\). Scope is solely the actual adjoint-overlap keeper of n1/research/overlap_adjoint_20261205: its \(\mathrm{SU}(2)\) links, smooth \(W_\beta\), represented mass-one kernel \(H\), \(D=(1+\gamma_5\operatorname{sign}H)/2\), fixed Majorana orientation, full source polynomial, and original real antiperiodic temporal line. No Wilson–Majorana import.

## Exact compact center background on the complete admitted set

Take a flat cellular \(B\in Z^2(\Lambda;\mathbb Z_2)\) and replace each plaquette factor by \(W_\beta((-1)^{B_p}U_p)\) with no new normalization. Under a link cochain \(\lambda\in C^1(\Lambda;\mathbb Z_2)\), send \(U_\ell\mapsto(-1)^{\lambda_\ell}U_\ell,\ B\mapsto B+\delta\lambda\). Each corrected plaquette and its Haar measure are unchanged; the original adjoint shifts, their thermal signs, \(H,D,CD_m\), fixed Berezin convention, and all source kernel strata are identical. A source function carrying a center charge is pulled back in this change of variables; an adjoint-only source needs no pullback because its transport is pointwise unchanged. SU(2) site gauge follows the original determinant-one coordinate congruence. The \(B\)-support has \(\|1-\operatorname{Ad}U_p\|\le1/60\), since the center disappears in \(\operatorname{Ad}\); hence the full \(H^2\ge1/2\) bound and larger gap collar still apply, without excluding any components.

Write \(\nu(U)=-\frac12\operatorname{Tr}\operatorname{sign}H(U)\). The existing exact full-source quarter-turn mass flip, not merely the massless vacuum identity, holds fieldwise with \((-1)^{\nu(U)/2}\). Its construction in axial_continuation.md is reused without smoothing the proved discontinuity. The infinitesimal local generator and its exact explicit mass term are those in measure_and_chiral.md, Section 7. This result alone leaves the index factor inside the gauge integral. Evenness does not move it outside.

## Exact all-volume Cartan result for phases on the actual support

Suppose the field is gauge equivalent to links in a single maximal torus. Choose the torus so \(U_\ell=\operatorname{diag}(e^{i\theta_\ell},e^{-i\theta_\ell})\) and take arbitrary real link phase representatives. Its charged adjoint line links are \(u_\ell=e^{2i\theta_\ell}\); the other charged line is conjugate, and the remaining line is neutral. Charge transport only is used for index calculation: all three lines still enter the physical weight and full source polynomial.

Write \(F_p\) for the real principal charged-line plaquette angle, \(A_p=F_p/2\) for the principal \(B\)-corrected fundamental angle. On the closed support,
\[
 |F_p|\le h_*:=4\arcsin(1/240)<1/59,\qquad
 2\,\delta\theta_p-F_p=2\pi k_p,\qquad k_p\equiv B_p\pmod2.
\]
The cube Bianchi relation gives \(\delta F\in2\pi\mathbb Z\), and \(6h_*<2\pi\) forces \(\delta F=0\) as a real cochain. On each coordinate two-torus \(m_{\mu\nu}=\sum F/(2\pi)\) is an integer independent of the transverse slice. Moreover \(m_{\mu\nu}\equiv\langle B,T^2_{\mu\nu}\rangle\pmod2\), since the period of \(\delta\theta\) is zero. For the exact constant curvature cochain \(F^{\rm c}_{\mu\nu}=2\pi m_{\mu\nu}/(L_\mu L_\nu)\), the bound \(\|F^{\rm c}\|_\infty\le\|F\|_\infty\) follows by averaging each plane.

Cohomology of the finite cellular torus gives a real one-cochain \(b\) with \(\delta b=F^{\rm c}-F\). The actual torus link deformation \(U_\ell(t)=U_\ell\operatorname{diag}(e^{itb_\ell/2},e^{-itb_\ell/2})\) holds the *same* \(B\) fixed. Each corrected fundamental plaquette now has angle \(\frac12[(1-t)F+tF^{\rm c}]\), remaining in the original cap. Its adjoint gap stays open and \(\nu\) is constant. The endpoint charged link field with constant curvature is the exact-edge transcript of the constant-curvature continuum line bundle with Chern class \(m\), up to a site gauge and flat torons. Indeed the ratio of two periodic link systems with identical plaquette phases is flat; its four circle holonomies fix its torons, and a flat ratio of unit holonomy is a site coboundary. Both choices of the thermal line are flat, but use precisely the original AP temporal line here.

## Certified refinement from the current cutoff, not an eventual comparison only

The starting rectangular grid is in cell units; the continuum line over the corresponding rectangular torus has curvature \(F^{\rm c}\) in that metric. Use the explicit directional trisection from [Yuan, arXiv:2612.01398v1, Section 4.3, Lemma 4.2](https://arxiv.org/html/2612.01398v1), with the following direct constant check rather than quoting its convenient \(\vartheta<1/100\) sufficient condition. On a direction split, identify three children by parallel transport. The fine split shift is the three-cycle composed with \(\operatorname{diag}(T_\mu,1,1)\) in the fine shift convention. Each transverse fine shift differs from the copied shift by at most \(2h_*/3\) from the holonomy of a rectangle of area at most \(2/3\). The source's bound on the total Hermitian operator difference is \(4h_*\) (two times each of the three transverse shift differences; the factor two can safely be kept). The copied kernel gap is at least \(\sqrt{1-30h_*}\) by the original donor/HJL commutator estimate, valid for arbitrary unitary shifts commuting with spin. Throughout:
\[
1-30h_*>1-30/59>16/59^2>(4h_*)^2.
\]
Thus straight interpolation is gapped for the entire first split. Rotation of the child three-cycle to \(\operatorname{diag}(1,-1,-1)\) commutes with copied transverse shifts; they keep the same gap estimate. On each \(-1\) auxiliary slot the kernel is \(\gamma_5(1+W_\perp)\); positivity of the real part of the transverse Wilson term gives gap at least one while contracting \(W_\perp\) to zero. The remaining discarded **comparison** references have zero trace of their spectral sign and are not removed from the physical source definition. The noninteracting real AP seam is transported unchanged. For arbitrary rectangular mesh during directional splits every length is at most its original cell unit, so the same inequalities apply; further isotropic rounds only decrease the flux per area unit of local cells. No bundle reconstruction with unknown curvature constants occurs here: the starting constant-curvature bundle and all its exact edge transports were fixed explicitly.

At arbitrarily fine trisections apply [Aoki–Fukaya–Furuta–Matsuo–Onogi–Yamaguchi, Theorem 3.8](https://doi.org/10.1007/s11005-026-02080-w) and the keeper's smooth_index_bridge.md mass homotopy for a fixed smooth field. Spectral signs at mass one therefore give the ordinary continuum index. With chirality sign irrelevant to mod four, the charged bundles \(L\oplus L^{-1}\) and neutral line yield
\[
 \nu(U)=\pm\langle c_1(L)^2,[T^4]\rangle
   =\pm2(m_{12}m_{34}-m_{13}m_{24}+m_{14}m_{23}).
\]
In particular
\[
(-1)^{\nu(U)/2}
=(-1)^{b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}},
\quad b_{\mu\nu}=\langle B,T^2_{\mu\nu}\rangle.
\]
Indeed an integral lift \(m\) computes the Pontryagin square on this torsion-free torus; changing \(m\) by \(2a\) leaves \(m^2\) unchanged modulo four. The phase is valid on any connected gapped neighborhood or component connected to such a Cartan point; the full mass flip and every saturated source coefficient inherit it there without division by a zero Pfaffian. Neither this proof nor the spectral gap claims that every admitted component is so connected.

## A genuine negative phase on a positive-Haar open set

On a \(20^4\) torus with original AP time, take a charged constant-flux field with \(m_{12}=m_{34}=1\), all other entries zero, and lift links to SU(2) torus square roots. The unique nearby-center sign of each fundamental plaquette gives a closed \(B\) with those two unit plane periods. The corrected fundamental plaquette angles in the nonzero planes have modulus \(\pi/400\), giving \(\|1-(-1)^BU_p\|=2\sin(\pi/800)<1/120\) by \(\pi<22/7\). In fact \(w(U)>0\) throughout the exact ball of angular radius \(4\arcsin(1/480)\) around identity: if \(U=e^{i\alpha\sigma_3}\), put \(V=U^{1/2}\), so both factors of \(f\) are strictly positive at \(V\) iff \(2\sin(|\alpha|/4)<1/240\), and hence on an open Haar neighborhood. Here \(2\sin(\pi/1600)<1/240\), proving positivity for the example directly. (The angular radius of this convolution ball follows from the \(f\) support \(2\sin(\gamma/2)<1/240\); with \(\gamma=\alpha/2\) this is \(|\alpha|<4\arcsin(1/480)\).) A sufficiently small open neighborhood in the **full** SU(2) link space retains the same gap, strict positive local weights, and \(|\nu|=2\). It thus has vanishing massless vacuum and nonzero saturated polynomial coefficients, actual phase \(-1\) there, and positive actual finite massive normalization for this \(B\). Products of all coordinate insertions remain nonzero on this open set as in the keeper's smooth-source obstruction.

## Remaining all-component bridge

[Abe–Morikawa–Onoda–Suzuki–Tanizaki, JHEP 08 (2023) 118, Section 4.1 and App. C](https://arxiv.org/html/2303.10977v2) constructs the geometric \(\mathrm{SO}(3)\) bundle and the exact fractional charge of these same closed center backgrounds; their admissibility \(e_{\rm fund}<2/27\) includes the keeper cap. This gives \(w_2=B\) and the geometric mod-four prediction \(p_1\equiv\mathcal P(B)\), but does not identify the literal overlap index. Yuan's general exact-edge reconstruction in Section 4.2 has \(\vartheta\le 5184\cdot60\pi^2 e_{\rm represented}\) and already requires \(e_{\rm represented}\le1/240\) in the projector proof. Those stated quantitative estimates do not cover \(e_{\rm represented}=1/60\). Nor does Weyl gauge-anomaly cancellation, even on all sufficiently smooth fields, supply the missing mixed global axial character. The actual full-domain A09 gap therefore reduces to a uniform index-preserving nonabelian interpolation at the original cap, or an independent mod-four representation-index identity on every supported component. It is not a removable bookkeeping issue. No gate closure or score increase is claimed.

