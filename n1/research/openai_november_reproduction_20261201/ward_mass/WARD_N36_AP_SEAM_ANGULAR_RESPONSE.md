# N36 AP seam: retained angular color response versus premature trace projection

Use the exact frozen exterior, selected antiperiodic Fourier blocks, heavy mass \(m=-1/2\), link orientation and original Majorana pin sign of [the N36 radial stiffness fixture](WARD_N36_AP_SEAM_HAAR_POLE_AND_RESPONSE.md). The time/spin pins are \(b=(12,\mathbf0,\mathrm{spin}\,0)\), \(c=(0,\mathbf0,\mathrm{spin}\,1)\); allow their respective color indices \(a,b=0,1,2\). Let \(H_{ab}\) be the ordered **undivided** cofactor divided by the fixed flat-reference Pfaffian, not by a field-dependent Pfaffian. Here \(b\) as a matrix index is the color of the second pin. Put the fundamental quaternion \(q=(x,\sqrt y\,n)\), \(y=1-x^2\), \(n\in S^2\); the rotation generator \(L_n v=n\times v\) thus has \((L_n)_{10}=n_3\) with \(n=(n_1,n_2,n_3)\).

## Exact color tensor, before the Haar contractions

Keep \(g,\alpha,\mu,F,u_\pm\) from the radial fixture, and set \(K=u_--u_+\), \(T=(u_++u_-)(1-2\alpha)\). The full cofactor has the exact form
\[
 H(q)=gF^2 I -T y F(I-nn^\mathsf T)+K x\sqrt y\,F L_n,\qquad V(q)=F^2.
\]
In the two transverse eigenchannels, the forward and reverse color responses are
\[
 (R-I)(I+\alpha(R-I))^{-1}
 =[-2(1-2\alpha)y(I-nn^\mathsf T)+2x\sqrt y L_n]/F
\]
and its transpose. The neutral channel vanishes in these variations. The minus hop gets the first matrix with ordered factor \(u_-/2\), the plus hop the transpose with \(u_+/2\); multiply by the oriented vacuum to get the displayed polynomial. Thus this expression continues through zeros even though \(F>0\) throughout this fixture. It transforms by a common adjoint conjugation, not by a separate color trace on each source.

At the actual staple pole \(q=1\), the coordinate component \(H_{10}\) has nonzero tangent along the \(q_3\) circle, exactly \(K>0\), unlike the equal-color radial source. At the archived fixed forward rotation with \(R_{10}=4/5,R_{00}=3/5\) it equals \(2KF/5\). An independent **real 24-row** oriented selected inverse update and determinant-square interval solve reproduces \(H_{10}=6.43535596147089\ldots\,10^{-8}\); it verifies the antisymmetric sign without using complex color eigenvectors in the replay.

## Finite angular moments and a center-even actual adjoint mark

Fix the same physical \(\kappa=24\log36\). Introduce a transverse staple source by weighting the exact one-link heatbath by \(e^{\sum_{j=1}^3\lambda_j q_j}\) and renormalizing. The unmarked off-diagonal cofactor is zero by angular symmetry. At zero source (where \(V\) remains the physical oriented restricted vacuum),
\[
 \partial_{\lambda_3}\mathbb E[H_{10}]
      =\frac K3\mathbb E[x y F],
 \qquad
 \partial_{\lambda_1}\partial_{\lambda_2}\mathbb E[H_{10}]
      =\frac T{15}\mathbb E[y^2F].
\]
The \(S^2\) moments are \(\mathbb E n_3^2=1/3\) and \(\mathbb E n_1^2n_2^2=1/15\); the antisymmetric and symmetric terms do not mix. Gauge heatbath normalization terms vanish in these slots because the base means of \(q_i,q_1q_2,H_{10}\) are zero. This varies an explicit one-link test weight, **not** a gauge-exterior path that would also differentiate other fermion blocks.

There is a center-even version. Let \(A=(R-R^\mathsf T)/4=x\sqrt y L_n\). Weight by \(e^{\eta A_{10}}\), with \(A_{10}=xq_3\) the actual antisymmetrized adjoint link component. Then at \(\eta=0\)
\[
 \partial_\eta\mathbb E[H_{10}]=\frac K3\mathbb E[x^2 yF].
\]
The actual symmetric off-diagonal mark \((R_{10}+R_{01})/4=q_1q_2\) as a first-order source produces the same quadrupole as the mixed \(\lambda\) derivative above. The verifier certifies the oriented rates below (approximations to its integer intervals). The quotient rates divide the integrated marked cofactor by **this fixture's exact signed** \(\mathbb E V\), not by a fieldwise Pfaffian. No mixed vacuum correction survives for these slots by angular symmetry.

| Retained transverse test | Raw \(\mathbb E H_{10}\) response | \(\mathbb E H_{10}/\mathbb E V\) response |
|---|---:|---:|
| \(q_3\) | \(1.81754403530191954\,10^{-9}\) | \(1.83291147060542778\,10^{-9}\) |
| \(A_{10}=xq_3\) | \(1.76593835514407280\,10^{-9}\) | \(1.78086946156876655\,10^{-9}\) |
| \(q_1q_2\) | \(2.45023656878863339\,10^{-11}\) | \(2.47095345444191249\,10^{-11}\) |

The adjoint dipole and quadrupole are already strictly positive at zero and every positive stiffness, by the outward signs of \(K,T\) and the nonnegative conditional radial factors. The fundamental \(q_3\) slot is positive at strictly positive \(\kappa\) by pairing \(x\) and \(-x\) against \(e^{\kappa x}\). No large-\(\kappa\) approximation is used.

## Scalarize after paired contraction

Replacing \(H\) by \((\operatorname{tr}H/3)I\) before contraction kills all these angular responses exactly. But the scalar contractions with the actual traceless adjoint tensors retain a nonzero signed value. In this common color frame define \(B=(R+R^\mathsf T)/4-(\operatorname{tr}R)I/6=y(nn^\mathsf T-I/3)\). Then with the Frobenius pairing
\[
 \langle H,A\rangle_F=2K x^2yF,\qquad
 \langle H,B\rangle_F=\tfrac23 T y^2F.
\]
The two actual scalar expectations are respectively six times the raw center-even dipole and ten times the raw quadrupole in the table. Their invariance under a simultaneous color rotation does not require the individual factors to be invariant. This explicitly diagnoses why premature isotropic projection can delete a signal even in a later contracted scalar. A physical source at separated sites needs its actual parallel transport, spin and clover sums; this frozen coordinate-frame fixture is not that complete gauge-integrated Ward reader or an unrestricted result.

Run `node check_n36_ap_seam_angular_response.mjs`. It independently encloses the genuine \(36^4\) AP mesh using fixed integer arithmetic at scale \(10^{48}\), verifies the earlier radial archive, and uses exact angular contractions plus positive Haar radial series through degree six and term 400. The archived \(24\)-row real determinant and off-diagonal source solve have directed nonzero pivots; the resulting values agree with the exact angular polynomial. The moment signs, orientation and quotient response are checked as strict inequalities.

## Response to the original Wilson stiffness

Vary the original scalar staple stiffness \(\kappa\) at fixed flat exterior, holding the center-even adjoint mark \(A=(R-R^T)/4\) fixed as a function on the link. For the \((1,0)\) component, its raw marked response is \(D(\kappa)=K\mathbb E_\kappa[x^2 y F]/3\), and the normalized response is \(D/\mathbb E_\kappa V\). Thus
\[
 D'=(K/3)\operatorname{Cov}_\kappa(x^2yF,x),\qquad
 (D/\mathbb E_\kappa V)'=
 \frac{D'\mathbb E_\kappa V-D\operatorname{Cov}_\kappa(V,x)}{(\mathbb E_\kappa V)^2}.
\]
The extra native Haar moment \(\mathbb E_\kappa x^7\) gives strict outward enclosures at the physical \(\kappa=24\log36\): \(D'\in(-1.88456169287226,-1.88456169287225)10^{-11}\), and the quotient derivative is in \((-1.91763540867184,-1.91763540867183)10^{-11}\). The fully contracted scalar has six identical contributions by orientation averaging, so both derivatives multiply by six. The marked scalar response is positive but *decreases* at the physical stiffness; in contrast the color-diagonal unmarked quotient in the same fixture has positive stiffness derivative. Dropping the transverse source before contraction loses both the nonzero mean and the opposite sign of its flow. These are fixed-exterior diagnostics, not inequalities for the full Ward sum.
