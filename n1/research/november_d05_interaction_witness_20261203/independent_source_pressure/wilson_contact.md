# The pointwise mass floor and the two cancelling Wilson terms

Renko6626, Issue #299, original signed Wilson–Majorana route. This calculation concerns a local scalar-mass variation at fixed gauge and bare parameters. It explains exactly what survives a uniform positive bound on the conditional mass response when the gauge observable is centered.

## Original operator and source

Let the four-dimensional lattice have periodic spatial spinors and an antiperiodic temporal seam. The finite physical Wilson trace uses every spin, adjoint color and gauge sector. At a fine history let
\[
 V_\mu=P_\mu^- T_\mu+P_\mu^+ T_\mu^*,\quad
 P_\mu^\pm=(1\pm\gamma_\mu)/2,\quad
 A=\sum_{\mu=0}^3 V_\mu,\quad b=4+m,\quad D=bI-A.
\]
Here the unitary shifts include the adjoint links and the physical seam. They commute with their spin projectors. Consequently each \(V_\mu\) is unitary. Write \(p=\operatorname{Pf}(CD)/\operatorname{Pf}(C)\) in the oriented real convention and \(w=e^{-\beta E}\). For real scalar weights \(f_x\), \(F=\sum_x f_x\Pi_x\) acts on the entire twelve-dimensional fiber at each site. A smooth physical mass variation has \(f_x=a f_{\rm phys}(ax)\), up to its independently chosen source normalization. Define \(J_f=\partial_u p(D+uF)|_0\). A **positive action-mass shift** inserts \(-\sum_x f_x\lambda_x^TC\lambda_x/2\) into the integral. A source for the positive bilinear reverses the final connected sign. [Wilson convention and directional unitarity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md#L16-L43) · [Local mass and the exact source map](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L45-L83)

Set \(K=pD^{-1}\) where \(D\) is invertible. It extends through every singular field as \([\operatorname{Pf}(CD)(CD)^{-1}]C/\operatorname{Pf}(C)\), using the skew complementary Pfaffian minors in square brackets. Thus \(DK=pI\) and \(2J_f=\operatorname{Tr}(KF)\) everywhere by polynomial continuation in the diagonal mass, even at fixed gauge. Gamma-five Hermiticity and \([F,\gamma_5]=0\) make this trace real. No gauge-dependent division defines \(J_f\) at a zero.

## An undivided identity for the original signed source

For \(f_x\ge0\), take \(W=F^{1/2}\). Writing \(\|\cdot\|_2\) for the Hilbert–Schmidt norm, one has
\[
 4b\,pJ_f-12\Big(\sum_x f_x\Big)p^2
 =(b^2-16)\|KW\|_2^2+
   \sum_{\mu<\nu}\|(V_\mu-V_\nu)KW\|_2^2.                 \tag{1}
\]
The identity holds at all real masses and all field configurations. For signed profiles, polarize linearly in the diagonal weights or subtract the identities for their positive and negative parts. Expand the six pair differences to obtain
\[
 \sum_{\mu<\nu}(V_\mu-V_\nu)^*(V_\mu-V_\nu)=16I-A^*A.
\]
The identity \(b(D+D^*)-D^*D=b^2I-A^*A\) follows by inserting \(D=bI-A\). Multiply it by \(K^*\) and \(K\) and use \(DK=pI\). The left hand side is \(bp(K+K^*)-p^2 I\). Trace against \(F\), using \(\operatorname{Tr}F=12\sum_x f_x\). This proves (1), including the constant, sign and every pair of directions.

For \(m>0\), \(\operatorname{Re}D\succeq mI\), and continuation from large positive mass fixes \(p>0\) at each history. Both terms on the right of (1) are nonnegative. For \(m=0\), take the pointwise limit in the undivided inequality. Throughout \(m\ge0\) this gives the actual lower bound
\[
 J_f(U)\ \ge\ \frac{3}{4+m}\Big(\sum_x f_x\Big)p(U).
                                                               \tag{2}
\]
For \(b\ge4\) the same computation yields the sharper coefficient \(6/(8+m)\). Indeed \(\|D\|\le b+4\) and \(DK=pI\) imply \(\|KW\|_2^2\ge 12p^2\sum f_x/(b+4)^2\). Keep this contribution to (1), using \(b^2-16\ge0\), and take the same limit at zero mass. Both bounds remain true after multiplying by any nonnegative gauge functional and integrating with the original weight. The supplied lower bound is proportional to the vacuum coefficient. Its contribution to every **centered** mixed reading is exactly zero.

More explicitly, for a real mass-independent gauge probe \(G\) at the fixed regulator, write \(Z=\int wp\) and \(q=\int wGp/Z\). Differentiate \(\log\int w e^{sG}p(D+uF)\) first at \(s=u=0\); the mixed derivative is
\[
 \mathcal C=\frac{1}{Z}\int w(G-q)J_f
   =\frac{1}{Z}\int w(G-q)
       \left[J_f-\frac{3}{4+m}\Big(\sum_x f_x\Big)p\right].       \tag{3}
\]
The second equality applies whenever \(4+m\ne0\) and \(Z\ne0\). At fixed positive physical separation it still holds, irrespective of how large the positive contribution in (2) becomes. This subtraction removes only the displayed gauge-independent identity contribution. A gauge-dependent independently prescribed operator mixing contributes its own reading. If the probe depends on the mass source, the mixed derivative additionally contains \(Z^{-1}\int w p\,\partial_uG|_0\). A mixed term in the source action adds its own signed insertion. With the independent local mass and positive exponential gauge tilt just defined both contact terms vanish. For a Wilson coupling shift the gauge insertion is minus the corresponding action density. Ordinary coincident source products are taken in the original Grassmann algebra before applying their coherent images. [Full coincident-source prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L348-L400)

## Why estimating the two Wilson terms separately fails at negative mass

Take the regular split Wilson zero with \(N=3t\ge36\), \(-1/2592\le m<0\) and a nonnegative nonempty sampled physical mass test as in the [separated-pole calculation](zero_pair.md). Here \(J_f\ne0\), whence \(KW\ne0\). At that very field (1) implies
\[
 \sum_{\mu<\nu}\|(V_\mu-V_\nu)KW\|_2^2
 = -m(m+8)\|KW\|_2^2>0 .
\]
Both terms on the right of (1) are nonzero with opposite signs. In the divided score \(J_f/p\), the two corresponding squared-norm terms divide by \(4b p^2\). In a small regular chart with real coordinate \(v=p\), the numerators of both magnitudes are bounded below. The positive absolute-Pfaffian density is a positive smooth factor times \(|v|\,dv\,dy\). **Each magnitude has infinite first moment**, by \(\int_0^\epsilon dv/v\), separately on either side. At one of two center-related lifts the centered separated magnetic probe is also bounded away from zero. The very same divergence holds with that additional absolute weight. The combined score, multiplied by \(|p|\), is locally integrable because \(J_f\) is a polynomial. Taking absolute estimates on each squared norm destroys an actual cancellation at the physical kernel. The real undivided numerator in (3) remains finite. [Regular crossing and chirality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d1c398d20b9810b6d383487f8667ed4f06bb4bb/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L30-L58)

The positive-mass floor and negative-mass obstruction are finite-cutoff statements on the original source. The latter applies at every cutoff of any negative trajectory in the specified range, with no cutoff-uniform lower bound on the size of its regular chart. Neither calculation fixes the interacting Ward mass, physical composite prescription, or signed lower bound for (3).

## Exact axial check on the same Wilson measure

The primary Issue #299 author supplied another physical-source calculation. To distinguish the hopping part here from the Pfaffian cofactor \(K\) above, write \(D=K_{\rm kin}+W_{\rm Wil}+m\), with \(K_{\rm kin}\) anticommuting and \(W_{\rm Wil}\) commuting with \(\gamma_5\). Put \(\Gamma=f\gamma_5\) for a real site multiplier. The periodic scalar \(f\) preserves the temporal spinor seam. The finite Berezin change \(\lambda\mapsto e^{s\Gamma}\lambda\) has Jacobian one since \(\mathrm{Tr}\Gamma=0\), and \(\Gamma^TC=C\Gamma\). At each fixed gauge field differentiating it gives precisely
\[
 I_U\!\left(\tfrac12\lambda^TC\{\Gamma,D\}\lambda\right)=0,\qquad
 \{\Gamma,D\}=([K_{\rm kin},f]+\{W_{\rm Wil},f\}+2mf)\gamma_5 .
\]
Here \(I_U\) is the undivided Berezin integral. The identity holds even at a Pfaffian zero. Define
\[
 A_f=-\tfrac12\lambda^TC[K_{\rm kin},f]\gamma_5\lambda,\quad
 B_f=\tfrac12\lambda^TC\{W_{\rm Wil},f\}\gamma_5\lambda,\quad
 P_f=\lambda^TCf\gamma_5\lambda .
\]
A gauge spectator \(G\) has zero axial variation, so multiplying and then subtracting the vacuum identity gives \(\mathrm{Cov}(G,A_f)=\mathrm{Cov}(G,B_f+mP_f)\). A fermion-dependent spectator would contribute its own variation. Localizing \(f\) keeps the Wilson anticommutator, including both endpoint weights of a hop, and the kinetic current commutator, including the profile difference. For the proposed convention with anomaly coefficient four, the additional physical estimate would be convergence of \(\mathrm{Cov}(G,B_f+mP_f-4q_f)\) to zero after independently fixing the renormalized operators, phases and contacts. A nonzero separated topological-density reading and the requisite independent Wick comparison would still need proof. The finite Jacobian supplies no such term. [Original Wilson operator and canonical source conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/85526eb1237315a51e674408f064023da3a32b7a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L13-L49)
