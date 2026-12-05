# C07 actual hard-fiber heatbath: two explicit pinching obstructions

Use the adjoint-overlap actual first factor-three hard coarse link product, exact based forest Haar change, original compact collar \(W_\beta=e^{\beta\operatorname{Tr}U/2}w\) and actual lifted \(F_m=\operatorname{Pf}(C_f(D_m+Q^TQ))>0\) on closed support (C01–C03). Its normalized scalar fiber law is (1) of OVERLAP_C07_EXACT_QUARTIC_HARD_FIBER_CHART. Set all prescribed coarse gauge links to identity; take any compatible volume with periods at least six. These are obstructions to worst-case single-link heatbath methods, not counterexamples to annealed locality or the quartic theorem itself.

Let \(R\) be the exact radial support angle \(2r_0\) of \(w\), with \(2\sin(r_0/2)=1/240\). Under the standard bi-invariant angle distance on \(SU(2)\cong S^3\), any elementary plaquette containing a free link \(u\) restricts \(u\) to the ball \(B(c_p,R)\) about its staple center: the link occurs once, and inversion/conjugation preserve the central angle. For a strictly admissible exterior with some nonempty interior, the true link-conditional density is
\[
 \frac{F_m(u,\omega)\prod_{p\ni e}W_\beta(U_p(u,\omega))}
      {\int F_m(v,\omega)\prod_{p\ni e}W_\beta(U_p(v,\omega))\,dH(v)}\,dH(u)
\tag{1}
\]
on the intersection of these balls. All nonincident factors cancel in this normalized conditional. No unlifted physical Pfaffian replaces \(F_m\). Every ball has \(R<\pi/2\), so the intersection is geodesically convex in the free link even though the joint fiber is not.

## 1. Worst-case single-neighbor total-variation influence is exactly one

Choose an internal direction-one free edge \(e\) at residual vertex \((0,1,1,0)\), and the two parallel edges \(e_\pm\) shifted in direction two by \(\pm1\). All are off the increasing-coordinate forest since the higher residual coordinate in direction three is 1. None is on any prescribed coarse-axis path. Set all other exterior links to identity. Use quaternion generators \(e_1,e_2,e_3\) and let \(L=R-\varepsilon\). In the first exterior assign \(q_\pm=\exp(\pm L e_3)\) to the private parallel edges. Two incident plaquettes of \(e\) have centers \(q_+\), \(q_-\), respectively (one product is \(u q_+^{-1}\), the other \(q_-u^{-1}\)); its other four centers are identity. Other plaquettes contain at most one private parallel edge (they are separated by two fine steps) and are strictly inside the collar for \(\varepsilon>0\). Thus this exterior has positive marginal and the link law is supported in
\[
 \mathcal L_\varepsilon=B(q_+,R)\cap B(q_-,R)\cap B(1,R).
\]
For \(u=(u_0,\mathbf u)\), adding its two staple conditions shows \(u_0>\cos R/\cos(R-\varepsilon)\). Consequently \(\mathcal L_\varepsilon\) lies in an identity ball of radius \(O_R(\sqrt{\varepsilon})\) and Haar volume \(O_R(\varepsilon^{3/2})\); in the limit the two closed radius-\(R\) balls meet only at the identity, by midpoint uniqueness at separation \(2R<\pi\).

In the second exterior change only \(e_+\) to
\[
 q_+^\phi=\exp[L(\cos\phi\,e_3+\sin\phi\,e_1)],\qquad 0<\phi\ll1.
\]
All other links remain identical. For fixed \(\phi>0\), even at \(\varepsilon=0\) its two limiting centers have separation \(d_\phi<2R\), since
\(\cos d_\phi=\cos^2 R-\sin^2 R\cos\phi\).
Their unique geodesic midpoint also lies strictly inside \(B(1,R)\); this follows from convexity of that ball or its positive-real-part midpoint formula. Thus some open ball is contained strictly in the tilted support for all small \(\varepsilon>0\), with strictly positive factors and positive continuous \(F_m\). Here the limiting exterior itself can have zero nonincident collar factors, but they cancel in (1) for every \(\varepsilon>0\); the normalized heatbath denominator does not have those factors. At fixed volume, \(m\in[0,1]\), finite \(\beta\), and fixed \(\phi\), the tilted heatbath puts vanishing mass on \(\mathcal L_\varepsilon\) as \(\varepsilon\to0\). The first one puts mass one on it. Hence the supremum TV influence of one distinct free link is exactly one. This is robust to an essential-sup interpretation: at each strictly positive \(\varepsilon\), the normalizers and law are continuous on positive marginal neighborhoods by dominated convergence, so arbitrarily high TV values persist on open sets of admissible exteriors with one specified distinct update.

There is also a volume-uniform rate at each \(\beta\). For \(\phi\) small, \(R-d_\phi/2\ge c_R\phi^2\) by the cosine formula (use \(1-\cos\phi\ge\phi^2/4\) and Lipschitz continuity of cosine). The midpoint stays well inside the four identity constraints. A ball of radius \(c_R'\phi^2\) about the limiting midpoint stays inside all tilted constraints by angular margin \(c_R''\phi^2\) when \(\varepsilon\ll_R\phi^2\). The literal bump convolution satisfies
\[
 w(R-\delta)\ge c_R \delta^3 e^{-C_R/\delta}
\quad (0<\delta\ll_R1)
\]
uniformly for angles at most \(R-\delta\). Integrate the convolution over a radius-\(\delta/4\) ball around its geodesic midpoint, where both bump arguments are \(\le r_0-\delta/4\); the defining denominator of the smooth bump exponent is then \(\ge c_R\delta\) by the elementary sine-square difference, and the ball's Haar volume is of order \(\delta^3\). The rooted one-link derivative of \(\log F_m\) from C03 bounds its sup/inf ratio over the tilted feasible lens by \(e^{C R}\) uniformly in volume and real mass: join any two points by the geodesic in that convex lens and integrate the derivative along the admitted one-link path. The Wilson ratio over six incident plaquettes is at most \(e^{6\beta(1-\cos R)}\). Only the two pinching collar factors cost the endpoint estimate. Dividing their lower density and the small-ball volume into the bounded density on the old lens gives
\[
 \mu_{e,\varepsilon}^{\phi}(\mathcal L_\varepsilon)
 \le C_R \varepsilon^{3/2}\phi^{-18}
       \exp[C_R'/\phi^2+6\beta(1-\cos R)] .
\tag{2}
\]
The constants absorb the lifted Pf ratio and the four identity-collar factors. This permits \(\phi\to0\) and even running \(\beta\) by choosing \(\varepsilon\) smaller, so no uniform TV modulus for arbitrarily small exterior perturbations is available. Strong single-coordinate convexity, shrinking conditional variance, or the finite lifted gauge derivative do not contradict (2).

## 2. No uniform conditional rare-defect or flat-center claim, even with all coarse links flat

The conditional law can also pin a free link a fixed distance away from its flat reference. Keep nontrivial links only in direction one starting at longitudinal coordinate zero, all other directions identity. On the transverse quotient torus with coordinates \((x_2,x_3,x_4)\), prescribe a real Cartan angle profile \(A\):
* \(A=0\) on all transverse coarse-root grid points (all three coordinates multiples of three);
* \(A=r_*=R/3\) at \(z=(1,1,0)\) (the endpoint of the free link in these coordinates), and at its four nearest neighbors in directions three and four;
* \(A=r_*\pm L\) at \(z\pm\hat2\), with \(L=R-\varepsilon\), \(0<\varepsilon<R/4\).

These data are pairwise \(L\)-Lipschitz in the transverse fine graph distance: the positive private point has distance at least two from every grid root and \(r_*+L\le2L\); the negative private point is at least one and \(|r_*-L|\le L\); the private pair is separated by two and differs by \(2L\); differences to the other assigned nongrid points are at most \(L\). The McShane profile
\[
 A(z')=\min_{z''\text{ assigned}}\{A(z'')+L\,d(z',z'')\}
\]
extends the data and obeys the same Lipschitz bound on the quotient. Set the direction-one link at longitudinal zero to \(\exp[A(z')e_3]\). Every nonidentity plaquette angle is a Cartan angle difference between parallel links of at most \(L<R\); all other plaquettes are identity. Every direction-one forest link has all higher residual coordinates zero and therefore angle zero; all retained root straight paths likewise have identity products. Thus the entire exterior is an actual strictly admitted, flat-coarse, already forest-fixed configuration.

At the selected free edge remove the assigned value and run the actual heatbath (1). Two staple centers now equal \(q_*\exp(\pm Le_3)\), \(q_*=\exp(r_*e_3)\), and the other four centers equal \(q_*\). The whole feasible conditional lens lies within \(O_R(\sqrt\varepsilon)\) of \(q_*\), by translation of the first old-lens bound. Choose fixed sufficiently small \(\varepsilon>0\). Its actual heatbath, at **every** \(\beta\) and stated mass, then has probability one of a relative defect, for example \(d(u,1)>r_*/2\), with the same coarse flat reference \(U_e^0=1\). The conclusion persists under small admissible exterior perturbations by the support margin. This forbids a uniform normalized bad-probability estimate conditional on arbitrary exterior, or a uniform flat-center estimate from one-coordinate variance alone. It does not show a large *annealed* probability of such exteriors under the full lifted law.

## Consequence

A worst-case single-coordinate TV/Dobrushin contraction or rare-defect estimate cannot globalize the C07 chart result on this real hard fiber, even after exact based forest fixing and with the actual positive lifted Pf included. Block updates that swallow pinching neighbors, annealed joint defect/exterior probability bounds, or a weaker transportation metric remain possible and are not decided here. The full rooted unrestricted covariance and C07 score remain open.
