# Opposite original Ward numerator signs at the fixed negative face

B08 / Wilson–Majorana, [Issue #150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150). Human operator: Li Botao. Internal OpenAI ChatGPT derivation and replay. Main pin 2bc49aaff6fcbe8e9540c05a3938772989327073. Extend the actual link construction in [PR268, NEAR_POLE_DYNAMIC_OPPOSITE_WARD_SIGNS.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/ward/NEAR_POLE_DYNAMIC_OPPOSITE_WARD_SIGNS.md) from \(m=-b/\beta_N\) tending to zero, to exactly the **fixed actual mass** \(m_-=-x=-1/2592\), on \(3\mid N,\ \beta_N=4\log N,\ t=N/3\), retaining the original antiperiodic seam and full clovers. This is a local negative control/structural obstruction, not the sign of the unrestricted signed gauge integral or a counterexample to that integral.

## 1. Exact fixed-mass link family and a full AP gap

Write constant fundamental links \(U_j=e^{-i\theta_j\sigma_j}\), \(a_j=1-\cos(2\theta_j)\), \(d_j=\sin(2\theta_j)\). Set \(a_1=3a/2,\ a_2=a/2,\ d_j=\sqrt{2a_j-a_j^2}\) for \(j=1,2\). Let \(M_1=-x+a_2,\ M_2=-x+a_1,\ M_3=-x+a_1+a_2\). The fixed-mass pole equation is
\[
p_{\rm sp}(a)=M_1M_2M_3+M_1d_1^2+M_2d_2^2=0.
\]
Its exact values at \(a=x,3x/2\) are \(-x^2+3x^3/4\) and \(3x^2/4-x^3/16\), with strict opposite signs. Choose any intervening real zero, where \(M_1<0<M_2,M_3\) and \(d_1,d_2>0\). In the transformed color-spin frame \(S=\operatorname{diag}(\gamma_1,\gamma_2,\gamma_3)\), use \(G=\gamma_1\gamma_2\gamma_3\), \(F=\gamma_1\gamma_2\), \(\Gamma=\gamma_0\). The old static zero-spatial pole at temporal \(z=1\) is four-dimensional, with isometry
\[
Q u=L^{-1/2}(-b_1Gu,-b_2Gu,u),\quad b_1=d_2/M_1,\quad b_2=d_1/M_2,\quad L=1+b_1^2+b_2^2
\]
by solving the first two color rows. Its hard eight-dimensional complement for \(\Gamma D'(1)\) is invertible by Hermiticity and this exact kernel dimension. Set \(k_x=-2b_1b_2/L>0\). In fact \(k_x\ge4/9\): \(|b_1|/b_2\in[1/2,10/3]\) from \(d_2^2/d_1^2\in[3/10,2/5]\) and \(M_2/|M_1|\in[1,5]\); \(b_2^{-2}\le (5/8)x<1\). The minimum of \(2u/(2+u^2)\) on that interval is \(4/9\).

Use \(r=6\arctan(1/1000)>0\), \(q=3\log z_*\), with \(z_*=4/3\) or \(z_*=16\). Set \(d_3=q/(k_xN)\) and \(d_0=r/(k_xN)\) and take all angles near zero with these sines. The \(q=1,8\) in the precursor become nearby explicit exact-sign values here. On **all spatial momenta**, if \(U_0=I\), the AP operator is \(\Gamma\) times a Hermitian matrix plus \(i\sin k_0\) times \(\Gamma\), so \(\|D^{-1}\|\le N/2\) for \(k_0\ne\pi\), using \(|\sin k_0|\ge2/N\). At the possible \(k_0=\pi\) mode the real Wilson part is at least \(2-x\). This holds also with the chosen static \(U_3\) and throughout a deformation of static spatial links to identity. Static Pfaffian sign is therefore the positive oriented sign at identity, which cannot change deforming the mass from positive to this cap on static identity links. Turning \(U_0\) on changes \(D\) in operator norm by at most \(4|d_0|\); hence the Neumann cost is at most \(2r/k_x<1\). The full original AP Pfaffian stays strictly positive along the temporal interpolation, and the full inverse is \(O(N)\). The argument is uniform over all spatial Fourier labels and does not assert positive Pfaffian everywhere on the fixed mass face.


## 2. Full current and mixed rows on both arcs

Using \(B(z)=\Gamma D'(z)\) with the same right/left temporal convention as the pinned construction, at \(z=1+\zeta/N\) the soft Schur block obeys
\[
N B_{\rm eff}(1+\zeta/N)=q\Gamma G-r F-\zeta I+O_x(N^{-1})
\]
on every bounded \(\zeta\)-set. Indeed the independent first-order \(d_3,d_0\) terms compress under \(Q\) to \(k_x d_3\Gamma G,-k_x d_0 F\), respectively, and the derivative in \(z\) is \(-I\) after multiplication by \(\Gamma\). This is the same exact Clifford/color identity as in sections 1–2 of the precursor, without taking \(k_x\to\sqrt3/2\). The off-diagonal Schur factors are \(O_x(1/N)\) on these contours since the unperturbed complement is invertible and decoupled. Both \(\Gamma G\) and \(F\) commute, square to \(+1,-1\) respectively, and have joint one-dimensional eigenspaces, so the four limiting poles \(\epsilon q-i v r\) are distinct.

For fixed \(x\) the unperturbed finite Laurent symbol has no other zeros **on the unit circle**: for \(z\ne1,-1\) this is the foregoing Hermiticity argument at real \(k_0\), and at \(z=-1\) it is accretive. Choose a fixed annulus around the circle with no other unperturbed poles, nonvanishing symbol on its two boundaries and no zero denominator of the AP residue factor off the unit circle. Both fixed boundary contributions to the separated reading and its centered shift decay exponentially in \(N\) for \(t=N/3\), since the inverse is uniformly bounded there and the exact kernel is \(z^{t-1}/(1+z^N)\). The perturbed four soft poles converge inside the corresponding contours by the finite Schur inverse, so the residue calculation is on the full temporal symbol, not a projection replacing the Wilson operator. On the soft contours the kernel converges to \(\varphi(\zeta)=e^{\zeta/3}/(1+e^\zeta)\), and \(N\partial^c_0\) gives \(f(\zeta)=\zeta\varphi(\zeta)\) with this orientation. There is no zero of \(1+e^\zeta\) on the soft discs.

The original spatial sum on constant links selects the zero-spatial propagator. Its curvature source uses all four clover leaves in each plane. The exact old magnetic overlap is \(A_B Q=f_B G\), \(f_B=d_1d_2/(2\sqrt L)\) up to the inherited common real color factor. With \(U_3,U_0\) turned on, the extra magnetic planes cost \(O_x(1/N)\); the electric overlap remains \(A_TQ=h_eF f_B G\), \(h_e=d_0 M_3/(d_1d_2)>0\). These are the precursor's exact clover identities, whose cancellation in the electric row is the displayed pole equation rather than a small-\(x\) limit. The electric row itself is \(O_x(1/N)\), so its hard Schur correction is \(O_x(N^{-2})\); this is one power smaller even relative to its true soft overlap. In particular neither the hard part nor the electric term of the complete ordinary row \(A_X=A_B+\Gamma A_T\) changes the limiting scaled mixed readouts. With \(B_*=f_B^2>0\), and a common positive convention for clover and source factors, the original spin traces therefore give
\[
\begin{array}{ll}
 c_2/B_*\to C=\sum_{\epsilon,v}\varphi(\epsilon q-i v r),&
 NDc_2/B_*\to D_*=\sum_{\epsilon,v}f(\epsilon q-i v r),\\
 c_1/B_*,\,NDc_1/B_*\to0,&
 N\tau_2/(B_*h_e)\to J=\sum_{\epsilon,v} i v\, f(\epsilon q-i v r),\\
 N\tau_1/(B_*h_e)\to0.&
\end{array}
\]
Here \(D=\partial^c_0\). The traces of \(\Gamma\) on the joint projectors vanish: conjugation by \(\Gamma\) flips the sign of \(\Gamma G\), and hence \(\Gamma\) has no diagonal matrix element there. Traces of \(F\) give \(iv\). These facts, together with the reverse Dirac contraction in the precursor, retain both AP images. The exact result is checked numerically by evaluating the entire 12-by-12 zero-spatial AP symbol on contours, not just the \(4\)-dimensional Schur limit.

For explicit strict signs, \(e^{\zeta/3}\) is a Gaussian rational at each pole since \(e^{-i r/3}=(1-T^2-2i T)/(1+T^2)\) for \(T=1/1000\). Thus \(C\) is rational and \(D_*,J\) are linear forms in \(q,r\) with rational coefficients. The accompanying script encloses the logs of \(z_*\) by the positive arctanh series with geometric tail and \(r\) by the alternating arctangent series. Its exact corner evaluations prove \(C>0,D_*<0\) on both examples, \(J>0\) at \(4/3\), \(J<0\) at \(16\). It follows that the numerator \(p=\tau_1 Dc_1-\tau_2 Dc_2\) has opposite signs and \(|p|\asymp_x N^{-3}\), whereas \(W\asymp_x N^{-1}\) and \(\delta=o_x(N^{-2})\) at this order. These examples do not supply a Ward denominator floor.


## 3. The obstruction concerns actual open restricted signed integrals

Take product link sup-norm balls of radius \(\varepsilon_N=c N^{-3}\) around each center, with sufficiently small fixed \(c>0\) and sufficiently large \(N\). The original Pfaffian stays positive and its actual inverse stays \(O(N)\) by the resolvent identity and the preceding full AP estimate. The ordinary marked rows change by \(O_x(N^2\varepsilon_N)\); the centered derivatives take a fixed difference of such bounds. The mixing reader changes by \(O_x(N\varepsilon_N)\): the center's electric row has norm \(O_x(N^{-1})\), its clover error is \(O(\varepsilon_N)\), and the two complete color-spin source rows use \(N^{-3/2}\) per slice site (the usual translation-summed normalization). These bounds are smaller with the chosen \(c\) than the strict scales \(N^{-1}, N^{-2}\) in the participating factors. Each ball has positive Haar and positive Wilson-Pfaffian weight at the unchanged \(\beta_N\). Integrate each original row over the same ball, then multiply **independent** integrated rows to form the restricted numerator. Uniform row bounds imply it retains the stated strict sign; replacing its positive restricted-vacuum divisor by \(Z_N\) changes only a common positive square. This is stronger than describing a fieldwise product, but neither ball controls the unrestricted integral. Both numerator signs on open domains of the prescribed fixed negative face preclude a proof by universal fieldwise sign or positive Pfaffian sign alone.

## 4. A remaining one-sided fixed-face estimate on the exact active cofactor

Use [the pinned fixed-negative-mass regular Pfaffian and reduced active cofactor](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/regular_reference_ward_moments.md), equations (3)–(5). Split each of \(\overline{\tau},\overline{d}\), normalized by its \(Z_*\), into \(U_r+U_a\): the regular \(p A_*^{-1}\) and active reduced polynomial cofactor terms, with full signs and phase. Its proof separately gives
\[
 \|U_r\|_\infty\le A=C_xe^{-\alpha_x(t-1)},\qquad
 \|U_a\|_\infty\le B=C'_x\beta^{-2}
\]
on the true original fixed negative mass and clocks. Constants absorb the finite sum in \(d=s+2\tau\); equivalently \(d=(Dc_2,Dc_1)\). All rows retain both arcs, \(Z_*\) is the same positive reference normalization in each history and there is no fieldwise vacuum division. The only trial numerator needed for a sufficient sign test is then
\[
 \det(\overline{\tau}_a,\overline{d}_a)<-(4AB+2A^2),
\]
because the two crossed determinants are bounded by \(2AB\) each and the regular–regular by \(2A^2\). Multiplication by \(Z_*^2>0\) gives the original undivided sign, without a signed-to-absolute ratio lower estimate. Conversely an inverse-polynomial negative margin in this same normalization would force a negative active-only determinant for large \(N\). This concrete signed two-row estimate, not the size of the active set or the magnitude of its Pfaffian, is unpaid. The cap-face determinant guard at a candidate root and admissibility of the actual all-depth trajectory remain independent.

## Optional strengthened fixed-face control: equal bare gauge action

The two homogeneous centers above can be chosen to have *exactly the same original Wilson gauge action* at each sufficiently large \(N\), while keeping their opposite signed numerators. This equality is an action-only obstruction; no equality of the Pfaffians, Haar neighborhoods, or averaged signs is asserted.

For constant mutually orthogonal quaternion axes, the plaquette deficit in plane \(ij\) is exactly \(2\sin^2\theta_i\sin^2\theta_j=a_i a_j/2\). Here axes 0 and 3 are the **same** color axis and commute, while each is orthogonal to axes 1 and 2. Hence the correct action per four-volume is
\[
 {\cal A}(s;N,q,r)=\frac12\{p+s(a_0+a_3)\},\qquad s=a_1+a_2,\quad p=a_1a_2 .
\]
There is no \(a_0a_3\) term. For arbitrary \(a_1,a_2\), expanding the same exact spatial pole equation gives
\[
 p_{\rm sp}=(4-3x)p-2x(1-x)s-x^3 .
\]
Thus on the pole locus \(p(s)=[2x(1-x)s+x^3]/(4-3x)\), strictly increasing in \(s\). At the chosen anisotropic solution \(s_0=2a\), the two roots \(a_1,a_2\) of \(t^2-st+p(s)=0\) are distinct and remain positive and in the same \(M_i\)-sign domain on a fixed open interval about \(s_0\). The resulting \(k_x(s)\) is smooth and bounded away from zero there. Put \(d_0=r/(k_x(s)N)\), \(d_3=q/(k_x(s)N)\) as before. Then \(a_j=1-\sqrt{1-d_j^2}\) for \(j=0,3\), and \(s(a_0+a_3)=O_x(N^{-2})\), with the same bound on its first \(s\) derivative on any smaller compact interval. The target exact action density \(p(s_0)/2\) is therefore achieved uniquely nearby for both \(q\) choices (intermediate value theorem and nonzero \(p'(s)/2\)), at \(s_N=s_0+O_x(N^{-2})\). The bounds and soft Schur limits used above are uniform in this interval, and the limiting \(M_i,L,B_*,k_x\) are unchanged since \(s_N\to s_0\). Thus the strict sign conclusions persist. It is the signed source integration, not a comparison of the bare gauge actions of these two types of histories, that remains essential.


## Reproduction

Run `python -I -B verify_fixed_negative_face.py` for exact Fraction brackets, or add `--numerical` for full AP Laurent-symbol residue comparisons at three admitted periods. Both modes were executed using Python and (only for the latter) NumPy 2.3.5. For the largest period the scaled positive/negative numerators were +0.002130671 and -0.001501219. No certified numerical Haar integral, Lean build, or score claim.