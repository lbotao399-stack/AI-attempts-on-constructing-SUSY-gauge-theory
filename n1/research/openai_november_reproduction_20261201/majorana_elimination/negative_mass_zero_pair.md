# A regular Wilson Pfaffian zero at each negative mass in the B08 cap

Wilson–Majorana B08/C14, [Issue 107][issue], branch input [e9c6e12][input]. Li Botao, human operator. The coordinating OpenAI Codex author proposed using the two-axis homogeneous family. Stage 45 previously constructed this same base and mass retuning, a helical splitting away from finitely many exceptional masses, and projected Ward overlaps. The OpenAI Codex scope researcher derived the full-cap isolation, two-layer splitting and independent-history projection proof below. [Stage 45 helical crossing, §§1–5][helical]

Let $N=3t\ge36$, $-1/5\le m<0$, and use the original periodic spatial and antiperiodic temporal spin structure. At this specified mass there is a regular gauge zero of $\operatorname{Pf}(CD_W(m))$ of complex kernel dimension two. On suitable such zeros the full-origin vacuum-divided two-history Ward denominator and numerator each have a simple pole with the other history in a positive-Pfaffian open set. Either sign of the Pfaffian at the first history gives infinite second absolute moment under the absolute physical measure, at every fixed $\beta>0$. Each observable also has a pair of independently regular zeros with absolute tail at least $c\log L/L^2$ above threshold $L$ in each of the four prescribed Pfaffian-sign quadrants. The examples for the two observables can differ. The low-action construction below includes both the original cap and the running mass $m=-3/(25\log N)$. [Wilson convention][wilson] · [Physical centered projections][rc] · [Earlier BPST crossing and projected pole][bpst]

## Homogeneous links and isolation

Write $d=-m$. Take the constant adjoint spatial links $R_x(\theta),R_y(\theta),I$ and temporal link $R_z(\phi)$, where $R_j$ is the right-handed rotation on the three original colors around the indicated Cartesian axis. Take $1-\cos\theta=d$, $0<\theta<\pi$, and, initially for $0<d\le1/2592$, the least positive antiperiodic momentum $\phi=(2j+1)\pi/N$ greater than or equal to $8\sqrt d$. Then $0<\phi<8\sqrt d+2\pi/N<\pi/6$. The lift of each rotation is $U_j(\alpha)=\exp(-i\alpha\sigma_j/2)$, using the source Pauli matrices. A plaquette between orthogonal axes costs $2\sin^2(\alpha/2)\sin^2(\alpha'/2)$ in $1-\operatorname{tr}_{\mathbf2}U_p/2$. With the original Wilson weight $\exp[-S_W/g^2]=\exp[-\beta S_W/4]$ and $\beta=4/g^2$, summing the three nonflat planes gives
$$
 \frac{S_W}{4}=N^4\left[\frac{d^2}{2}+2d\sin^2(\phi/2)\right].               \tag{1}
$$

For $0<d\le1/25$ the transfer reviewer found a second low-action choice. Take the least $\phi=(6j+3)\pi/N\ge5\sqrt d$. Then $\phi<5\sqrt d+6\pi/N\le1+\pi/6<\pi/2$. Substituting $\sin(\phi/2)\le\phi/2$ in (1) bounds $S_W/4$ by
$$
 N^4[13d^2+30\pi d^{3/2}/N+18\pi^2d/N^2].
$$
This applies to $d=3/(25\log N)$ since $N\ge36$. On the rest of $0<d\le1/5$ take the least $\phi=(6j+3)\pi/N\ge2\pi/3$, giving $2\pi/3\le\phi<5\pi/6$. Formula (1) still holds for this choice.

The real part of $D_W$ is the Wilson Laplacian $W$ plus $m$. At momenta $p_1,p_2,p_3$ (periodic) and $p_0$ (antiperiodic) put $w=2-\cos p_1-\cos p_2$, $a=1-d$, $g=1-\cos p_0$ and $h=\min_{\pm}(1-\cos(p_0\pm\phi))$. In the $xy$ color plane the two spatial diagonal entries of $W-d$ are $1-\cos p_1+a(1-\cos p_2)$ and $a(1-\cos p_1)+1-\cos p_2$, before adding the positive third-direction block $1-\cos p_3$ and the temporal block with eigenvalues $1-\cos(p_0\pm\phi)$. On the $z$ axis the diagonal is $d+aw+g+1-\cos p_3$. The squared off-diagonal block norm is
$$
 \sin^2\theta(\sin^2p_1+\sin^2p_2)\le 4dw.
$$
The sum-of-cosines identity and $1-\cos x\ge 2x^2/\pi^2$ on $|x|\le\pi$ give
$$
 g+h\ge 2-2\cos(\phi/2)\ge\phi^2/\pi^2>4d/a .
$$
The last strict bound uses the first, narrow-cap choice. On the running range $\phi/4<\pi/8$, the bound $\sin x\ge x-x^3/6\ge9x/10$ gives $g+h\ge4\sin^2(\phi/4)\ge81\phi^2/400\ge81d/16>4d/a$. For $2\pi/3\le\phi<5\pi/6$ one instead has $g+h\ge1\ge4d/a$. For $w>0$ the product of the two diagonal lower bounds $(aw+h)(d+aw+g)$ exceeds $4dw$ by expansion. The Schur complement gives strict positivity. For $w=0$, the cross block vanishes. A null vector must have $p_3=0$, $p_0=\pm\phi$ and color $e_x\pm i e_y$, respectively. The temporal shift is the identity on its section $e^{\pm i\phi l}(e_x\pm i e_y)$ at time $l$, including the antiperiodic seam. The spatial Dirac part maps this section into $\sin\theta\, e_z(\pm i\gamma_1-\gamma_2)$ times its scalar phase. The spin kernel has dimension two in each charge, being one eigenspace of $i\gamma_1\gamma_2$. This proves exact nullity four before splitting.

## One skew pair and its normal coordinate

Replace the spatial-3 links at times 0 and 1 by $R_z(\eta)$ and $R_z(-\eta)$, respectively. Allow $\theta$ to vary at fixed $m$ and put $\delta=m+1-\cos\theta$, $u=1+\delta$. On spatially constant fields of color $e_x-i e_y$, restrict to $\gamma_2v=-i\gamma_1v$. Both $\gamma_0,\gamma_3$ preserve these two spins. The spatial $x,y$ Dirac terms vanish there for every $\theta$. After extracting $e^{-i\phi l}$ the remaining time spinor is periodic. This subspace and its charge conjugate reduce $D_W$, since they are invariant under $D_W$ and $\gamma_5$, and $D_W^\dagger=\gamma_5D_W\gamma_5$. Their orthogonal complement stays invertible under sufficiently small changes by the preceding finite-dimensional isolation.

In an orthonormal basis on the chosen two spins take $\gamma_0=\operatorname{diag}(1,-1)$ and $i\gamma_3=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. For a spatial-3 angle $\alpha$ the local Wilson equation is
$$
 [(u+1-\cos\alpha)I+i\gamma_3\sin\alpha]v(l)
       =P_-v(l+1)+P_+v(l-1),\qquad P_\pm=(1\pm\gamma_0)/2 .
$$
It sends the pair consisting of the upper component at $l-1$ and lower component at $l$ to the pair at $l,l+1$. For $\alpha=\eta$ its matrix has entries $A,B,C$ as follows:
$$
 \begin{pmatrix}A&B\\ B&C\end{pmatrix},\quad
 a=u+1-\cos\eta,\quad A=1/a,\quad B=-\sin\eta/a,\quad
 C=(a^2+\sin^2\eta)/a,\qquad AC-B^2=1 .
$$
The next step negates $B$, and the other $N-2$ steps are $\operatorname{diag}(1/u,u)$. With $X=A^2-B^2$, $Y=C^2-B^2$, $q=B(A-C)$ and $z=u^{N-2}$, the period matrix is
$$
 M=\begin{pmatrix}X/z&q/z\\-qz&Yz\end{pmatrix},\qquad
 XY+q^2=1,\qquad
 \det(I-M)=\frac{q^2-(Yz-1)^2}{Yz}.
$$
Both real analytic equations $Yz=1\pm q$ have $\partial_\delta(Yz-1\mp q)=N$ at $(0,0)$, where $Yz=u^N$ at $\eta=0$. At $\delta=0$, $a=1+\eta^2/2+O(\eta^4)$, $C=1+3\eta^2/2+O(\eta^4)$ and $B=-\eta+O(\eta^3)$, so the coefficient of $\eta^2$ in $Yz$ is 2. Thus on either branch
$$
 \delta(0)=\delta'(0)=0,\quad \delta''(0)=-4/N,\quad
 \lim_{\eta\to0}q/\eta^3=2(1-2/N).
$$
For every sufficiently small nonzero $\eta$ the other factor of the determinant is nonzero, and the chosen factor has nonzero $\delta$ derivative. The period kernel is precisely the line through $(1,\pm z)$. The determinant of the charge-restricted $D_W$ has the same zero order as $\det(I-M)$: solving the pivot equations uses only the nonzero local diagonals $u,a$ and reduces periodicity to $I-M$ by invertible elimination. In the conjugate charge there is exactly one other zero. The complementary determinant is nonzero. Since the squared Pfaffian is a nonzero constant times $\det D_W$, the oriented vacuum $p$ has a simple gauge zero as $\theta$ varies, with $\partial_\theta\delta=\sin\theta\ne0$. Here $1-\cos\theta=d+\delta(\eta)$ stays positive by first fixing $N,d$. This construction supplies a real normal coordinate to the zero at fixed bare mass.

Throughout any prescribed time slices the two-spin section after phase extraction tends in direction to $(1,\pm1)$ as $\eta\to0$. This follows from the displayed initial vector and the finitely many step matrices tending to the identity. In the convention $\gamma_5=\gamma_0\gamma_1\gamma_2\gamma_3$, its restriction is $-\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ in this charge. The two limiting spinors have definite nonzero chirality, while their expectation of $\gamma_5\gamma_0$ is zero. The opposite overall convention for $\gamma_5$ changes both of these matrix elements by the same sign.

## Full physical orbit and two-history residues

Set the spatial-3 links at one further time $l$ to $R_z(\varepsilon)$ and retune $\theta$ by the nonzero normal derivative just proved. Take $l=t$ for the denominator and $l=t+1$ for the numerator. For fixed $N,m,\eta$, the splitting and its two reducing spin-color subspaces survive all sufficiently small $\varepsilon$. Choose $\varepsilon\ne0$ after fixing small $\eta$.

Use the complete RC clover probe, spatial probe average and sink sum, with the common time origin averaged over the physical thermal shifts. The original rows are the mass $c$, centered mixing current $\tau$ and centered supercurrent $s$ with identity and $\gamma_0$ projections. In RC, $T_0=\gamma_0\chi^E$ and $S_0=\gamma_0(\chi^B-\chi^E)$. The centered difference at $t$ is half the value at $t+1$ minus half the value at $t-1$. [Definitions and seam convention][rc]

Choose one elementary magnetic face in the $(1,3)$ plane at each of the times 0 and $l$. Give each of their eight boundary links an independent fundamental center sign. These changes preserve every adjoint matrix, its eigenvectors and the normal derivative exactly. Each clover leaf is multiplied by the product of its four boundary signs. Take the coefficient of the product of all eight signs in a projected residue, equivalently its mean against that product over the $2^8$ sign choices. A term in this coefficient must use every one of the eight edges with odd multiplicity. Its two clovers have four edges each, so their edge sets must be exactly the two disjoint chosen squares. The two squares are separated in time, and each is the unique unit square with its given four edges. For a common shifted origin the forward ordering is unique: the reverse separation $N-l$ is outside $\{t-1,t,t+1\}$. Magnetic squares lie on a single time slice. Thus at $l=t$ the coefficient selects only $c$, and at $l=t+1$ it selects only the magnetic contribution $\gamma_0\chi^B/2$ to $s$. All terms from the electric mixing current vanish in either coefficient. Spatial averaging gives all four based corners of each square with the original positive counting factors.

For $A=U_x(\theta)$, $B=U_z(\alpha)$ and $P=ABA^{-1}B^{-1}$, write $\mathbf v(H)$ for the coefficient of $-i\boldsymbol\sigma$ in the fundamental quaternion $H$. The four oriented corners have imaginary-vector sum
$$
 \mathbf v(P+A^{-1}PA+B^{-1}PB+(AB)^{-1}P(AB))
       =-2\sin\theta\sin\alpha\,e_y .                         \tag{2}
$$
Indeed the four products are the four cyclic shifts of $ABA^{-1}B^{-1}$. Write $A=c_x-i s_x\sigma_x$, $B=c_z-i s_z\sigma_z$ with half-angle cosine and sine for each axis. In the cyclic sum the terms odd in only one axis cancel in inverse pairs. The imaginary part from one factor on each axis is $-8c_xs_xc_zs_z\,e_y$; terms with all four Pauli matrices are real. This yields (2). The clover normalization in RC multiplies each corner by the same nonzero real factor. Both color contractions with $e_x-i e_y$ are therefore nonzero imaginary numbers; the conjugated source times the sink is real and nonzero.

For a normalized frame $E$ of the crossing Kramers pair and its vanishing eigenvalue $\lambda$ of $\gamma_5D_W$, the pole term in $D_W^{-1}$ is $EE^\dagger\gamma_5/\lambda$. The factor $p/\lambda$ has a nonzero real limit. The source blade $\Gamma=\gamma_1\gamma_3$ contributes $C^{-1}\Gamma^TC=-\Gamma$. Cycling the spin trace of the marked inverse gives the charge-sector matrix element of $\gamma_5(-\Gamma)R\Gamma$ between the source and sink spinors, with $R=1,\gamma_0$ for the two projections. The other charge gives its complex conjugate by the Wilson quaternionic symmetry, so that the trace is twice the real part. For the selected magnetic mass row these matrices reduce to $\gamma_5,\gamma_5\gamma_0$ since $\Gamma$ commutes with $\gamma_0$ and $\Gamma^2=-1$. The selected supercurrent multiplies the sink by $\gamma_0/2$ and interchanges the two traces. [Original pole-trace calculation][bpst]

Divide these two coefficient components by the same nonzero product of the two corner color amplitudes, common spatial and orbit weights, normalized spinor size and complementary factor. As $\varepsilon\to0$ and then $\eta\to0$ the first normalized mass component is the expectation of $\gamma_5$ on the limiting unit spinor times $2\cos(\phi l)$, and the other tends to zero. For the supercurrent the second component has this nonzero limit with the centered factor $1/2$ and the first tends to zero. Indeed the physical spinor contributes the phase $e^{-i\phi l}$, and the real limiting chirality gives the cosine. For $l=t$ this cosine is $\cos((2j+1)\pi/3)\in\{1/2,-1\}$. For $l=t+1$ the extra phase lies strictly between zero and $\pi/6$, so none of the three possible angles gives a zero cosine on the narrow cap. For the two wider-range choices, $\phi t=(2j+1)\pi$, and the two cosines are $-1,-\cos\phi$, both nonzero on the indicated open sides of $\pi/2$. Hence the selected mass coefficient can be arbitrarily close in direction to $(1,0)$, and the selected supercurrent coefficient to $(0,1)$.

For the second history choose the positive-Pfaffian [Cartan pulse][pulse] at the same mass. Its two full-time mixing components are nonzero for all sufficiently small positive pulse weight $b$. In the pulse notation the two components are proportional to $-y(C_{t+1}-bC_{t-1})$ and $2(a-c)(J_{t+1}-bJ_{t-1})$, with $a-c,y,C_{t+1},J_{t+1}>0$. Now form the genuine undivided symmetrized two-history kernels, with the two origins averaged independently. Their ordered factors are $p(U)p(V)[c_1(U)\tau_2(V)-c_2(U)\tau_1(V)]$ and $p(U)p(V)[s_2(U)\tau_1(V)-s_1(U)\tau_2(V)]$. In the reversed order the eight-sign coefficient vanishes because it selects $\tau(U)$. In the forward order each of the two corresponding coefficients is nonzero by the projected directions above. Therefore for each kernel at least one assignment of the eight signs gives a nonzero original cofactor at this regular zero of $p(U)$. The construction keeps all other clover leaves in the physical observable. [Two-history definitions][orbit] · [Cartan pulse and its positive neighborhood][positive]

Given any $\rho>0$, the first history can be chosen with $S_W/4$ at most the right side of (1) plus $96+\rho$. The infinitesimal changes before the center choice change the finite action continuously. Each flipped four-dimensional link can change at most six unit plaquette prices by at most two. At fixed $N,m$, regularity gives smooth local coordinates with $p(U)$ as one coordinate; the second history can vary in an open box around the pulse. On smaller boxes the undivided cofactor stays bounded away from zero, $p(V)$ stays strictly positive, and the Wilson weights and Haar Jacobians have positive lower bounds. Dividing by $p(U)p(V)$ and integrating $|p(U)p(V)|$ on $0<\pm p(U)<c/u$ gives a lower tail $c'/u^2$ on either Pfaffian sign for all large $u$. The second absolute moment diverges. The absolute first moment is finite by compactness of the undivided cofactor. The constants depend on $N,m,\beta$. The sign of the full signed integral of either B08 kernel and cutoff-uniform estimates on its ratio remain open.

## A pole in both independent histories

Use the original two-layer splitting in the second history, with its magnetic $(1,3)$ face at time zero. Choose an electric $(0,1)$ face immediately above or below $l=t+1$ and take the eight-link sign coefficient on these two boundaries. For $\tau$ the magnetic face must be at the probe. Of the two time slices met by the electric face, only $l$ is sampled by the centered mixing current. The other slice is $t$ or $t+2$. The physical full-origin projection thus sums the four magnetic corners at zero and the two electric corners on $l$.

For $T=U_z(\phi)$, $S=U_x(\theta)$ and $P=TST^{-1}S^{-1}$, the lower corners give $P+S^{-1}PS$; the upper corners give $T^{-1}PT+S^{-1}T^{-1}PTS$. Their respective quaternion vectors, in the original Cartesian frame, are
$$
 \sin\theta\,(\cos\phi-1,\sin\phi,0),\qquad
 \sin\theta\,(1-\cos\phi,\sin\phi,0).
$$
Indeed $\mathbf v(P)$ has first two components $\tfrac12\sin\theta(\cos\phi-1,\sin\phi)$ and third component $\sin^2(\theta/2)\sin\phi$. Conjugating by $T^{-1}$ negates its first component, and adding its $S^{-1}$ conjugate in either case doubles the horizontal components and cancels the third. The two horizontal vectors are real-linearly independent since $\sin\phi(1-\cos\phi)\ne0$.

Write $\sigma=\pm1$ for the branch $Yz=1+\sigma q$. At time zero its initial transfer vector is $(1,\sigma z)$. After removing the temporal charge phase the actual two spins at zero and at the free slice $l\ge2$ are
$$
 v(0)=(A+\sigma Bz,\sigma z),\qquad
 v(l)=(u^{N-l-1},\sigma u^{l-2}).
$$
The first follows by one forward step, the second by backward free propagation from $(1,\sigma z)$ at the periodic end. Their real overlaps satisfy
$$
 \lim_{\eta\to0} v(0)^\dagger v(l)=2,\qquad
 \lim_{\eta\to0}\frac{v(0)^\dagger\gamma_0v(l)}{\eta}=-\sigma .
$$
Indeed $B'(0)=-1$, while $A'(0)=u'(0)=z'(0)=0$ along the split branch. On the chosen charge $\gamma_1\gamma_2=-i$, so that
$$
 \gamma_5(-\Gamma_{13})\Gamma_{01}=iI,\qquad
 \gamma_5(-\Gamma_{13})\gamma_0\Gamma_{01}=-i\gamma_0,
 \qquad \Gamma_{ij}=\gamma_i\gamma_j .
$$
Since $T_0=\gamma_0\chi^E$, the eight-sign coefficients of $p\tau_2,p\tau_1$ are the two real overlaps above, the second negated, times the same real scalar. That scalar contains the real part of $i e^{-i\phi l}$ times the conjugated magnetic color amplitude and the electric color amplitude in $e_x-i e_y$. The magnetic amplitude is nonzero by (2). The two electric choices span the complex plane over the reals, so one gives a nonzero scalar. Fix that choice and sufficiently small nonzero $\eta$. Both mixing-current coefficients are now nonzero at a regular zero of the second vacuum.

In the first history use the two magnetic faces from the preceding section. Its $p\tau$ coefficient vanishes. Choose its split parameters after fixing the second history, making its projected $pc$ or $ps$ coefficient as close in direction as needed to $(1,0)$ or $(0,1)$, respectively. In each raw symmetrized determinant the coefficient of the product of all sixteen independent signs is then nonzero: the reversed term vanishes, and the forward term pairs the first history's coefficient with the fixed mixing vector. For each determinant some assignment therefore gives an actual nonzero cofactor where both Pfaffians vanish regularly.

Take local independent coordinates $x=p(U)$, $y=p(V)$. In a product box around that assignment the absolute undivided kernel exceeds some $b>0$ and the two Wilson weights times the Haar Jacobians have a positive lower bound. Within any of the four fixed Pfaffian-sign quadrants, restrict $|x|,|y|<a$ inside this box. For threshold $L>b/a^2$ the resulting lower bound is a positive constant times
$$
 \int_0^a\!\int_0^a xy\,\mathbf1_{xy<b/L}\,dy\,dx
 =\frac{b^2}{4L^2}+\frac{b^2}{2L^2}\log\frac{a^2L}{b}.
$$
Thus each divided observable has absolute tail at least $c\log L/L^2$ in every sign quadrant for sufficiently large $L$ at the specified $N,m,\beta$.

The OpenAI Codex transfer reviewer independently confirmed the charge-spin signs, temporal half-clover sums, both nonzero mixing projections and the four-quadrant integral.

The [exact arithmetic replay](check_negative_mass_zero_pair.py) checks the oriented clover and plaquette prices, disjoint rational root brackets, the step product, the magnetic and electric spin-trace bounds and the four sign-character isolations at $N=36,39,45,48$. Run `python3 -I -B check_negative_mass_zero_pair.py` from this directory.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e9c6e12fd8d3069887ba62aba0f765cd4181e318
[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md
[wilson]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[bpst]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b071cc2e88dd213956532cf56c02c0329af61aa9/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_projected_ward_pole.md
[pulse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/pulse_orbit_mass.md
[positive]: ward_gauge_poles.md
[orbit]: conditional_ward_envelope.md

[helical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/021001aae72dc9de5fcd9a51c5bd8e38f4f71303/n1/research/stage45_ordered_physical_ward_20261128/rank_two_helical_ward_overlap.md
