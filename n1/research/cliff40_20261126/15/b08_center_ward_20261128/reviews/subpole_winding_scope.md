# Resolvent and spin-seam estimates throughout the strict subpole interval

Independent scope review for Issue 149. Take $\beta=4\log N/K$, $K>0$, and an equal-cube tiling of side $\sqrt\beta\le L\le2\sqrt\beta$ with $N/L$ even. Let $b_{\rm pole}$ be the [one-loop coefficient in stiffness units][pole]. Fix $b<b_1<b_{\rm pole}$ and choose the finite $\lambda>0$ for which the constrained Maxwell coefficient exceeds $b_1$. Let $P$ project onto sites of cubes marked in the [signed chessboard proof][chess]. Its mass correction is $H=hP$, $h=(c_1/\beta)/(1+\lambda c_1/\beta)$ with $c_1/4>b_1$. Throughout $-b/\beta\le m\le0$. The marks depend on internal links alone. Scalar unitary phases on each cube are removable by a site gauge transformation, including in its retained interior Dirac rows. The marks are therefore common to all unitary spin twists.

**A weighted inverse on each field.** For the chosen unitary twist write $D_0$ for the massless operator and $W=\operatorname{Re}D_0$ for its Wilson half-Laplacian. Give each bond a real logarithmic tilt with increments $|h_{x\mu}|\le\alpha v_\mu$, $\sum_\mu v_\mu^2=1$. Denote the tilted $D_m+H$ by $B$, and set $Q=W+\beta^{-1}I$. The [bond midpoint identity](euclidean_winding_scope.md) gives
$$
\operatorname{Re}B\ge e^{-\alpha}W+H+[m-(e^\alpha-1)]I .
$$
For $\alpha=c/\beta$, $0<c<b_1-b$, finite hopping range and the operator bounds on the shifts give $\|B-D_0\|\le C/\beta$ uniformly in the field and unitary phases. For $0<\varepsilon<1$, the squared-norm inequality then gives
$$
\lambda B^\dagger B\ge(1-\varepsilon)\lambda D_0^\dagger D_0-C_{\lambda,\varepsilon}\beta^{-2}I .
$$
Choose $\varepsilon$ so $(1-\varepsilon)b_1>b+c$, and then $0<\theta<\varepsilon/2$. For large $N$, $e^{-\alpha}\ge1-\varepsilon+\theta$. Omitting crossing bonds and noninterior Dirac rows gives $W+\lambda D_0^\dagger D_0\ge (b_1/\beta)(I-P)$, including after any unitary spin twist. The scalar $h$ on $P$ strictly exceeds $b_1/\beta$ eventually. Consequently
$$
\operatorname{Re}B+\lambda B^\dagger B\ge\theta W+\eta I/\beta
  \ge \min(\theta,\eta)Q
$$
with a fixed $\eta>0$. Writing $R=I+\lambda B$, the midpoint bound gives $\operatorname{Re}R\ge(1-C/\beta)I$. Each projector term of $D_0$ is a covariant first difference, so $\|D_0\psi\|\le C\|W^{1/2}\psi\|$ by Cauchy–Schwarz over eight terms. Since $Q$ has bounded norm, $\|B\psi\|\le C\|Q^{1/2}\psi\|$ and $R^\dagger Q R\le C'Q$. Thus
$$
\operatorname{Re}(BR^{-1})
 =R^{-\dagger}(\operatorname{Re}B+\lambda B^\dagger B)R^{-1}\ge c'Q,\qquad
B^{-1}=(BR^{-1})^{-1}-\lambda I,\qquad
\|Q^{1/2}B^{-1}Q^{1/2}\|\le (c')^{-1}+\lambda\|Q\|.
$$
This also proves ordinary invertibility. The covariant heat estimate for $Q^{-1}$ on a single coordinate has a constant independent of $\beta$. The same is true of each internal row in the determinant expansion. No small-mass assumption on an individual unmodified field was used.

**The joint marked moment.** Use the original all-antiperiodic reference for the chessboard estimate. In its notation the positive lifted density includes the factor $(1+\lambda c_1/\beta)^{6v}$ multiplying $\operatorname{Pf}(C(D_m+H))$, where $v$ is the total number of marked sites. If a set $S$ of boxes is forced to be marked, use precisely $Y_1$ in every box of $S$ and $1+Y_1-Y_0$ elsewhere. Expanding and applying its (4) to every resulting product gives
$$
\frac{Z_{\rm lift,A}(\text{all boxes in }S\text{ marked})}{Z_{m,\rm A}}
\le q^{|S|}(1+2q)^{M-|S|},\qquad q=e^{-c'L^4},\quad M=V/L^4.
$$
Positivity now allows the indicator expansion of $e^{Cv/\beta}$. The integral of this factor under the lift in the same signed units is at most
$$
\left[1+2q+q(e^{CL^4/\beta}-1)\right]^M=1+o(1).
$$
This holds whenever $V$ is polynomial in $N$ and the requisite joint chessboard estimate holds. Pointwise lifted seam comparison and the same exceptional bound transfer the moment to the physical thermal seam and its signed normalization. Dropping the lift's scalar factor only decreases the positive integral.

**Winding restoration.** For unitary fugacities the auxiliary $B$ is $\gamma_5$-Hermitian, so its determinant is real. Invertibility just proved and positivity at a real reference seam imply positivity throughout the connected unitary twist torus. This establishes zero winding for its logarithm without requiring $\operatorname{Re}B>0$. With real log moduli distributed on the bonds, the preceding coercivity applies throughout the Euclidean log-radius ball of radius $N\alpha$. The inverse between two $Q^{1/2}$ factors is uniformly bounded there, and the plain inverse has norm at most $C\beta$. These are precisely the two inputs for the [Laurent and Majorana divisions](euclidean_winding_scope.md): the logarithmic derivative has a polynomial bound, and every inserted defect coordinate costs a constant. Use the polynomial $D_{m,w}+(1-z)H$ in $z$. Summing the defect coordinates on every fixed $z$ disk therefore costs $e^{Chv}$. The marked moment just established integrates this cost, including at physical Pfaffian zeros.

For localized rows separated by $r$ in the chosen seam cell, and parity $A$ of the four winding numbers, set $d_A(r)=\min_{k\equiv A\pmod2}|Nk+r|_2$. Every fixed $0<c'<b_{\rm pole}-b$ is available after choosing $b_1,c$ and the inner Laurent radius. The absolute physical marked parity coefficient, divided by the actual thermal signed partition, is bounded by $C_{c'}\exp[-c'd_A(r)/\beta]$. The vacuum case uses $r=0$. If $d_A(r)/N\to t$, the upper rate at speed $N/\beta$ is $-(b_{\rm pole}-b)t$. This coefficient bounds decay from above in the strict mass interval. Saturation by a physical state remains open.

**Rectangular input for the thermal energy splitting.** The [pinned signed estimate][chess] is stated on cubes. A direct slab comparison supplies its missing fully disseminated estimate on $N^3\times n$ with $n=N^6$, keeping the same compatible spatial side. Write $J=n/N$ and $V=N^3 n$. Cut after each $N$ time slices and reconnect the outgoing temporal bonds of each slab to its own initial slice, using an antiperiodic seam on every resulting cube. Haar variables remain indexed by their original sites and directions. All tests inside the $L^4$ boxes are unchanged since $L\mid N$. At most $CJN^3=CV/N$ temporal plaquettes change, each by a bounded action before multiplying by $\beta$. The Wilson density therefore costs at most $\exp(C\beta V/N)$ relative to the product cubic density.

For the full dissemination of $Y_0$ or $Y_1$, every mesobox is marked. In the cubic slab the marked lift equals $(1+\lambda c_1/\beta)^{6N^4}\operatorname{Pf}(C(D_m+h))$. Its integral restricted to all marks is at most $Z_{m,\rm A}(N)e^{-cN^4}$, by choosing $Y_1$ in every box of (4). For unshifted $m$, (3) bounds every $2k$-coordinate complementary minor by $(C\beta)^k$ times this lifted density. For the shifted disseminated type $m+h$, $\operatorname{Re}(D_m+h)\ge(m+h)I\ge c/\beta$ on the entire slab. Its same estimate follows by the inverse Pfaffian bound, retaining the type's scalar prefactor on that slab.

Undoing the fermionic seam reconnections changes only $CV/N$ bounded-coefficient elementary Grassmann bilinears. Expand their exponential as the product of one plus each bilinear. A term selects at most $CV/N$ such factors. In every slab its inserted rows form a coordinate complementary minor, with odd degree giving zero. Across all slabs the sum of the half-degrees equals the number of selected bilinears. Thus summing every term costs at most $(1+C\beta)^{CV/N}$ times the product of cubic lifted densities on the all-marks event. This includes the original antiperiodic sign at the final join and the signs from the auxiliary cubic seams. Combining the gauge and Grassmann bounds gives a fully disseminated absolute numerator at most
$$
[Z_{m,\rm A}(N)]^J\exp[-cV+C(\beta+\log(1+\beta))V/N].
$$
At fixed spatial size and spatial antiperiodic signs, let $T$ be the positive transfer whose $k$th trace power is the all-antiperiodic partition at time length $k$. Time-extensive scalar conventions cancel in the following ratio. The [one-step trace and singlet test](signed_winding_scope.md) gives $\log(\operatorname{Tr}T/\|T\|)\le C(1+\beta)N^3$ also with these spatial signs: the off-diagonal spin shifts retain their norms and adjoints, and the constant gauge wavefunction times the even Fock vacuum remains gauge invariant. Since $\operatorname{Tr}T^N\le\|T\|^{N-1}\operatorname{Tr}T$ and $\operatorname{Tr}T^n\ge\|T\|^n$,
$$
\frac{[Z_{m,\rm A}(N)]^J}{Z_{m,\rm A}(n)}
\le \exp[C(1+\beta)V/N] .
$$
The fully disseminated types therefore cost $e^{-c''V}$ in the original rectangular all-antiperiodic signed units. Apply the [four-axis reflection inequality for independent local types][reflect] on the rectangle, since all four cell counts are even. This gives (4), the joint marked moment, and the $o(1)$ exceptional fraction there. To pass from all-antiperiodic signs to the physical three spatial signs, apply the one-axis holomorphic-log comparison to each spatial axis in turn. The derivative bound is $CV\beta/N$ and the $N$-length winding beats this polynomial. Hence the positive lifted densities have fieldwise ratio $1+o(1)$. On the unmarked event they agree with the respective physical vacua, and on the marked union the deterministic (3) bounds the absolute physical vacuum. This gives the physical thermal signed normalization on the elongated rectangle.

Finally keep the spatial signs fixed and vary only the temporal fugacity. The [two-seam minimum-modulus division](../physical_period/signed_winding.md) then pays the full $n$ for the odd vacuum term. Thus $p_-(n)\le C_{c'}e^{-c'n/\beta}$ for the physical odd transfer trace fraction. Denote the tops of the two physical fermion-parity sectors by $\Lambda_\pm$. The same one-step trace estimate and $\Lambda_-^n\le p_-(n)\|T\|^{n-1}\operatorname{Tr}T$ imply eventually $\|T\|=\Lambda_+$ and
$$
\liminf_N \beta\log(\Lambda_+/\Lambda_-)\ge b_{\rm pole}-b
$$
on the compatible spatial cutoffs, uniformly in $-b/\beta\le m\le0$. The equality case $b=b_{\rm pole}$ remains open.

For the slab reconnection I independently expanded 15 twelve-coordinate skew systems into three four-coordinate blocks, each system with a singular unmodified slab. All 1,125 disjoint boundary-bilinear terms gave the product of complementary slab Pfaffians with the Grassmann permutation sign, and their sums reproduced the full reconnected Pfaffians.

**Ground energies at all eight spatial spin structures.** The slab gluing price per site above depends on $N,\beta$ and the fixed strict mass margin, uniformly in the number of cubic slabs. Hence its rectangular chessboard proof gives $q\le e^{-c_{\rm box}L^4}$ for any thermal length $n$ that is a multiple of the compatible $N$, with one $c_{\rm box}>0$. Take $0<k<c_{\rm box}$ and
$$
n=N\left\lceil e^{k\beta^2}/N\right\rceil .
$$
Since $\log N=K\beta/4$, $\log n=k\beta^2+o(1)$ and $L^4\in[\beta^2,16\beta^2]$. Thus $M q e^{ChL^4}\le\exp[-(c_{\rm box}-k)\beta^2+O(\beta)]$ for any fixed $C$. The lifted moment and marked-set remainder above still apply. On changing one real spatial seam, the one-axis log determinant bound for the lifted vacuum has prefactor $C\beta N^2 n$ and damping $\exp[-cN/\beta]$ for a fixed $c>0$ in the strict margin. Its logarithmic prefactor is $O(\beta^2)=o(N/\beta)$. Hence all lifted real seams differ by a fieldwise factor $1+o(1)$. Outside the marked union the original and lifted Pfaffians agree, and (3) of the pinned theorem bounds the absolute original coefficient by the positive lift everywhere. Consequently all eight physical thermal traces obey $|\log(Z_s(n)/Z_{s'}(n))|=o(1)$ uniformly in $-b/\beta\le m\le0$.

Let $E_s=-\log\|T_s\|$ be the fine-lattice ground energy at spatial spin structure $s$, using the common transfer normalization. At each $s$ the positive compact transfer obeys $1\le\operatorname{Tr}T_s^n/\|T_s\|^n\le\operatorname{Tr}T_s/\|T_s\|$. The logarithm of the last ratio is at most $C(1+\beta)N^3$, uniformly in $s$. Therefore, for every $0<\kappa<k$ and sufficiently large compatible $N$,
$$
\max_{s,s'}|E_s-E_{s'}|
\le\frac{o(1)+C(1+\beta)N^3}{n}\le e^{-\kappa\beta^2}.
$$
This conclusion also holds for the even ground energy at each $s$, since the temporal parity estimate at $n=N^6$ works with any fixed spatial signs and places the overall ground in even parity.

At fixed $m>0$ there is a shorter fieldwise calculation. In the [one-axis hopping series](positive_endpoint_parity.md) use the spatial axis of length $N$ whose seam changes. The transverse volume is $nN^2$, and the complementary-spin shift norm is one at either seam. Set $q_m=(1+m)^{-1}$. All traces of hopping order $j<N$ are unchanged. Taking half the log determinant and bounding the remaining dimension-$12nN^3$ traces gives a one-seam log Pfaffian difference bounded by $12nN^3\sum_{j\ge N}q_m^j/j\le12nN^2q_m^N/(1-q_m)$. Both Pfaffians are positive on every gauge field. Integrate the two-sided bound and take $n\to\infty$ at fixed $N$ to obtain
$$
|E_s-E_{s'}|\le\frac{12\,d(s,s')\,N^2}{1-q_m}\,q_m^N ,
$$
where $d(s,s')$ counts the spatial signs that differ. This estimate uses no mesoscopic tiling and has upper logarithmic rate $-\log(1+m)$ per spatial period.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.

[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_dirac_maxwell_edge.md
[chess]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[reflect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md
