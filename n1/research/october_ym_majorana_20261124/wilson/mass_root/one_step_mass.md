# A signed zero of the full one-step Wilson quadratic action on thermal boxes

Use the normalized 81-path Wilson–Majorana block, all fine compact links and the bare interval $|m|\le1/2592$. Set the first coarse gauge field to the identity connection up to root gauge transformations. Keep the complete coarse and original fermion generators in the effective action. At zero original sources let $K_m$ denote its quadratic matrix, with quadratic term $\chi^T C K_m\chi/2$. This is the coefficient of the logarithm at the origin in fermion variables. With $Q$ the actual forest average and $G=(D_W(m)+Q^\dagger Q)^{-1}$, [complete compact quartic, (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md) gives
$$
 K_m=3I-3Q\,\mathbb E_m G\,Q^\dagger.
$$
The actual compact law in this expectation contains the original Wilson energy, every normalized gauge kernel including its fine denominator, and the positive signed-interval *lifted* Pfaffian. All induced higher fermion coefficients remain in the effective action. Forest gauge makes $Q$ independent of the integration variables. Let $K_m^0$ denote the same quadratic at identity fine links.

## A quadratic and its full bare-mass derivative

There are constants $C_1,C_2$ independent of thermal volume, weak coupling and signed bare mass such that
$$
 \|K_m-K_m^0\|\le C_1g^2,\qquad
 \|\partial_mK_m-\partial_mK_m^0\|\le C_2g^2.                      \tag{1}
$$
At the identity coarse connection, simultaneous adjoint conjugation of every tree-gauge fine link leaves the full scalar law invariant. The unique small stationary point of its lifted action is zero: every one of its three-vectors must be fixed by all adjoint rotations. For the same reason the principal Pauli vectors $u_e$ of the fine links satisfy $\mathbb E_m u_e=0$; their ambiguous antipodes have zero Haar measure. The [actual marginal moment, (8)–(9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md) then gives
$$
 \mathbb E_m|u_e|^2\le C_u g^2,\qquad C_u=122688\pi^2\log B_R .
$$
Here $B_R$ is the common constant in that theorem. Forest links are already identity. A real adjoint rotation through $u_e$ differs from identity by operator norm at most $|u_e|$. After subtracting its skew linear term, the integral Taylor remainder has norm at most $|u_e|^2/2$, also at large principal angles.

Put $\Delta=D_W(U,m)-D_W(I,m)$. The eight spin-projected hops and Cauchy–Schwarz for their sum give, for arbitrary deterministic fine vectors $f$,
$$
 \|\mathbb E_m\Delta\|\le4C_ug^2,qquad
 \max\{\mathbb E_m\|\Delta f\|^2,\mathbb E_m\|\Delta^\dagger f\|^2\}
                       \le64 C_u g^2\|f\|^2 .                      \tag{2}
$$
The periodic permutations and temporal spin signs are isometries. No smallness of the maximum fine fluctuation was used. Let $G_0$ denote the identity-link lift at the same $m$, and $M=2592$ the uniform norm bound for both lifted inverses. The exact identity
$$
 G-G_0=-G_0\Delta G_0+G_0\Delta G\Delta G_0
$$
and Cauchy–Schwarz in the last bilinear matrix element give
$$
 \|\mathbb E_m G-G_0\|\le (4M^2+64M^3)C_ug^2.
$$
It follows that $C_1=3(4M^2+64M^3)C_u$ suffices. Applying $G-G_0=-G\Delta G_0$ and its adjoint version gives mean-square bounds $64M^4 C_ug^2\|f\|^2$ on $(G-G_0)f$ and $(G-G_0)^\dagger f$. Expanding $G^2-G_0^2$ around $G_0$ therefore yields
$$
 \|\mathbb E_m G^2-G_0^2\|\le(8M^3+192M^4)C_u g^2.                \tag{3}
$$

Mass differentiation of the **full normalized law** gives, at each finite cutoff,
$$
 \partial_m K_m=3Q\mathbb E_m(G^2)Q^\dagger
       +\operatorname{Cov}_m(3I-3QGQ^\dagger,\tfrac12\operatorname{Tr}G).
                                                                    \tag{4}
$$
The second term is the connected insertion of the entire mass derivative of the lifted Pfaffian, since $\partial_m\log\operatorname{Pf}(CL)=\operatorname{Tr}G/2$. Bounding the unconnected trace by its norm would incur a volume factor. Use instead the [smooth replica covariance theorem, (13)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md) on the actual law, with exactly the parameters used for (7)–(9) of the compact quartic theorem. For a unit scalar matrix element of a retained $x,y$ block its directional derivative in the whitened link variable $i$ is bounded by
$$
 g A_D B_T e^{-b_0[d(x,i)+d(y,i)]},\qquad
 b_0=\min(\lambda,\eta/2),\quad A_D=192M^2e^{20\lambda}.
$$
For a unit diagonal matrix element of $G(z,z)$ the same bound holds with both endpoints $z$ and $A_G=128 M^2e^{4\lambda}$. Indeed $\partial_e G=-G(\partial_eD_W)G$, the hopping derivative is supported on the two endpoints of $e$ and has norm at most four, and the complete [fine Combes–Thomas bound, (17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md) costs $4M$ on each side. Passing to $g T_N$ times the whitened fluctuation uses the same weighted column sum $B_T$ as for the retained entry. These derivatives hold on every real hybrid configuration.

With the quartic theorem's constants $B,t,\kappa$ define
$$
 C_{DG}=\frac{\sqrt{32B}}{t\sqrt3}A_D A_G B_T^2,qquad
 \gamma=\min(b_0,\kappa/2),\qquad
 S_\gamma=\left(\frac{1+e^{-\gamma}}{1-e^{-\gamma}}\right)^4 .
$$
The replica covariance bound for the pair is $g^2 C_{DG}$ times the sum over $i,j$ of
$$
 e^{-b_0[d(x,i)+d(y,i)]}e^{-\kappa d(i,j)/2}e^{-2b_0 d(z,j)}.
$$
Sum over all fine sites $z$, all output columns $y$, and all $i,j$. The four tree edges $x-i$, $i-y$, $i-j$, $j-z$ cost $S_\gamma^4$; the two link variables have at most four orientations each. The same estimate holds for column sums. The trace in (4) has twelve components and its factor is $1/2$. The block Schur test thus bounds that covariance by $96g^2 C_{DG} S_\gamma^4$. Combining (3) and (4) proves (1) with
$$
 C_2=3(8M^3+192M^4)C_u+96 C_{DG}S_\gamma^4.
$$
The derivative estimate includes the uncontracted mass insertion's fluctuation in the interacting law. It is uniform on the original signed interval even though the **unlifted** pointwise Pfaffian need not be positive.

## Thermal scalar condition and its zero

Write $N_t^c$ for the number of coarse time slices and $q=\pi/N_t^c$. At the trivial coarse connection, embed a spin-color vector as a normalized spatially constant coarse plane wave of temporal angle $q$. At a pure-gauge representative perform parallel transport from a fixed root; identity holonomy makes this path independent. Denote this isometry by $J_q$. Define the scalar of the actual local quadratic action by
$$
 F_g(m,q)=\frac1{12}\operatorname{ReTr}_{12}(J_q^\dagger K_mJ_q).
$$
The color trace removes the root frame. This is a single-background renormalization condition on the actual coarse density, with every fine link integrated. The observable has net even fermion parity and satisfies the antiperiodic temporal spin convention.

The flat value can be evaluated exactly at every temporal angle. On spatially constant fields only the three fine time sites of one cell remain. For $z=e^{iq}$ one temporal spin eigenspace has shift
$$
 T(z)=\begin{pmatrix}0&1&0\\0&0&1\\z&0&0\end{pmatrix},
 \qquad L=(m+1)I-T(z)+\mathbf1\mathbf1^T/3 ,
$$
where $\mathbf1=(1,1,1)^T$. The other temporal spin eigenspace gives the conjugate output; both have the same color multiplicity. The normalized time row is $\mathbf1^T/\sqrt3$. Direct inversion gives
$$
 F_0(m,q)=\operatorname{Re}\{3-\mathbf1^TL^{-1}\mathbf1\}
 =\operatorname{Re}\frac{9[(1+m)^3-z]}
                         {3m^3+12m^2+(17+z)m+9},
$$
and therefore
$$
 F_0(m,0)=\frac{3m}{1+m},\qquad F_0(0,q)=1-\cos q,\qquad
 \partial_m F_0(0,q)=\frac{\cos(2q)+16\cos q+10}{9}.
$$
For $|m|\le1/100$ the numerator before its factor nine and its first two derivatives have moduli at most $3,4,7$; the denominator has modulus at least eight and its derivatives have moduli at most $19,25$. Twice differentiating their quotient bounds $|\partial_m^2 F_0|$ by
$$
 9[7/8+2\cdot4\cdot19/64+3\cdot25/64+6\cdot19^2/512]<90 .
$$
For $N_t^c\ge6$, $q\le\pi/6$, $\cos q\ge3/4$, $\cos2q\ge1/2$. Thus $\partial_m F_0(0,q)\ge5/2$ and $\partial_m F_0(m,q)>2$ for all $|m|\le1/2592$.

Fix $C_2g^2\le1/2$. Choose a sufficiently weak interval and sufficiently large coarse time extent so that $C_1g^2+1-\cos q<1/2592$. Equations (1) and the free formula give $\partial_m F_g>3/2$ throughout the signed interval, with $|F_g(0,q)|\le C_1g^2+1-\cos q$. Its endpoint signs are opposite and its zero is unique, real and simple, with
$$
 |m_*(g,q)|\le\frac23(C_1g^2+1-\cos q).                           \tag{5}
$$
In fact the unsubtracted zero is strictly negative. Put $A=QGQ^\dagger$. Congruence of $\operatorname{Re}L=\operatorname{Re}D_W(m)+Q^\dagger Q$ by $G$ gives
$$
 \operatorname{Re}(I-A)=(I-A)^\dagger(I-A)
                       +QG^\dagger[\operatorname{Re}D_W(m)]GQ^\dagger .
$$
At $m=0$ both terms are nonnegative on every history. At the identity fine connection antiperiodic time makes the fine covariant gradient form strictly positive. Since $GQ^\dagger$ is injective, the right side is positive definite there and stays so on an open neighborhood of positive scalar probability. Consequently $F_g(0,q)>0$ and $m_*<0$. Write $W=GQ^\dagger J_q$ at this root and let $\|\cdot\|_{\rm HS}$ denote the Hilbert–Schmidt norm over all twelve test vectors. Its exact location satisfies
$$
 -m_*=
 \frac{\mathbb E_{m_*}\left[\|(I-A)J_q\|_{\rm HS}^2+
      \tfrac12\sum_\mu\|(T_\mu-I)W\|_{\rm HS}^2\right]}
      {\mathbb E_{m_*}\|W\|_{\rm HS}^2}>0.
$$
Here $T_\mu$ includes the actual fully fluctuating fine covariant shifts and spin seam. The denominator is strictly positive. The same congruence does not determine the sign in a scheme subtracting the finite-temperature free value.

At each finite cutoff the compact integral is real analytic in positive $4/g^2$ and $m$ on this interval: the lifted gap and positive scalar normalization persist on a neighborhood of every real parameter, and the normalized Haar denominators are real positive there. The implicit function theorem gives the real-analytic bare zero on the indicated common weak interval. In a scheme subtracting the exactly known free finite-temperature value $F_0(0,q)$, the same proof gives $|m_*|\le 2C_1g^2/3$ for **every** $N_t^c\ge6$ when $C_1g^2<1/2592$.

For example take all fine periods $N$ divisible by three and $g_N^2=K/\log N$ with fixed $K>0$. Then $q=3\pi/N$ and the original signed locality and positive thermal transfer interval contains this unique root for all sufficiently large $N$, with
$$
 |m_*|\le\frac23\left(\frac{C_1K}{\log N}
                        +\frac{9\pi^2}{2N^2}\right).
$$
The statement tunes the scalar two-fermion coefficient of the true *first-step* compact action in the declared momentum condition. Running the condition through physical scales, relating it to the renormalized axial or supersymmetry Ward mass, and controlling absolute physical spinor-source normalization at negative mass are separate open requirements of B08/B09.
