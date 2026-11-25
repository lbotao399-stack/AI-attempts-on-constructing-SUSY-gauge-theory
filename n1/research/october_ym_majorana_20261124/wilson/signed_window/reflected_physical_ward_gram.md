# Two independent reflected Ward insertions at fixed physical separation

Use the [original Wilson clover mass insertion and both point-split currents](../mass_root/separated_point_split_ward_mass.md) at one fixed spatial site. Keep the backward divergence in **all four directions**, every clover corner, the split links and both coherent halves. Divide each clover by the original $g$. Pair with each of the two reflected insertions $\Theta\chi$ and $\Theta\nabla^b_\mu T_\mu$, at the same spatial site and a separated time, summing matched external spin components in the coherent adjoint convention. This is a two-spectator Ward prescription. It differs from the spin projections of a single magnetic spectator in the cited condition.

Take $g^2=K/\log N$, $K>0$, and $m_N\to0$ in the [signed local-source window](sign.md), $-d_0(\beta)/2\le m_N\le1/2592$. Let $G_N(t)$ be the two-by-two matrix of these pairings with sink insertions $\chi,\nabla^b_\mu T_\mu$, with $t$ empty transfer steps between the two clusters. For every $\epsilon>0$ there are $c_\epsilon>0$ and $N_\epsilon$ such that
$$
     G_N(t)\ \ge\ c_\epsilon e^{-\epsilon t} I_2
$$
on $N\ge N_\epsilon$ for all integer $t$ between a fixed $\epsilon$-dependent lower threshold and $N-2d$. Here $d$ is the common fixed cluster duration in transfer steps. The constants and thresholds can be taken uniformly over families $-d_0/2\le m\le u_N$ for every specified $u_N\downarrow0$. At $t/N\to\tau$, $0<\tau<1$, the fitted two-current equation therefore has a unique pair of coefficients at each sufficiently large cutoff. In this physical range,
$$
           \lim_{N\to\infty}\frac{\log\lambda_{\min}(G_N(t))}{N}
        = \lim_{N\to\infty}\frac{\log\det G_N(t)}{N}=0 .
$$
These bounds retain the genuine thermal normalization and allow the Gram matrix to decrease faster than every inverse power of $N$. They give no sign for the fitted soft mass.

**Positive propagation.** Pad each actual local source with empty slices on either side to the same interval of $d$ steps, keeping every constituent in its interior. Denote the resulting physical transfer kernels by $A_{X,s}$, where $X=\chi,\nabla^b_\mu T_\mu$ and $s$ is an external spin component in an orthonormal basis of the coherent adjoint pairing. The temporal supports of all original paths are bounded independently of $N$. The [ordered reflection of the actual source kernel](reflected_terminal_gluino_sources.md), applied at fine depth zero, takes $A_{X,s}$ to $A_{X,s}^\dagger$. The full color contractions preserve Gauss invariance and the seam stays outside the two local supports. With $T$ the positive physical transfer and $Z=\operatorname{Tr}_{\rm phys}T^N$, for any two complex coefficients $v$ write $A_s(v)=v_1 A_{\chi,s}+v_2 A_{\nabla^b_\mu T_\mu,s}$. Then
$$
 v^*G_N(t)v
 =\frac1Z\sum_s\operatorname{Tr}_{\rm phys}
       \big[T^{N-2d-t}A_s(v)^\dagger T^t A_s(v)\big]
 =\frac1Z\sum_{s,i,j}
       \lambda_i^{N-2d-t}\lambda_j^t
       |\langle j|A_s(v)|i\rangle|^2 .                         \tag{1}
$$
Here $i,j$ label eigenstates of $T$ with eigenvalues $\lambda_i,\lambda_j$. All are positive on the physical space since the electric convolution has strictly positive eigenvalues and both factors of the spatial weight are invertible at finite cutoff. The nonnegative series is finite in the interior. Hölder on the last sum proves logarithmic convexity in the empty gap $t$. In particular, at integers $l>0$, $t\ge l+1$, positivity at $l$ and $l+1$ gives
$$
 v^*G_N(t)v\ \ge\ (v^*G_N(l)v)
          \left(\frac{v^*G_N(l+1)v}{v^*G_N(l)v}\right)^{t-l}.
                                                               \tag{2}
$$
One may also extrapolate the secant between any two distinct short gaps. No projected charged factor was inserted in the middle of either source cluster.

**A full-rank low-energy test.** At each fixed empty gap the [joint microscopic tensor theorem](joint_microscopic_gluino_curvature.md) gives entrywise convergence to the zero-temperature infinite-lattice Maxwell and massless Wilson–Majorana contraction. It applies also to the short reversed-adjoint pairing on the other side of (1), by cyclicity. Each local source is linear in the gluino and in the limiting curvature and their free sectors are independent. Its separated, spin-summed reflected contraction is the integral of the squared photon–gluino matrix elements against the two positive one-particle measures and the time factor $\exp[-t(E_{\rm g}+E_{\rm f})]$. This representation follows directly by taking the positive time pole in each free Fourier contraction. For clarity, with spatial momenta $\boldsymbol q,\boldsymbol k$ the free Maxwell denominator has pole
$$
 4\sinh^2(E_{\rm g}/2)=4\sum_{j\ {\rm spatial\ axes}}\sin^2(q_j/2),
$$
and the Wilson denominator has pole
$$
 2\left(1+\sum_{j\ {\rm spatial\ axes}}(1-\cos k_j)\right)\cosh E_{\rm f}
 =1+\left(1+\sum_{j\ {\rm spatial\ axes}}(1-\cos k_j)\right)^2
       +\sum_{j\ {\rm spatial\ axes}}\sin^2k_j .
$$
An orthonormal transverse photon polarization has strictly positive residue at every sufficiently small nonzero spatial momentum; summing the two transverse polarizations gives the spatial transverse projector there. The Maxwell longitudinal electric part is supported at coinciding times and does not enter disjoint clusters. For the gluino, multiplying the positive-time residue by the coherent adjoint metric gives the positive two-spin pole projector times its positive normalization. Indeed the numerator of the separated inverse after multiplication by $\gamma_0$ is
$$
 \sinh E_{\rm f}\, I+
  [1+\sum_j(1-\cos k_j)-\cosh E_{\rm f}]\gamma_0
           -i\sum_j\gamma_j\gamma_0\sin k_j .
$$
The last two terms have square $(\sinh E_{\rm f})^2 I$ on this pole and trace zero. Its nonzero eigenvalue is $2\sinh E_{\rm f}$; the scalar pole derivative divides by $2[1+\sum_j(1-\cos k_j)]\sinh E_{\rm f}$. A unitary change of the four external spin components to the coherent adjoint basis leaves the sum of squared matrix elements unchanged. The finite clover and split offsets give their actual Laurent multipliers evaluated at those poles; padding the two clusters only changes a common positive propagation factor.

Take a small real $s>0$, spatial photon momentum $s\hat3$, transverse polarization $\hat2$, and gluino momentum $-s\hat3$. For both poles the leading temporal momentum is $i s$. A normalized positive-time gluino spinor tends to a unit spinor $u$ obeying $\gamma_3u=i\gamma_0u$. The errors in the spinor and the resulting normalized polarization are $O(s)$; along these directions the two nonzero positive spectral eigenvalues are separated from zero after division by $\sinh E_{\rm f}$. On the clover with indices $\mu,2$ its leading field is $iq_\mu$ for the photon four-momentum $q=(is,0,0,s)$, with error $O(s^2)$. The midpoint and backward divergence act on the two momenta by the **exact** factor $i(\sin k_\mu+\sin q_\mu)$, for the gluino four-momentum $k$ and the photon four-momentum $q$ evaluated on shell before expanding. Suppressing the common nonzero free field normalization in both columns, their four-component amplitudes are
$$
 \begin{aligned}
 \chi &:\
 i(q_0\gamma_0+q_3\gamma_3)\gamma_2u+O(s^2)
       =2s\,\gamma_2\gamma_0 u+O(s^2),\\
 \nabla^b_\mu T_\mu &:\
  -(k+q)\cdot q\,\gamma_2 u+(k+q)_2
                 (q_0\gamma_0+q_3\gamma_3)u+O(s^3)
       =2s^2\,\gamma_2 u+O(s^3).
 \end{aligned}
$$
The Hermitian involution $i\gamma_0\gamma_3$ acts by $-1$ on $u$ and anticommutes with $\gamma_0$. Thus the two displayed leading spin vectors are orthogonal. At sufficiently small positive $s$ the actual columns are linearly independent. They remain independent on an open neighborhood of this pair of momenta, by the continuous pole projectors and a local continuous choice of transverse polarization and spinor. The actual local color contraction couples equal adjoint colors and contributes the positive multiplicity three in the free reflected Gram; no external colored state is used as a source. The integration weights are positive on the neighborhood. Since $s$ can be arbitrarily small, for each $\eta>0$ there exists $b_\eta>0$ such that the free reflected matrix at every integer empty gap $l\ge1$ satisfies
$$
                      G_{\rm free}(l)\ge b_\eta e^{-\eta l} I_2 .
                                                               \tag{3}
$$
Indeed choose a compact subpatch of positive measure with $E_{\rm g}+E_{\rm f}<\eta$, both columns of uniformly positive smallest singular value there, and retain just that contribution to the positive integral.

**Exact lattice spin test for all three Ward operators.** The same low-energy statement holds if one includes the complete $\nabla^b_\mu S_\mu$ as a third sink and its adjoint as a third spectator. On the preceding momentum line set $r=\sin s$, $e=\sinh E_{\rm g}$, $h=\sinh E_{\rm f}$ and $w=2-\cos s-\cosh E_{\rm f}$. The exact positive-time gluino spin projector $P$ obeys
$$
 2P=I+(w\gamma_0-i r\gamma_0\gamma_3)/h,\qquad w^2+r^2=h^2 .
$$
For the transverse spatial link polarized in direction 2, the clover multiplier in the oriented plane $\mu,2$ is exactly $i\sin q_\mu$. Indeed the lattice curl gives $2i\sin(q_\mu/2)$ while the four-corner average gives $\cos(q_\mu/2)\cos(q_2/2)$ and $q_2=0$. Thus $F_{02}=-e$ and $F_{32}=i r$ in common polarization units. All spatial divergence multipliers vanish at this pair of opposite spatial momenta, and the temporal multiplier equals $-(e+h)$. If $M_\chi,M_T,M_S$ are the resulting spin amplitudes of $\chi,\nabla^b_\mu T_\mu,\nabla^b_\mu S_\mu$, then
$$
 \begin{aligned}
   M_\chi&=(-e\gamma_0+i r\gamma_3)\gamma_2,\\
   M_T&=e(e+h)\gamma_2, \qquad M_S=(e+h)M_\chi\gamma_0,\\
   M_\chi P&=\gamma_2[(e+h)\gamma_0-w]P,\\
   M_S P&=w M_\chi P+\frac{e^2-r^2}{e(e+h)}M_T P .
 \end{aligned}                                                     \tag{4}
$$
Writing $D=e(e+h)$, the determinant of the two-by-two matrix with entries $\operatorname{tr}(P M_X^\dagger M_Y)/2$, $X,Y=\chi,T$, is exactly
$$
                         D^2 r^2(1+e/h)^2>0\qquad(0<s<\pi).
$$
Indeed its diagonal entries are $e^2+r^2+2e r^2/h$ and $D^2$, and its off-diagonal is $D e w/h$. The Wilson pole formula gives $w=(1-\cos s)^2/(2-\cos s)$, strictly increasing on $(0,\pi)$. If constants $v_1,v_2,v_3$ annulled all three amplitudes in combination at two distinct $s$ on this interval, (4) and the determinant would give $v_1+v_3 w=0$ at both. Hence $v_3=v_1=0$, and $v_2=0$. Two such shells can be chosen arbitrarily close to zero. The sum of the spin Grams on sufficiently small positive-measure neighborhoods of those two points is strictly positive definite in all three directions, by continuity and the strict positivity of its value at the two centers. This proves (3) with $I_3$ in the enlarged matrix. [Exact Clifford and pole replay](verify_reflected_ward_spin.py)

**From microscopic gaps to a physical gap.** Fix $\epsilon>0$. At gap one both orientations of the free reflected pairing have a common finite upper bound $C I_2$ by the fixed-patch theorem. Its finite-gap convergence, with $C$ enlarged, gives the same bound for the original matrices at $1$ and $N-2d-1$. It bounds the whole interior between these two gaps by logarithmic convexity of (1). Choose $\eta=\epsilon/4$. For sufficiently large fixed $l>1$,
$$
 \frac{\log[b_\eta/(2C)]-\eta l}{l-1}>-\epsilon .
$$
At that fixed $l$, finite-gap convergence and (3) give $G_N(l)\ge b_\eta e^{-\eta l}I_2/2$ eventually. The secant of $\log(v^*G_N(t)v)$ from $1$ to $l$ has slope at least $-\epsilon$, uniformly in all unit $v$. Logarithmic convexity extends this lower slope to all later gaps, yielding the claimed bound. At the last endpoint one can use the same positive series or its monotone one-sided lower limit. Compactness by subsequences gives uniformity over the shrinking mass intervals in the statement. At any fixed interior physical time fraction the upper bound $C I_2$ and the lower bounds for every $\epsilon$ imply both normalized logarithmic limits. In the two-spectator Ward equation the coefficient columns are the two columns of this Gram matrix up to their prescribed sign and interchange. Its inversion requires no deletion of the remote electric corners of the point-split divergence.

There is also a relative statement independent of how small the determinant is. Divide the positive spectral weights in (1) by $v^*G_N(t)v$, for any nonzero $v$, and write $E=\log(\lambda_i/\lambda_j)$ for their signed fine-time energy difference. At $t/N\to\tau\in(0,1)$ set $h=\lfloor N\min(\tau,1-\tau)/3\rfloor$. For every $\delta>0$ their mass on $|E|\ge\delta$ is at most
$$
 e^{-h\delta}\frac{v^*[G_N(t-h)+G_N(t+h)]v}{v^*G_N(t)v}
 \le \exp[-h\delta+o(N)],
$$
uniformly in $v$. For each fixed integer $p$ the same estimate with $h-|p|$ controls the tail weighted by $e^{|pE|}$. On the complementary interval $|e^{-pE}-1|\le e^{|p|\delta}-1$. Taking $N\to\infty$ and then $\delta\downarrow0$ proves the relative one-step and fixed-step limits
$$
 \left\|G_N(t)^{-1/2}G_N(t+p)G_N(t)^{-1/2}-I_2\right\|
       \longrightarrow0 .
$$
This controls the spectral support in fine-lattice energy units. It does not give a bound on the energy difference divided by the physical lattice spacing.

In particular the **actual fitted mass and mixing**, including their signed numerators, can be evaluated to exponential absolute accuracy by retaining only low fine-energy transitions in that Gram. Fix $\delta>0$ and an interior physical time fraction $\tau$. In all three columns in (1) simultaneously retain only transition labels satisfying $|\log(\lambda_i/\lambda_j)|<\delta$; denote the resulting matrix by $G_N^{<\delta}$. The positive tail of the full three-by-three matrix is bounded in operator norm by $2C\exp(-h\delta)$ by the same two endpoint estimates, while $\lambda_{\min}(G_N)=\exp[-o(N)]$ or larger. Hence the truncated two-column Gram remains strictly positive eventually. Solving the two normal equations before and after truncation, the inverse difference identity shows that the absolute error in each fitted coefficient is at most $\exp[-h\delta+o(N)]$. The same conclusion holds when taking real parts for a real fit. In the complex convention the signed mass is the average of the ratios of two-by-two minors: each pair of distinct transition/spin labels contributes the conjugate of the minor in the columns $(\chi,\nabla^b T)$ times the corresponding minor in $(\nabla^b S,\nabla^b T)$ to the numerator, with the actual product spectral weight. The denominator uses the squared modulus of the first minor with the same weights, by Cauchy–Binet. Equivalently one can retain all labels in both sums; pairs whose first minor is zero contribute zero to both. Thus the sign at physical time is reduced to the genuine low-energy transition amplitudes, without inferring it from positivity of either Gram denominator.

All these propagation and relative estimates hold verbatim for the three-by-three Gram matrix by (4). In particular, at fixed interior physical time fraction, the squared reflected thermal norm of the original residual $\nabla^b_\mu S_\mu+z\nabla^b_\mu T_\mu-b\chi$ is bounded below by $c_\epsilon e^{-\epsilon t}(1+|z|^2+|b|^2)$ for every complex pair $z,b$. The coefficients fitted using the two stated spectators minimize this exact residual norm. Their mass-zero condition is its signed numerator, which is independent of the positive lower bounds on the Gram and on the residual square.

**Generic real bare mass beyond the microscopic sign window.** Fix $K>0$. At every sufficiently large $N$ there is a set of at most $C_dN^3$ real bare masses such that, at every other $m>-1$, the full three-source Gram is strictly positive definite in the original thermal theory, simultaneously at all interior physical gaps. In particular for all $c>0$ outside one countable set it is positive at $m_N=-c g^2$ on every sufficiently large cutoff. At any prescribed $c>0$ and any sequence $\delta_N>0$ there are real masses with $|m_N+c g^2|<\delta_N$ and full rank. This assertion gives rank only outside the sign window.

To prove it, choose the same two disjoint reflected source clusters, inside intervals of fixed integer length. Enlarge each by a fixed margin of empty fine slices. Cut in the empty margins with split electric half convolutions, keeping entire spatial slice densities inside or outside the cuts. On any one interval its resulting source kernel $A_s(v;m)$ uses the given mass on every included slice. The kinetic boundary factors are mass-independent and injective. Changing the family of positive exterior transfer factors has no effect on whether these operators vanish on the invariant Hilbert space: the positive series of squared matrix elements (1) is zero precisely when all $A_s(v;m)$ vanish there. This criterion also holds if the exterior has another uniform bare mass, since the positive exterior transfer and its positive powers are injective with dense range on the very same spatial Haar–Fock invariant space. The placements of the empty margins and cut factors can therefore be kept fixed independently of the time gap.

As an auxiliary test for this criterion use any fixed disjoint reflected placement and put the same real mass $m$ on the two marked intervals, zero on every other slice. Leave the gauge action, spin seam, original finite fields and Gauss projection unchanged. Its **unnormalized** three-by-three matrix has polynomial entries in $m$. In the original Berezin integral only the diagonal bilinear mass terms at these $n_d N^3$ sites depend on $m$, where $n_d$ counts the marked slices in the two intervals. Each site carries twelve Grassmann coordinates; the original unscaled source fields and clovers have no bare-mass dependence. Each entry has degree at most $6 n_d N^3$ by Grassmann saturation. The determinant has degree at most $18 n_d N^3$. At zero mass the auxiliary system equals the actual model, and the already proved microscopic Gram convergence gives strict positivity there for all sufficiently large $N$. The determinant is thus a nonzero polynomial. Outside its finite set of real roots the three source kernels are linearly independent. Reinstalling the true exterior sea mass $m$ and the requested physical gap now gives strict positivity in the actual signed vacuum by (1). The union over $N$ of the finite exceptional sets for $c=-m/g_N^2$ is countable. Taking real parts of all coefficients preserves strictly positive definiteness on real vectors and gives the real two-spectator fit throughout these regular masses.
