# Ordered refinement of the point-split Ward mass

Use the [genuine two-projection separated-current condition](separated_point_split_ward_mass.md) on an equal-period thermal $N^4$ lattice at time $t_N$, with $t_N/N\to\tau\in(0,1/2)$. For all sufficiently large $N$ its weak-coupling zero near bare mass zero obeys

$$
 \lim_{N\to\infty} N^4\lim_{g\downarrow0}m_{\rm WI,N}(g)
 =-\frac{\displaystyle\sum_{n\in\mathbb Z^3\setminus\{0\}}
 H_n\big(|\xi|^4+\sum_{j=1}^3\xi_j^4\big)/8}
 {\displaystyle\tfrac12+\sum_{n\in\mathbb Z^3\setminus\{0\}} H_n}<0,
 \quad \xi=2\pi n,\quad H_n=\frac{|\xi|\cosh((1-2\tau)|\xi|)}{\sinh|\xi|}.       \tag{1}
$$
The scaled two-projection matrix has full rank. Its tree mixing ratio at this zero is of order $N^{-2}$. The $N^{-4}$ in (1) is the first nonzero power of the bare-mass displacement. The harmonic torons contribute the $1/2$ in the denominator.

## Exact spatial-mode reduction

Write $q$ for a spatial periodic momentum, $a_j=1-\cos q_j$, $w=\sum_j a_j$, $u=1+m+w>0$ and

$$
 \cosh E_g=1+w,\qquad \cosh E_f=\frac{u^2+1+\sum_j\sin^2q_j}{2u},\qquad
 d_q=u-\cosh E_f=m+\frac{w^2+\sum_j a_j^2-m^2}{2u}.             \tag{2}
$$
Let $\delta f(t)=(f(t+1)-f(t-1))/2$. The scalar inverse of the Wilson denominator has antiperiodic time transform

$$
 F(t)=\frac{\sinh(E_f(N/2-t))}{2u\sinh E_f\cosh(NE_f/2)},\qquad
 \delta F(t)=-\frac{\cosh(E_f(N/2-t))}{2u\cosh(NE_f/2)}.          \tag{3}
$$
At $E_f=0$ use $F=(N-2t)/(4u)$. Each identity follows by summing the two infinite geometric image series of $e^{-E_f |t|}/(2u\sinh E_f)$ with alternating signs. At separated times, the Wilson spin-scalar numerator $u-\cos k_0$ gives $d_q F(t)$ because its other Fourier part is the local constant $1/(2u)$, supported at $t=0$.

For $q\ne0$, summing the diagonal magnetic clover/curl covariances gives

$$
 M(q)=\sum_{1\le i<j\le3}\cos^2(q_i/2)\cos^2(q_j/2)
                  (4\sin^2(q_i/2)+4\sin^2(q_j/2)),\qquad
 A(t)=M(q)\frac{\cosh(E_g(N/2-t))}{2\sinh E_g\sinh(NE_g/2)} .   \tag{4}
$$
The second factor is the periodic time transform of $1/[2(\cosh E_g-\cos q_0)]$. At $q=0$, the nonzero temporal gauge frequencies have zero magnetic covariance. The genuine $\Pi(0)=I_6/3$ gives $A(t)=1/N$ after summing the three magnetic planes. Define $H(q)=-A\delta F-(\delta A)F$. For $2\le t<N/2$, elementary Clifford traces of the [point-split matrix](separated_point_split_ward_mass.md) give the two rows in order $1,\gamma_0$ and three columns in order $S,T,\chi$ as

$$
 \frac1{N^3}\sum_{q\ {\rm spatial\ modes}}
 \begin{pmatrix}
 A F (m-d_q)(\cosh E_f+\cosh E_g)&-(\delta^2 A)F-(\delta A)\delta F&A F d_q\\
 d_q H(q)&0&H(q)
 \end{pmatrix}.                                                   \tag{5}
$$
For the time component of $\chi$, the two magnetic spin matrices yield $-A\delta F$. An electric sink plane $(0,i)$ and magnetic source $(j,k)$ select the spatial free gamma index by $\delta_{ik}\delta_{rj}-\delta_{ij}\delta_{rk}$. Its fermion sine at spatial momentum $-q$ and the two clovers turn the crossed curl numerator into the same $M(q)$ times $-i\sin q_0$, giving $-(\delta A)F$. The electric part of the undifferenced scalar $S_0$ equals the scalar $T_0$, with this same value. Its magnetic part is $A\delta F$. Differencing the two distinct endpoints as $i\sin k_0+i\sin q_0$ thus cancels the crossed derivatives of the scalar $S_0$ and gives $A\delta^2 F-(\delta^2 A)F$. Off the time contact, $\delta^2 F=\sinh^2 E_f F$ and $\delta^2 A=\sinh^2 E_g A$. Equation (2) then gives its displayed form. The temporal $S$ row differentiates $-Ad_qF$ on both legs; the scalar $\chi$ row uses the spin-scalar free propagator on diagonal magnetic planes. This proves (5). The [independent temporal-sum replay](verify_ward_time_sums.py) checks all six entries against direct complex Clifford sums on four lattices and three masses each.

Here $F>0$, $\delta F<0$, $A\ge0$, $\delta A\le0$, and $\delta^2A=\sinh^2 E_g A\ge0$. At least one nonzero spatial mode has $M(q)>0$. Thus the scalar $T$ entry is strictly negative, the temporal $\chi$ entry strictly positive, and the fitted mass in (3) of the fixed-volume note is exactly

$$
                         b_N(m)=\frac{\sum_q d_q H(q)}{\sum_q H(q)}.             \tag{6}
$$
For $m=0$ every term in its numerator is nonnegative, and any nonzero mode with $M(q)>0$ contributes strictly positively.

## Physical separation and scaled mass response

Take $m=\mu/N^4$ with $\mu$ bounded and $q=\xi/N$ for fixed $n\ne0$. Write $s=|\xi|$. Then $NE_g,NE_f\to s$, $N^2 M(q)\to 2s^2$, and

$$
 N^4d_q\longrightarrow \mu+\frac{s^4+\sum_j\xi_j^4}{8}.
$$
The periodic scalar time kernel (4) before multiplication by $M$ and the antiperiodic kernel (3), each divided by $N$, converge respectively to

$$
 G_s(\tau)=\frac{\cosh(s(1/2-\tau))}{2s\sinh(s/2)},\qquad
 F_s(\tau)=\frac{\sinh(s(1/2-\tau))}{2s\cosh(s/2)} .
$$
Their centered differences converge to the derivatives in $\tau$. Hence $NH(q)\to-2s^2(G_s F_s)'=H_n$. At $q=0$, $NH(0)=-\delta F\to1/2$ and $N^4d_0\to\mu$. For the mixing column of (5), the per-mode value times $N^2$ converges to $-2s^2(s^2 G_sF_s+G_s'F_s')=-s^2\sinh((1-2\tau)s)/\sinh s$.

For uniform summation choose the principal spatial representatives and extend by zero outside this lattice cube in $\mathbb Z^3$. For $n\ne0$, $NE_g\ge c s$, $\sinh E_g\le C s/N$, and $M\le Cs^2/N^2$ by (2),(4) and the elementary chord bound for sine. For all sufficiently large $N$, (4) and $t_N/N\to\tau$ give, with $c_\tau>0$,

$$
 |A|\le C (s/N)e^{-c_\tau s},\quad |\delta A|\le C (s/N)^2e^{-c_\tau s},
 \quad |\delta^2 A|\le C(s/N)^3e^{-c_\tau s}.
$$
Equations (2)–(3) give $|F|\le CN$, $|\delta F|\le C$, $N^4|d_q|\le C(1+s^4)$ on compact $\mu$ intervals. For the mass derivative use the original time sum. The massless denominator is at least $4\sin^2(k_0/2)$, and the smallest antiperiodic $|k_0|$ is $\pi/N$. The massive free singular values therefore stay at least half the massless ones uniformly for bounded $\mu$ and large $N$, by perturbation by the scalar $mI$. The derivative of the scalar denominator divided by its square is bounded by twice its inverse three-halves power. In $\delta F$ there is also a factor $|\sin k_0|$. Summing the elementary one-dimensional odd-mode bounds gives $|\partial_m F|\le C N^2$, $|\partial_m\delta F|\le C N$. Multiplying by $N^{-4}$ gives derivatives in $\mu$. In particular $N\partial_\mu H(q)\to0$, dominated by a polynomial in $s$ times $e^{-c_\tau s}$, and $\partial_\mu(N^4d_q)=\partial_m d_q\to1$ at each fixed mode by (2). The zero spatial mode obeys the same mass derivative bounds directly with $A=1/N$. Dominated convergence in the spatial series proves locally uniformly in $\mu$, with one derivative in the mass response,

$$
 \begin{split}
 N^4 h_\gamma&\longrightarrow \tfrac12+\sum_{n\ne0} H_n>0,\qquad N^4 h_1\longrightarrow0,\\
 N^5 t'_1&\longrightarrow-\sum_{n\ne0}s^2\frac{\sinh((1-2\tau)s)}{\sinh s}<0,\qquad t'_\gamma=0,\\
 N^4 b_N(\mu/N^4)&\longrightarrow \mu+
   \frac{\sum_{n\ne0} H_n(s^4+\sum_j\xi_j^4)/8}{1/2+\sum_{n\ne0}H_n},\qquad b_N'(\mu/N^4)\longrightarrow1 .
 \end{split}                                                       \tag{7}
$$
The full rank here uses the canonically distinct powers $N^5$ for the divergence and $N^4$ for the mass insertion. The extra scalar supercurrent term also has a limit. Put $d^{(4)}_n=(s^4+\sum_j\xi_j^4)/8$; then $N^7s_1\to -4\sum_{n\ne0}s^2G_sF_s d^{(4)}_n<0$ by the first column of (5). At $q=0$, $m-d_0=m^2/(2u)$ kills this term. At the mass zero $z=-s_1/t'_1$, proving a strictly negative limiting coefficient for $N^2 z$.

For sufficiently large $N$, (7) gives opposite signs at the endpoints of any fixed rescaled interval strictly containing the limiting zero, and a strictly positive derivative throughout it. For this fixed $N$ the true six signed coefficients converge in $C^1$ on the corresponding interval as $g\downarrow0$ by the finite-torus argument. The actual signed Ward root there is simple and tends to the unique root of (6). This proves (1). It also permits choosing a diagonal sequence of couplings sufficiently small at each $N$ for the error in $N^4m_{\rm WI,N}$ to tend to zero. No rate relative to the coupling required by physical gauge running follows from this diagonal choice.

At $\tau=1/4$, the factors reduce to $H_n=s e^{-s/2}/(1-e^{-s})$ and $s^2e^{-s/2}/(1+e^{-s})$ for the magnitude of the mixing entry. The [outward interval replay](ward_scaling_series.py) encloses the limits in (7) and (1), respectively, as

$$
 4.51272899434<\lim N^4 h_\gamma<4.51272899436,\qquad
 -36.84492930255<\lim N^5t'_1<-36.84492930250,
$$
$$
 -2906.906195384<\lim N^4\lim_{g\downarrow0}m_{\rm WI,N}(g)<-2906.906195377 .
$$
The finite sum uses $\max|n_j|\le32$ and exact multiplicities. The shell $j=\max|n_i|$ has $24j^2+2$ points, $2\pi j\le s<11j$ and $e^{-s/2}<20^{-j}$. Thus each omitted series has tail bounded by $(26\cdot11^5/2)\sum_{j\ge33}j^7/20^j<10^{-20}$. Machin's identity with alternating rational arctangent bounds supplies $\pi$; an alternating exponential series on $[0,1]$ followed by eight squarings supplies each exponential.
