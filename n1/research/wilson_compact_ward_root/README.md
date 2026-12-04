# A simple zero of the compact Wilson supercurrent Ward mass

On the unfluxed $N^4$ Wilson torus with one adjoint Majorana gluino, take $3\mid N$, periodic gauge links, periodic spatial spin and antiperiodic temporal spin. Let $g$ and $m$ denote the bare coupling and dimensionless canonical Wilson mass. Take a timeslice at $t$ with $t/N\to\rho\in(0,1/2)$; the project prescription has $t=N/3$. Use the clover $F$, four-component gluino $\lambda$ and bare supercurrent $S_0$ of the finite Ward identity. In the Euclidean Clifford frame set
$$
 \chi=\gamma(F)\lambda=\chi^E+\chi^B,\quad
 S_0=\gamma(F)\gamma_0\lambda,\quad T_0=\gamma_i F_{0i}\lambda .
$$
Here $\gamma(F)$ sums $\gamma_r\gamma_s F_{rs}$ over the six oriented planes $r<s$; the electric and magnetic parts contain respectively the three planes containing time and the three spatial planes. The displayed fields use the Wilson color inner product; in $T_0$ the spatial frame is summed with its Euclidean metric. For an odd probe $O$ at the origin take $O=\chi,\chi^E,\chi^B$ in turn. For each of $\chi,\partial_0^c T_0,\partial_0^c S_0$ sum the first site over the spatial slice, pair with $O$ in the original thermal measure, and apply the traces $\operatorname{tr}(C\,\cdot)$ and $\operatorname{tr}(C\gamma_0\,\cdot)$, with the original Majorana charge matrix $C$. Denote the resulting pairs by $c_i,\tau_i,s_i$ respectively. The central time derivative is half the forward-minus-backward shift. The exact separated Ward functional defines
$$
 \delta=c_1\tau_2-c_2\tau_1,\qquad
 \mathfrak m=(s_2\tau_1-s_1\tau_2)/\delta .
$$
All three probes are separately local, with the same action, mass, clover and current. Their full compact two-gluino expectations are the oriented complementary minors through every background kernel. [Wilson current, Eqs. (4), (5), (21)](../stage30_20261124/wilson/ward/current_and_ward.md) · [Two-projection mass prescription, PR #75, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5fb6e2d0d1bd3d41528131bc1309b7949ac/n1/research/team_20261124/b08/README.md)

**Theorem.** For each of the three probes and each compact real interval of $z$,
$$
 \lim_{N\to\infty}\lim_{g\downarrow0} N\mathfrak m(z/N,g)=z
 \qquad\text{in }C^1(z).
 \tag{1}
$$
The scaled determinant $N^9\delta/g^4$ has a strictly positive ordered limit there. For each of the three probes there is a unique simple real Ward mass zero $m_{*,N}(g)$ in $[-M/N^4,0]$ at every sufficiently large fixed $N$ and all sufficiently small positive $g$ at that $N$, whenever $M$ exceeds the respective coefficient below. With $x\in2\pi\mathbb Z^3\setminus\{0\}$, $q=|x|$, define
$$
 W_\rho(x)=\frac q2\frac{e^{-2q\rho}+e^{-2q(1-\rho)}}{1-e^{-2q}},\qquad
 L_x=\frac{q^4+\sum_{i\,\mathrm{spatial\ axes}}x_i^4}{8}.
$$
In the next formulas every sum over $x$ uses this nonzero spatial momentum lattice. The coefficients for the electric, full, and magnetic probes, respectively, are
$$
 \beta_E=\frac{24\sum_x L_xW_\rho(x)}{12+24\sum_x W_\rho(x)},\quad
 \beta_\chi=\frac{48\sum_x L_xW_\rho(x)}{18+48\sum_x W_\rho(x)},\quad
 \beta_B=\frac{24\sum_x L_xW_\rho(x)}{6+24\sum_x W_\rho(x)} .
 \tag{2}
$$
In particular
$$
 \lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{*,N}(g)=-\beta_O,\quad
 0<\beta_E<\beta_\chi<\beta_B,\qquad
 \lim_{\rho\downarrow0}\rho^4\beta_O=21/2 .
 \tag{3}
$$
The periods and couplings are ordered in (1)–(3). A coupling interval uniform at $g_N^2=K_0/\log N$ has yet to be proved.

## 1. The limiting covariance of two clovers at fixed period

Use the rooted central chart and the regular flat estimates of [the compact Wilson residue](../wilson_thermal_mass_root/README.md#2-pure-wilson-normalization-and-the-regular-flat-integral). Each clover is the average of the four oriented plaquette rows, in generators $T_i=-i\sigma_i/2$. Its squared coefficient norm is bounded by a fixed multiple of the Wilson action $S_W$. Polarization, contraction with the complete two-gluino minor, and the inequality $S_W e^{-S_W/g^2}\le Cg^2e^{-S_W/(2g^2)}$ give the same Gaussian domination for mixed planes, displaced leaves and mass derivatives as for the single plaquette pair. More explicitly, there is one complete two-gluino minor contracted with the two clover rows. On a central logarithmic annulus the open-index minor tends to its free value; the vacuum factor cancels in the quotient. The curvature divided by $g$ tends to the sum of the Gaussian transverse curl and the constant commutator. On the cone the latter has covariance $1/N^4$ times projection onto $(u\wedge u^\perp)\otimes n^\perp$ conditional on the longitudinal direction $u\in S^3$ modulo sign and color axis $n\in S^2$. Taking the color trace gives two copies. The mean plane projector is $I/2$: its diagonal is the average of $u_r^2+u_s^2$, and coordinate reflections kill the off-diagonals. Thus the traced constant covariance is $\delta_{AB}/N^4$ for oriented plane labels $A,B$. The unit clover has the same constant curvature as its leaves. The core and regular patches away from the centers drop out after dividing by the pure logarithmic residue. These statements are uniform with any fixed number of mass derivatives on a compact real interval within $|m|\le1/2592$. [Constant curvature calculation](../wilson_thermal_mass_root/local_plaquette.md)

In midpoint link Fourier coordinates put $\widehat k_\mu=2\sin(k_\mu/2)$, $h_\mu=\cos(k_\mu/2)$, and $s(k)=\sum_{\mu\,\mathrm{axes}}\widehat k_\mu^2$. For $A=(r,s)$ with $r<s$, the clover curl row is $i h_rh_s(\widehat k_r e_s-\widehat k_s e_r)$, where $e_r$ are the unit lattice frame vectors. This follows by summing the four plaquette-center phases $e^{i(\pm k_r\pm k_s)/2}/4$. For $k\ne0$ the color-traced curvature covariance is three times the Hermitian Gram matrix of these rows divided by $s(k)$. Write $X(t,\boldsymbol k)$ for its temporal inverse Fourier transform, zeroing the missing four-dimensional zero mode and then adding $\delta_{AB}/N$ at spatial $\boldsymbol k=0$ for every $t$. Write $Y(t,-\boldsymbol k)$ for the thermal temporal inverse transform of the free Wilson matrix inverse at opposite spatial momentum. For the sink plane matrices $P_A$ and source matrices $Q_B$ in the displayed fields, the two projected amplitudes before a time difference are exactly, after taking $g\downarrow0$ and dividing by $g^2$,
$$
 -N^{-3}\sum_{\substack{\boldsymbol k\\\mathrm{spatial\ grid}}}\sum_{A,B\,\mathrm{planes}}
 X_{AB}(t,\boldsymbol k)\operatorname{tr}(\Gamma P_A Y(t,-\boldsymbol k) Q_B),
 \qquad \Gamma=I,\gamma_0 . \tag{4}
$$
Indeed the spin covariance before the second field is $D_W^{-1}C^{-1}$ and $C^{-1}Q_B^TC=-Q_B$ for each source bivector. Spatial summation enforces the two opposite momenta. Formula (4) includes all signs and the three colors. In the separated time regime at zero spatial momentum the electric clover symbol from nonconstant modes is $3\cos^2(k_0/2)$ off zero. Its temporal transform is $-3/N$ after omission of the zero mode, since the full cosine polynomial has support at time distances at most one. The nonconstant magnetic block is zero there. Consequently $NX$ at that spatial momentum is diagonal with entries $-2$ on electric and $+1$ on magnetic planes.

## 2. Physical mass scaling and the Ward determinant

In (4) hold $x=N\boldsymbol k$ fixed and initially set $m=z/N$. The continuum kernels at $u=t/N$, $q=|x|>0$, $E=\sqrt{q^2+z^2}$ are
$$
 G=\frac{e^{-qu}+e^{-q(1-u)}}{2q(1-e^{-q})},\qquad
 H=\frac{e^{-Eu}-e^{-E(1-u)}}{2E(1+e^{-E})},\qquad U=-H' .
$$
Here prime is differentiation in $u$. The functions satisfy $G''=q^2G$, $H''=E^2H$ away from contact, with $G,H,U>0$ and $G'<0$ for $0<u<1/2$. At $q=0$ the fermionic functions $H_0,U_0$ are the continuous values at $E=|z|$, including $H_0=(1-2u)/4$, $U_0=1/2$ for $z=0$. Take a spatial orthonormal frame with $x$ along axis 3 for this continuum summand. For each $j=1,2$ the only nonzero curvature block of $NX$ on planes $(0j,j3)$ has entries
$$
 3\begin{pmatrix}-q^2G&i qG'\\i qG'&q^2G\end{pmatrix},
 \qquad Y\ \longrightarrow\ U\gamma_0+iqH\gamma_3+zH I .
$$
The diagonal electric contact has been removed by separated time. The cross entry comes from the Fourier multiplier $-k_0 q$. A spatial rotation here evaluates the limiting spin trace at each fixed momentum; the lattice momenta retain their original cubic multiplicities.

For clarity in the following table, each entry is the **pair** of traces from (4) for the indicated sink, before the time derivative. It gives the nonzero spatial momentum contribution after rescaling the undifferentiated correlator by $N^4/g^2$. Put $w=q^2(GU-G'H)$ and $v=q^2(GU+G'H)$. Multiplication of the two curvature blocks and the Clifford matrices in (4) gives
$$
\begin{array}{c|c|c}
 &O=\chi^E&O=\chi^B\\ \hline
 \chi &(-24q^2GzH,24w)&(24q^2GzH,24w)\\
 T_0 &(24q^2GU,-24q^2GzH)&(-24q^2G'H,0)\\
 S_0 &(-24v,24q^2GzH)&(24v,24q^2GzH).
\end{array} \tag{5}
$$
For example the two transverse pairs each contribute $-4(-q^2G)$ from the electric spin contraction in the second trace before color multiplication and the factor $U$. The cross term comes from $i qG'$ times $i qH$; the Majorana transpose sign is common. For the zero spatial momentum the same direct trace, now with the two curvature diagonals $-2,+1$ from §1 and $Y=U_0\gamma_0+zH_0 I$, gives
$$
\begin{array}{c|c|c}
 &O=\chi^E&O=\chi^B\\ \hline
 \chi &(-24zH_0,24U_0)&(12zH_0,12U_0)\\
 T_0 &(24U_0,-24zH_0)&(0,0)\\
 S_0 &(-24U_0,24zH_0)&(12U_0,12zH_0).
\end{array} \tag{6}
$$
The full probe is the sum of the two columns. The limits of $N^4c_i/g^2$ are the first-row sums, and those of $N^5\tau_i/g^2$ and $N^5s_i/g^2$ are the $u$ derivatives of the other row sums. In the next two paragraphs the channel symbols denote these limiting values.

Differentiating (5) uses $v'=-z^2 q^2GH$ and $(GH)'=-w/q^2$. Differentiating (6) uses $U_0'=-z^2H_0$. This proves $s_i=-z c_i$ for **each** probe, including the harmonic contribution. For the full probe the relevant coefficients are
$$
 c_1=-12zH_0,\quad c_2=36U_0+48\sum_x w,\quad
 \tau_1=-24z^2H_0+24\sum_x w',\quad
 \tau_2=z(24U_0+24\sum_x w).
$$
Since $w'=q^2[2G'U-(2q^2+z^2)GH]<0$, $|\tau_2|\le(2/3)|z|c_2$ yields
$$
 c_1\tau_2-c_2\tau_1\ \ge\ c_2\left(16z^2H_0-24\sum_x w'\right)>0. \tag{7}
$$
For the electric probe $\tau_2=z c_2$ and for the magnetic probe $\tau_2=0$. Using (5)–(6) gives the same strictly positive expression in both cases:
$$
 \delta/c_2=24\sum_x q^2(q^2GH-G'U)>0,\qquad O=\chi^E,\chi^B .
$$
Here $c_2$ is strictly positive for both probes. The electric $z^2$ terms, including the spatial zero mode, cancel in $zc_1-\tau_1$. Continuity yields a positive minimum for each scaled determinant on every compact $z$ interval. Thus the mass formula in this limit returns $z$ and its $z$ derivative is one. This also proves that the electric and magnetic projections agree to physical mass precision in this order of limits.

**Passage from the torus sums to (5).** For the periodic boson time Green function let $2\cosh\omega_b=2+\sum_{j\,\mathrm{spatial\ axes}}\widehat k_j^2$. Away from contact the time inverse transform is the sum of the two exponentials divided by $2\sinh\omega_b(1-e^{-N\omega_b})$. A temporal Laurent monomial in a clover numerator shifts this kernel by its degree. Products of the half-angle factors in each Gram entry give integral temporal Laurent powers (in an electric-magnetic cross term $h_0\widehat k_0=\sin k_0$). The multipliers at the two imaginary poles have size at most $C|\boldsymbol k|^2$. For $q>0$ and $u$ in a compact interior subinterval the rescaled temporal interpolation therefore satisfies
$$
 |\partial_u^j(NX)|\le C_j (1+q)^{j+1}e^{-cq}
$$
for any fixed derivative order $j$, extending the two separated exponential images to real $t=Nu$. Indeed $c|\boldsymbol k|\le\omega_b\le C|\boldsymbol k|$ on the centered zone, and $N\omega_b\ge c q\ge 2\pi c$. At fixed $x$ evaluate the poles or expand the real exponential images to obtain the displayed continuum block, with first derivatives in $u$ as well.

For the Wilson inverse put $b=1+m+\sum_{j\,\mathrm{spatial\ axes}}(1-\cos k_j)$ and $S^2=\sum_{j\,\mathrm{spatial\ axes}}\sin^2 k_j$. Its temporal scalar denominator is $2b(\cosh\omega_f-\cos k_0)$ with $2b\cosh\omega_f=b^2+1+S^2$. On compact $z$ intervals and sufficiently large $N$, $b$ is bounded above and bounded away from zero; for $q>0$ one has $c|\boldsymbol k|\le\omega_f\le C|\boldsymbol k|$. Near zero use $2b(\cosh\omega_f-1)=(b-1)^2+S^2$ and $|z|/N\le C|\boldsymbol k|$; off zero the only candidate spatial doublers have $b-1$ bounded away from zero. The numerator is $b-\cos k_0-i\gamma_0\sin k_0+i\gamma_j\sin k_j$ with the spatial momentum convention of (4). On either temporal pole its norm is bounded by $C|\boldsymbol k|$. At separated times the two antiperiodic images have denominator $2b\sinh\omega_f(1+e^{-N\omega_f})$, and temporal shifts by at most one step implement the numerator. Differentiating once in $z$ uses $|\partial_z\omega_f|\le C/N$, from differentiating its defining equation. The inverse logarithmic derivatives of the non-exponential prefactors cost at most $C+C/(N|\boldsymbol k|)$. Equivalently, differentiate the numerator directly at either pole: its derivative is bounded by $C/N$ even if the numerator vanishes. Thus the entries of $Y$, with any fixed number of $u$ derivatives and up to one $z$ derivative, are bounded by a polynomial in $1+q$ times $e^{-cq}$. At fixed $x$, $N\omega_f\to E$ with its $z$ derivative, and evaluation of the images gives $Y$ in (5). For $x=0$ the two spin projectors use the powers $1+m$ with $T^N=-1$; their separated entries are the smooth exponentials in (6), also at $z=0$.

These summable bounds justify the limit after extending grid terms by zero, uniformly on compact parameter intervals. The operator $N\partial_0^c$ is the average of $\partial_u$ on $[u-1/N,u+1/N]$ in this interpolation. This proves the asserted convergence in $C^1(z)$ for both rows and differences. For fixed sufficiently large $N$, §1 gives the preceding $g\downarrow0$ limits with one mass derivative; a compact nonzero limiting determinant keeps the finite positive-coupling quotient well defined. Only this ordered use of the two bounds is required for (1).

## 3. Resolving the positive-coupling root

Now put $m=\zeta/N^4$ with $\zeta$ in a fixed compact interval. At separated times and $q>0$, the spin-scalar component of $Y$ is exactly
$$
 \frac{b^2-1-S^2}{4b^2\sinh\omega_f}
 \frac{e^{-t\omega_f}-e^{-(N-t)\omega_f}}{1+e^{-N\omega_f}} .
$$
The time-diagonal scalar $1/(2b)$ drops out. Writing $w_s=\sum_{j\,\mathrm{spatial\ axes}}(1-\cos k_j)$ only in this identity, the first numerator is $w_s^2+\sum_{j\,\mathrm{spatial\ axes}}(1-\cos k_j)^2+2m(1+w_s)+m^2$. Hence $N^3$ times this separated scalar tends to $(\zeta+L_x)H$ with $H$ evaluated at $E=q$. At spatial zero the time-shift identity gives $N^3$ times the scalar tending to $\zeta(1-2u)/4$. Both limits include one $\zeta$ derivative and a fixed number of $u$ derivatives. In particular, $|m|\le C|\boldsymbol k|^4$ for $q>0$, the scalar pole coefficient costs at most $C|\boldsymbol k|^3$, and its mass derivative costs at most $C/|\boldsymbol k|$. Differentiating the images retains the exponential majorant as in §2. The rescaled terms are thus dominated by polynomials in $1+q$ times $e^{-cq}$; at spatial zero the finite powers of $1+m$ can be differentiated directly. [Wilson spin-scalar image calculation, Eq. (9)](../wilson_thermal_mass_root/local_plaquette.md#growing-separation-after-the-weak-coupling-limit)

In (4) spin parity makes $c_1,\tau_2,s_2$ depend only on this scalar. We may therefore multiply their canonical scalings by an additional $N^3$ before taking the limit. In the $S_0$ second column of traces, (5) for either source component yields $24q^2G(\zeta+L_x)H$ before the time derivative. Its derivative is $-24(\zeta+L_x) W_\rho(x)$, since $q^2(GU-G'H)=W_\rho(x)$ at $E=q$. For the zero spatial mode (6) gives the derivative $-12\zeta$ for $\chi^E$ and $-6\zeta$ for $\chi^B$. Meanwhile the first trace $N^5s_1/g^2$ tends to zero for each probe by (5)–(6) at $z=0$, also for its $\zeta$ derivative since $z=\zeta/N^3$. The cross product of this first trace with the additionally rescaled second $T_0$ trace therefore vanishes. The denominator has leading limit $-c_2\tau_1>0$ in canonical scaling. Dividing gives the stronger conclusion
$$
 \lim_{N\to\infty}\lim_{g\downarrow0}N^4\mathfrak m(\zeta/N^4,g)
 =\zeta+\beta_O\qquad\text{in } C^1(\zeta). \tag{8}
$$
All denominators in (2) are strictly positive. The three numerators agree after writing the full ratio with a factor 24 and the constant 9 in its denominator. Hence their strict ordering. For $M>\beta_O$, (8) gives opposite signs at $-M,0$ and strictly positive derivative on that interval for the $g\downarrow0$ function at sufficiently large $N$. At each such fixed $N$ the compact integral and its mass derivative converge uniformly to it with nonzero determinant. The signs and positive slope persist for sufficiently small $g>0$. The intermediate and mean-value theorems give a unique simple zero there, convergence to the fixed-period limiting zero, and then (3). Finite compact analyticity and the implicit function theorem give an analytic root in $g$ throughout that positive-coupling interval.

Finally, for $0<\rho\le1/4$ the difference $W_\rho(x)-(q/2)e^{-2q\rho}$ is bounded by $Cq e^{-3q/2}$ on $q\ge2\pi$. The spherical mean of $L_x$ at radius $q$ is $q^4/5$, since the mean of the sum of fourth powers of the unit components is $3/5$. The denominator and numerator sums have convergent rescaled Riemann integrals at zero and infinity. The constant terms in the denominators disappear in their ratio, giving
$$
 \lim_{\rho\downarrow0}\rho^4\beta_O
 =\frac{\int_0^\infty r^7e^{-2r}dr}{5\int_0^\infty r^3e^{-2r}dr}
 =\frac{7!}{5\cdot 2^4\,3!}=\frac{21}{2}.
$$
The result measures a discretization error of a specified local supercurrent mass condition. Control of the error for the simultaneously running coupling and identification of a common interacting physical mass remain open.

## 4. A simultaneous bound at the signed-mass boundary

Take $0<g\le1$ and set
$$
 u=\frac{g^2}{146279772979200},\qquad r=\frac1{1016064},\qquad
 \eta=N^4\exp(-r/u^2),\qquad b=m+u .
$$
Assume $N>2\lceil u^{-1/2}\rceil+2$, $\eta\le1/4$, $|m|\le1/2592$, and $b>0$. With $d_t=\min(t-1,N-t-1)$ each of the six physical channels for the three probes obeys
$$
 |c_i|,|s_i|,|\tau_i|\ \le\
 \frac{C(1+\eta N^{3/2})}{b(1-\eta)(1-2\eta)}
 \exp[-d_t\log(1+b/4)] . \tag{9}
$$
The constant $C$ depends only on the spin matrices, the clover and the number of contractions.

**Degree four for all coordinate minors.** In the Majorana action the two oriented hops on one link combine into one Grassmann bilinear between its endpoints. Its spin-color block is $C(1-\gamma_\mu)/2$ tensored with the adjoint rotation $R\in SO(3)$, up to the fixed seam sign and overall sign. The reverse block is determined by skew transposition. The spin matrix has rank two. A rank factorization expresses the link term as the sum of two bilinears $\xi_j^T R\psi_j$ in three Grassmann color components at each end. The exponential of each bilinear has coefficients given by the minors of $R$ in sizes zero to three, with Grassmann ordering signs. The determinant is one and the two-by-two signed cofactors equal entries of $R$ since $R^{-T}=R$. Thus each factor admits a representative affine in the entries of $R$. Their product has degree at most two in $R$, hence at most four in the fundamental quaternion of this link. Every other part of the action is independent of this link for $N\ge3$. Extraction of any coordinate Grassmann coefficient, including the vacuum, preserves this bound. Repeating the reduction for every link gives a representative of degree at most four in each separate link. Bounded clovers are retained as spectators in the bad-set estimate below.

**Absolute low-band probability with explicit coefficient.** Use the [localization and conditional angular estimates, §§1–3](../wilson_bare_coupling_window/README.md), at polynomial degree four. In every absolute coordinate-minor law of nonzero normalization, the conditional probability that a two-site-per-axis cube has internal energy at most $14u$ is bounded by
$$
 17\left[\tfrac94\,256(12\cdot2^3)9^4\,225\cdot2^5\cdot14\, u/g^2\right]^{16}
 =17/4^{16}\le r/8 .
$$
The cap hypothesis $14u\le1/(900\cdot2^5)$ holds. A global energy at most $u$ forces at least $rR^4$ rare microboxes among $R^4$ disjoint ones in a translated box, $R=\lceil u^{-1/2}\rceil$. Use subsets of cardinality $l=\lceil rR^4\rceil$. Conditional iteration and the binomial bound give
$$
 {R^4\choose l}(r/8)^l\le(e/8)^l\le e^{-l}\le e^{-r/u^2}.
$$
Union over the $N^4$ translated boxes proves that the complement of $G=\{\lambda_{\min}(\operatorname{Re}D_W(0))>u\}$ has probability at most $\eta$, separately in the absolute vacuum and in each absolute coordinate-minor law. No independence between boxes or positivity of a signed minor was used.

**Time separation.** On $G$ the accretive bound gives $\|D_W(m)^{-1}\|\le1/b$. The oriented vacuum Pfaffian is positive there by continuation to a large positive mass. Conjugate $D_W$ by multiplication by $e^{f(x)}$ with $f(x)=\operatorname{dist}(x_0,0)\log(1+b/4)$ in periodic time distance. Only the two temporal hops change. The norm of the difference for each is at most $b/4$, including at the seam. The Neumann bound on the conjugated inverse is $2/b$. Its block from the *full slice* at zero to the full slice at time $t'$ bounds the original block by $(2/b)e^{-\operatorname{dist}(t',0)\log(1+b/4)}$.

Split the full numerator between $G$ and its complement. On $G$, retain the signed sum and use spatial translation invariance of both law and event. Average the probe position over the full source slice and sum the sink as before. For each spin/color contraction the result pairs two bounded clover rows of slice $\ell^2$ norms at most $C N^{3/2}$ through that inverse block and divides by $N^3$. Hence the good part costs only a constant times the block norm and the absolute vacuum normalization.

On $G^c$, each coordinate minor's absolute integral costs at most $\eta/(1-\eta)$ times its absolute good integral. Multiply by the sup norms of the clovers outside this estimate. At each good field, with a point source fixed, the sum of absolute sink entries costs at most $\sqrt{12N^3}$ times the slice $\ell^2$ norm by Cauchy–Schwarz. The same block norm bounds that slice norm. Finally the signed vacuum normalization is at least $(1-2\eta)$ times its absolute normalization. Time differences shift the sink by at most one step. This proves (9) for the original signed measure through all kernels.

**Necessary mass window.** At $g_N^2=K_0/\log N$, $K_0>0$, suppose one of the covered separated channels has modulus at least $aN^{-p}$, with $a>0$, $p\ge0$, along a sequence of periods. Then on that sequence
$$
 m_N\le -\frac{g_N^2}{146279772979200}
           +C_{a,p,\rho}\frac{\log N}{N}. \tag{10}
$$
For $b\le1/N$ this follows directly. Otherwise $1/b<N$, $\eta N^{3/2}\to0$, $d_t\ge\rho N/2$ and $\log(1+b/4)\ge b/5$ for $b\le1$, as holds eventually in the given mass domain. Taking logarithms of (9) bounds $\rho Nb/10$ by $(1+p)\log N+\log(C'/a)$. Polynomial rescalings are absorbed into $p$. This strengthens the [earlier half-window bound](../wilson_local_gauge_marginal/README.md#5-spin-structures-and-the-odd-thermal-sector). The estimate is one-sided.

**Failure of uniformity in the Ward determinant.** For bounded $\zeta$ take $m=\zeta/N^4$. Uniformly in
$$
 \frac{30\cdot146279772979200}{\rho}\frac{\log N}{N}
 \ \le\ g^2\ \le\ \frac{K_0}{\log N},
$$
the period condition holds eventually, $\eta N^{3/2}\to0$, and $b\ge u/2$. At the lower endpoint, $d_t\log(1+b/4)/\log N\to 15/2$, uniformly on bounded $\zeta$. This exponent is increasing in $g^2$ for fixed $m$. The factor $N^5/g^2$ times the prefactor of (9) is bounded by $C N^7/(\log N)^2$. Thus all canonically rescaled channel amplitudes and $N^9\delta/g^4$ tend to zero throughout the band. The ordered determinant at the same bare masses tends to its strictly positive value in (5)–(7) at $z=0$. In particular at $m=0$, for every sufficiently large $N$ the scaled determinant takes half its fixed-period $g\downarrow0$ value at a positive squared coupling at most $30\cdot146279772979200\log N/(\rho N)$. This follows by continuity of the normalized thermal integral for these real masses and the two endpoint bounds. The argument requires no monotonicity. It bounds the separate channels and their determinant, leaving the ratio of two suppressed quantities undetermined on the simultaneous trajectory.

[Independent Ward and cone review](ward_review.md) · [Independent spin traces and root splitting](spin_review.md) · [Exact Clifford and finite thermal replay](verify_ward.py)

## 5. A bound on the whole odd thermal subspace

The same explicit $u$ also tests a putative supersymmetric continuum Hilbert space without choosing a supercurrent probe. For the sixteen spin signs use the common event that no translated box has at least $rR^4$ rare microboxes. The local cube spectrum is independent of seam signs since each internal seam is a vertex-sign coboundary. The deterministic localization implication used in §4 then guarantees $\operatorname{Re}D_W(0)>u$ on this event for **every** spin sign. Each spin's vacuum absolute law assigns probability at most $\eta$ to its complement. For the periodic massless case its normalization is positive: the thermal absolute law has a positive-Haar-measure good set, on which every spin Pfaffian has positive orientation by the common gap. Positivity of the thermal absolute normalization follows, for example, from the free central field in the stated real mass interval and continuity. These facts also cover all the other masses considered here.

Write $H=\gamma_5 D_W(m)$, $M=16$, $n=\lfloor(N-1)/2\rfloor$ and $v=(M-b)/(M+b)$. In the stated mass domain $0<b<M$, and on the common event $b^2\le H^2\le M^2$. If $x$ lies in this interval and $y=(2x-M^2-b^2)/(M^2-b^2)$, then
$$
 x=\frac{(M+b)^2}{4}(1+2v y+v^2),\qquad
 \log x=2\log((M+b)/2)+2\sum_{\substack{j\ge1\\\mathrm{Chebyshev\ degrees}}}
            (-1)^{j+1}v^j T_j(y)/j .
$$
Indeed for $y=\cos\theta$ take twice the real part of the logarithm series of $1+ve^{i\theta}$; $T_j(\cos\theta)=\cos(j\theta)$. The uniform remainder after degree $n$ is at most $2v^{n+1}/((n+1)(1-v))$. In the positive orientation the log vacuum Pfaffian is one quarter of the trace of $\log H^2$. Every included trace of a polynomial of degree $n$ in $H^2$ uses closed walks of length at most $2n<N$ and is identical for every seam sign on the same gauge field. Two truncation errors in dimension $12N^4$ therefore bound the absolute log ratio of good-field Pfaffians by
$$
 E_N=\frac{12N^4 v^{n+1}}{(n+1)(1-v)}
 \ \le\ \frac{24 M N^4}{Nb}\,e^{-Nb/M}. \tag{11}
$$
Here $2(n+1)\ge N$ and $\log v\le-2b/M$. The good integral for each sign is between $(1-\eta)$ times its absolute vacuum integral and that absolute integral. The full signed integral is bounded above by the absolute integral and below by $(1-2\eta)$ times it. Thus for spatially periodic spin, the ratio of the periodic-time to thermal-time partition functions is at least $(1-2\eta)e^{-E_N}$. Their exact transfer representations use the same positive factor and differ by insertion of fermion parity. [Thermal trace and spin signs](../wilson_local_gauge_marginal/README.md#5-spin-structures-and-the-odd-thermal-sector)

Let $p_-$ denote the thermal probability of the odd parity subspace, one half of one minus this partition ratio. Consequently
$$
 0\le p_-\le\eta+E_N/2 .
$$
At $g_N^2=K_0/\log N$ suppose $p_-\ge aN^{-p}$ along a sequence, for fixed $a>0$, $p\ge0$. Writing $[y]_+=\max(y,0)$ gives the operator-independent necessary condition
$$
 \limsup_{N\to\infty}
 \frac{N[m_N+g_N^2/146279772979200]_+}{\log N}
 \le 16(4+p) \tag{12}
$$
on that sequence within the stated mass domain. Otherwise (11) and the superpolynomial bound on $\eta$ contradict the assumed visibility. In particular a continuum finite-volume trace identification with a nonzero odd Gibbs weight would have $p=0$ here. If $N(m_N+u)/\log N\to+\infty$, every such odd weight instead vanishes. Identifying those traces with an interacting continuum theory remains a separate requirement.

At zero bare mass the full-probe harmonic contribution to the compact leading Ward ratio cancels at separated finite times: the zero-spatial propagator is $\gamma_0/2$, its time difference is zero, and the harmonic electric and magnetic second traces cancel in $c_2$. As a finite normalization check, independent evaluation of (4) at $N=12,18,24$ reproduced all three zero-mass full-probe values of $N\mathfrak m$ in [the pinned two-projection replay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5fb6e2d0d1bd3d41528131bc1309b7949ac/n1/research/team_20261124/b08/b08_verification.json) to absolute differences below $10^{-12}$. The fixed-size numerical comparison checks conventions; the proofs of (1)–(12) use the compact law.


## Exact extensive center-block conditioning (5 December 2026)

[The center-block theorem](center_block_conditioning.md) integrates an entire
set of `N^4/3` link-center signs through independent six-staple factors.
Every original Ward row, all clover leaves, every origin, the three sink
clocks and all Majorana cofactors remain. The original Wilson matrix does
not change on the orbit. The exact conditional six-row covariance and
every independent-history determinant contrast have a nonnegative variance
reduction; the actual signed mean is unchanged. Combining the block with
the existing four/sixteen all-origin masks preserves the exact Haar-null
control, using four/sixteen linear-volume passes instead of exponentially
many center assignments. The original cofactor evaluation remains a cost.

Human operator: Li Botao. Author: OpenAI ChatGPT GPT-6 Astra Pro
`/root/ward_research`; [distinct internal AI review](center_block_independent_review.md)
by `/root/acceptance_audit`. The author, reviewer and root separately ran
the exact replay. [Source manifest](center_block_sources.json),
[author receipt](center_block_conditioning_receipt.json),
[independent receipt](center_block_independent_replay.json), and
[root verification](center_block_root_verification.json) preserve their
actual scope. At periods 36,39,42 the finite center weights use exactly
`beta=4 log N` as rational powers of N. No unrestricted Haar integral or
physical negative sign is asserted by these finite checks.

Run `python3 -I -B verify_center_block_conditioning.py` in this directory.
B08.3.3 still requires the signed equilibrium margin for all required
cutoffs. The reviewed score remains `1012/25 = 40.48`.
