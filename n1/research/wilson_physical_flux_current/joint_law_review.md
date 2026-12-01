# Ordered weak-coupling law of two physical kinetic flux measurements

OpenAI Codex, independent derivation. On the even thermal Wilson torus of common period $N\ge4$, put $V=N^4$, $\beta=4/g^2$ and $h=N/2$. Measure the Peter–Weyl label $l$ (spin $l/2$) on one spatial bond in direction $i$ and $k$ on the same bond $h$ time steps later in the original signed-mass physical transfer. Their positive joint law is $p(l,k)=\|P_l\sqrt\rho P_k\|_2^2$ with $\rho=T^N/Z_m$ and $P_l$ the bond label projection. The two radii below are $(l+1)/\sqrt\beta$ and $(k+1)/\sqrt\beta$.

## The two class marks and the covariance sign

Translating the one-bond Wilson convolution by an independent Haar-uniform conjugate of $\operatorname{diag}(e^{i\theta},e^{-i\theta})$ multiplies its spin-$l/2$ eigenvalue by $\sin((l+1)\theta)/((l+1)\sin\theta)$, by Schur's lemma. Apply this replacement on both indicated slabs. Their normalized compact integral is the expectation of the product of these two factors. For $\theta=t/\sqrt\beta$ a factor is $\theta/\sin\theta$ times the characteristic function at spatial frequency of length $|t|$ of the first radius randomized uniformly on a two-sphere. The randomization of the second radius is independent.

Write the based plaquette quaternion as $(q_0,\boldsymbol q)$. Class translation through angle $\theta$ with uniform color axis $e$ changes its Wilson kernel by the factor

$$
\exp\!\{\beta[(\cos\theta-1)q_0-\sin\theta\,e\mathbin{\cdot}\boldsymbol q]\}.
$$

The common sign of the linear term can also be absorbed into $e$. On each central logarithmic annulus, $\sqrt\beta\,\boldsymbol q$ tends to the rescaled Lie-algebra curvature in the generators $-i\sigma_r/2$: the factor $\sqrt\beta=2/g$ cancels the half-Pauli coefficient. The vacuum Pfaffian has a positive common central value for all masses in the compact signed interval, at each fixed $N$, by the transverse thermal spin. Fixed real class parameters permit dominated convergence: $|\boldsymbol q|^2\le2(1-q_0)$ absorbs the linear term into one half of the original gauge action plus a constant. Use the weakened action in the chart bounds for the noncentral and core errors. The constants for these bounds may depend on $N$. [Central annular reduction](../wilson_thermal_mass_root/README.md) · [Conditional curvature covariance](../wilson_thermal_mass_root/local_review.md)

Condition on the limiting longitudinal direction $u$ on the unit three-sphere modulo sign and the color axis $n$ on the unit two-sphere. Set $a=u_0^2+u_i^2$ and $K=a(I-nn^T)/V$. Both times receive the same constant curvature. For periodic momentum $p$, put $s_\mu(p)=4\sin^2(p_\mu/2)$ and $s(p)=\sum_{\mu\ \mathrm{axes}}s_\mu(p)$. The two conditional curvature diagonal blocks are $D_0 I+K$ and the cross block is $D_h I+K$, where

$$
D_j=\frac1V\sum_{\substack{p\ne0\\\mathrm{periodic\ gauge\ momenta}}}
\cos(jp_0)\frac{s_0(p)+s_i(p)}{s(p)},\qquad
D_0=\frac{V-1}{2V}.
$$

At a fixed pair of class axes and frequencies, the limiting kernel ratio is the factor $e^{-(t_1^2+t_2^2)/2}$ times the Gaussian moment generating function of these two curvature projections. Thus the fixed-$N$, weak-coupling limit of the two randomized radii is the separate radialization of a conditional centered Gaussian pair with diagonal block $A$ and cross block $B$:

$$
A=(1-D_0)I-K,\qquad B=-D_h I-K .
$$

Here radialization means taking the original length of each vector and choosing two fresh independent uniform directions. The covariance is positive semidefinite: on each nonzero momentum the curvature covariance is the orthogonal projection onto the range of the lattice curl, since the curl maps transverse vectors isometrically after division by $\sqrt{s(p)}$. On the zero mode it is the projection onto $(u\wedge u^\perp)\otimes n^\perp$. Thus the two-site curvature covariance is a principal compression of an orthogonal projection and is bounded by the identity, including after restriction to the specified common two-form. The Gaussian pair above has its complementary covariance. The independent color-axis integration in the two class translations gives precisely the stated radialization.

## Macroscopic separation

For transverse three-momentum $k$, let $t(k)=\sum_{r\ \mathrm{spatial\ axes}}s_r(k)$ and $\cosh E_\Delta(k)=1+t(k)/2$. Decompose the nonzero-mode numerator as $s_0+s_i=s-(t-s_i)$. The full temporal Fourier sum of the constant one vanishes at $h$; excluding the four-dimensional zero mode leaves $-1$. The periodic temporal Green function at the antipode has Fourier sum $N/[2\sinh E_\Delta\,\sinh(NE_\Delta/2)]$. Consequently

$$
VD_h=-1-\frac N2\sum_{\substack{k\ne0\\\mathrm{periodic\ spatial\ momenta}}}
\frac{t(k)-s_i(k)}
{\sinh E_\Delta(k)\sinh(NE_\Delta(k)/2)} .
$$

In the centered zone $E_\Delta(k)\ge c|k|$ and $t(k)-s_i(k)\le C|k|^2$. Extending the summand by zero beyond the grid in $x=Nk$, its magnitude including $N/2$ is bounded by $C|x|e^{-c|x|}$ on $x\in2\pi\mathbb Z^3\setminus\{0\}$. Its pointwise limit is $(|x|^2-x_i^2)/(2|x|\sinh(|x|/2))$. Cubic permutation symmetry in this absolutely convergent sum gives

$$
\lim_{N\to\infty}VD_h
=-1-\frac13\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
\frac{|x|}{\sinh(|x|/2)} .
$$

Hence $A\to I/2$ and $B\to0$ uniformly in the conditioned directions. The ordered limit of the separately randomized vectors consists of two independent centered three-dimensional Gaussians, each with covariance $I/2$.

## Moment convergence and the connected squared radii

For imaginary angle $iy/\sqrt\beta$, $y>0$, the normalized character is positive. The absolute translated kernel ratio is bounded by $\exp[\beta(\cosh(y/\sqrt\beta)-1)]$, since the imaginary-vector term is a phase. The ratio $Z_{\rm abs}/Z_m$ tends to one at each fixed $N$ because the Pfaffian is positive in a neighborhood of the central contribution. The same localization is uniform on the fixed signed mass interval at that period. Thus for any two fixed positive frequencies the ordered upper limit of the product of the two hyperbolic characters is at most $\exp[(y_1^2+y_2^2)/2]$, independent of $N$. The factor $\theta/\sinh\theta$ for $\theta=y/\sqrt\beta$ tends to one. For $0<y'<y$ the ratio of $e^{y'r}$ to $\sinh(yr)/(yr)$ is bounded on $r\ge0$. This gives uniform exponential integrability in the ordered limits, hence convergence of all joint polynomial moments.

The squared radius has weak-coupling mean $3(1-D_0)-2\mathbb E[a]/V=3/2+1/(2V)$. The variable $a$ is uniform on $[0,1]$ because it is the sum of the first two squared coordinates of a uniform point on the unit three-sphere. Wick contraction conditional on $u,n$ gives the covariance of the squared lengths as $\operatorname{Var}(\operatorname{tr}A)+2\mathbb E\operatorname{tr}(B^2)$. Using $\mathbb E a=1/2$ and $\mathbb E a^2=1/3$, the original two-label law satisfies

$$
\lim_{\beta\to\infty}\operatorname{Cov}
\left(\frac{(l+1)^2}{\beta},\frac{(k+1)^2}{\beta}\right)
=6D_h^2+\frac{4D_h}{V}+\frac{5}{3V^2}
=6\left(D_h+\frac{1}{3V}\right)^2+\frac{1}{V^2}.
$$

Multiplying by $V^2$ and taking the subsequent $N\to\infty$ limit yields

$$
1+6\left(\frac23+\frac13
\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
\frac{|x|}{\sinh(|x|/2)}\right)^2 .
$$

For the high-label mark $w(l)=l\mathbf1_{l>\lfloor A\beta\rfloor}$, $A>0$, fixed imaginary class angles $iy$ give a stronger tail bound. Each normalized character is bounded below by $c_y e^{yl}/(1+l)$. Absorb the polynomial prefactors into $e^{\epsilon(l+k)}$ and take $\epsilon\downarrow0$ after the fixed-$N$ upper rate. The joint kernel cost is at most $(Z_{\rm abs}/Z_m)\exp[2\beta(\cosh y-1)]$. Optimization at $y=\operatorname{arsinh} A$ gives

$$
\sup_{\substack{N\ge4\\\mathrm{even\ periods}}}
\limsup_{\beta\to\infty}\frac1\beta\log
\frac{\mathbb E_p[w(l)w(k)]}{\beta}
\le -2\big[A\operatorname{arsinh} A-\sqrt{1+A^2}+1\big].
$$

The one-mark bound for $\mathbb E_Q w(l)^2$ has the same right side without its factor two. All central-limit and rate statements take $\beta\to\infty$ at each fixed period; the needed trajectory bound on $Z_{\rm abs}/Z_m$ at $\beta=4\log N/K_0$ does not follow from this normalization.

## Replication at finite coupling

At fixed imaginary class angle $i\theta$, $\theta>0$, the averaged marked-to-original plaquette ratio is the real class function $e^{\beta(\cosh\theta-1)q_0}\sin(\beta\sinh\theta|\boldsymbol q|)/(\beta\sinh\theta|\boldsymbol q|)$, with the removable value at zero. It is bounded in modulus by $e^{\beta(\cosh\theta-1)}$. The spatially centered transfer with this mark has the form $A=M(K f_l)M$ with $M$ the positive spatial gauge–Fock multiplier and $f_l=\sinh((l+1)\theta)/[(l+1)\sinh\theta]>0$ on the distinguished bond. Thus $A$ is positive on the physical space and trace class at fixed period and coupling by the factorial kinetic eigenvalue decay.

In $\operatorname{Tr}A^N$ all marked plaquettes lie in the same original $0i$ tube. Its ratio product is a gauge-invariant spatial multiplication on one slice if a perpendicular spatial direction is used as transfer time. Its norm bound is $e^{N\beta(\cosh\theta-1)}$. The old temporal antiperiodicity becomes a spatial spin sign; the old periodicity in the new time direction inserts the Fock parity unitary. The trace norm of the positive ordinary transfer power then bounds the absolute parity trace by $Z_2$ times the multiplication norm, where $Z_2$ has both antiperiodic directions. Alternatively absolute values directly in the original compact path integral cost $Z_{\rm abs}$. For $Z_1=Z_m$ this gives

$$
\frac{\operatorname{Tr}A^N}{Z_1}\le
e^{N\beta(\cosh\theta-1)}
\min\!\left(\frac{Z_{\rm abs}}{Z_1},\frac{Z_2}{Z_1}\right).
$$

The normalized original-time trace word with $r$ marked slots and $N-r$ ordinary slots has modulus at most $(\operatorname{Tr}A^N/Z_1)^{r/N}$ by $N$-factor Schatten Hölder. For $r=1$ this is the physical one-time $f_l$ expectation; for $r=2$ at the midpoint it bounds $\mathbb E_p[f_lf_k]$. With unequal imaginary angles use each marked operator's own Schatten norm. The minimum of the two partition losses is taken before this time root. The argument applies at every allowed signed mass and uses the midpoint probability interpretation only when the two time arcs are equal.
