# The electric representation law in the weak-coupling-first limit

Use the even physical torus of side $N$, $V=N^4$, and a specified spatial bond in direction $i$. Its integer representation label is $l$, and its quadratic Casimir is $l(l+2)/4$. Measure this bond twice using the [midpoint law (15)](midpoint.md), which has labels $l,k$. In the order $g\downarrow0$ at fixed $N$, followed by $N\to\infty$, the two radii $(l+1)/\sqrt\beta,(k+1)/\sqrt\beta$ converge jointly, with all moments, to the lengths of two independent centered three-dimensional Gaussian vectors of covariance $I/2$. The finite-period connected correlation carries more information than this limiting independent law.

## Two rotations of the original kinetic kernel

For a real class angle $\theta=t/\sqrt\beta$ average a left translation on the marked bond over the conjugacy class of $\exp(2\theta T_3)$, with $T_3=-i\sigma_3/2$. On spin $l/2$ the multiplier is
$$
 \frac{\chi_{l/2}(\theta)}{l+1}
 =\frac{\operatorname{sinc}((l+1)t/\sqrt\beta)}
        {\operatorname{sinc}(t/\sqrt\beta)},\qquad
 \operatorname{sinc}(x)=\sin(x)/x,\quad \operatorname{sinc}(0)=1 .
$$
This gauge-invariant convolution commutes with the kinetic convolution. In a trace at two marked transitions separated by $d=N/2$, inserting the two multipliers weights the joint law (15). Cyclicity and $T=K^{1/2}vF K^{1/2}$ move each multiplier to its temporal Wilson plaquette without changing the fermion density. In the spacetime integral write that plaquette as $U_p=q_0 I+2q^j T_j$ in its color frame. The fundamental trace after translation gives the following factor, averaged in a uniform unit color direction $e$:
$$
 \exp\!\left[\beta(\cos\theta-1)q_0
             -\beta\sin\theta\,e\cdot q\right].
 \tag{18}
$$
Use independent directions for the two marks. The separate rotations make this expression independent of the local frames. For any distinct transitions the same insertion formula follows from the transfer product; only the equal arcs at the midpoint give (15)'s joint probability interpretation.

## Central flat calculation

In the central logarithmic annulus of [the compact residue](thermal_purity.md) the conditional limit of $\sqrt\beta q$ is the linearized curvature in units of $g$: the coefficient of $T_j$ in the small plaquette is $2q^j$ to first order, and $\sqrt\beta=2/g$. Write $u\in S^3$ for the unit direction of the four longitudinal constant rows and $n\in S^2$ for their color axis. Their distributions are uniform up to simultaneous sign, irrelevant here. In the longest-row chart the three angular coordinates have density proportional to $(1+|a|^2)^{-2}$, the radial projection of a cube face onto $S^3$. The six perpendicular constant modes map isomorphically to $(u\wedge u^\perp)\otimes n^\perp$, with Gaussian action $V|F|^2/2$ in the image. The mean-zero transverse modes are independent and Gaussian to this order. These facts follow from the [constant-row dilation and linearized curl calculation](../wilson_thermal_mass_root/local_review.md). The mixed Hessian vanishes by the zero sum of the mean-zero curl. Terms involving two perpendicular constant rows vanish after division by $g$ on $r=g^\lambda$, $0<\lambda<1/2$, since $g/r^2\to0$. The commutator remainder relative to its Lie bracket is bounded by a constant times $r$ there on bounded rescaled coordinates.

In the plane $(0,i)$ the constant part has covariance
$$
 B=\frac{u_0^2+u_i^2}{V}(I-nn^T)
$$
at either mark and between marks. For gauge momentum $p$, put $s_\mu(p)=4\sin^2(p_\mu/2)$ and $s(p)=\sum_{\mu\,\mathrm{axes}}s_\mu(p)$. The mean-zero part between times $0,d$ has covariance $D_d I$, with
$$
 D_d=\frac1V\sum_{\substack{p\ne0\\\mathrm{periodic\ momenta}}}
 \cos(dp_0)\frac{s_0(p)+s_i(p)}{s(p)},\qquad D_0=\frac{V-1}{2V}.
$$
Indeed the curl row has squared length $s_0+s_i$, annihilates longitudinal modes, and the transverse Gaussian covariance is $1/s$. Cubic four-dimensional symmetry gives the stated $D_0$.

At fixed $N$ each mark (18) tends conditionally to the exponential of $-t^2/2-t\, e\cdot F$, where $F$ here is the scaled centered Gaussian leaf curvature. This passage in the compact integral also holds for complex $t$ on bounded sets. From $|q|^2\le 2(1-q_0)$ and the Wilson exponent one can absorb each linear factor $C_t\sqrt\beta |q|$ into half the plaquette action plus a constant depending only on the parameter bound. The chart majorant for the weakened action still controls the core, regular flats and logarithmic endpoints as in the residue proof. The Pfaffian is smooth, with a common positive central value throughout the allowed mass interval at fixed $N$. Its central value cancels on division by $Z(N)$. Dominated analytic convergence permits differentiation at zero, also for the ordered product at a noncentral split. The constants for this passage may depend on $N$.

For two vector tests, independently average their directions. The conditional Gaussian integral in (18) gives the characteristic function of two independently rotated Gaussian vectors whose *unrotated* covariance blocks on the diagonal and off the diagonal are respectively
$$
 (1-D_0)I-B,\qquad -D_d I-B . \tag{19}
$$
Indeed the real class shift generates the ordinary exponential moment of the leaf curvature and multiplies it by the scalar Gaussian characteristic factor. On the full plaquette field space the mean-zero curl covariance is the orthogonal projection onto exact two-forms at nonzero momenta, and the constant covariance is a projection on the orthogonal constant modes. Restriction of their sum to the two distinct leaves is a positive contraction. Its complement is the covariance (19). At the midpoint the radii thus have a positive Gaussian mixture at fixed $N$ after the inner limit. The sinc denominators tend to one. Taking imaginary $t$ in (18), the absolute value of each mark is at most $\exp[\beta(\cosh(|t|/\sqrt\beta)-1)]$. Its integral costs at most the additional factor $Z_{\rm abs}/Z_1$, which tends to one at fixed $N$ by the same central domination. The resulting uniform inner limits of the hyperbolic-sine transforms, applied at twice any fixed positive arguments, control exponential moments of both radii. This justifies convergence of all polynomial moments in the ordered limit. At nonnegative mass the ratio of partitions here is exactly one for every $N,g$.

## The connected physical Casimir correlation

At a distinct time split let the connected correlation subtract the product of the one-point expectations in the same thermal state, in the stated time order. Each mark is now the operator with eigenvalue $l(l+2)/\beta$. Subtracting $1/\beta$ from $(l+1)^2/\beta$ does not affect this connected correlation. For $u$ uniform on $S^3$, the variable $u_0^2+u_i^2$ is uniform on $[0,1]$, as the ratio of one sum of two independent Gaussian squares to the sum of all four. Equation (19) and the Gaussian fourth moment give
$$
\begin{aligned}
 \lim_{g\downarrow0}\left\langle\frac{l(l+2)}{\beta}\right\rangle
 &=\frac32+\frac{1}{2V},\\
 \lim_{g\downarrow0}
 \left\langle
 \frac{l(l+2)}{\beta}(0)\,\frac{l(l+2)}{\beta}(d)
 \right\rangle_{\rm conn}
 &=6D_d^2+\frac{4D_d}{V}+\frac{5}{3V^2}
 =6\left(D_d+\frac1{3V}\right)^2+\frac1{V^2}.
 \tag{20}
\end{aligned}
$$
Explicitly, the variance of the conditional mean $3(1-D_0)-\operatorname{Tr}B$ is $1/(3V^2)$, and the conditional connected part is $2\operatorname{Tr}(D_d I+B)^2$. The two independent direction averages preserve squared radii. For unequal arcs (20) follows by the two scalar derivatives at each insertion. It uses the actual thermal trace there without a joint-probability assumption.

To evaluate the macroscopic separation let $d/N\to\tau\in(0,1)$. At nonzero spatial momentum $k$ define $E_\Delta$ by $2(\cosh E_\Delta-1)=\sum_{j\,\mathrm{spatial\ axes}}s_j(k)$. In the defining sum for $D_d$, write the Fourier multiplier as one minus $\sum_{j\ne i}s_j(k)/s(p)$, with $j$ spatial. The contribution at zero spatial momentum is $-1/V$ because the full zero mode was removed. Summing the periodic inverses in the time coordinate gives
$$
 VD_d=-1-\sum_{\substack{k\ne0\\\mathrm{spatial\ momenta}}}
 \frac{N\sum_{j\ne i\,\mathrm{spatial\ axes}}s_j(k)}{2\sinh E_\Delta}
 \frac{e^{-dE_\Delta}+e^{-(N-d)E_\Delta}}{1-e^{-N E_\Delta}} .
$$
This also proves $D_d\le-1/V$. For $x=2\pi h=Nk$ on the centered grid, with $h\in\mathbb Z^3$, each summand is dominated by $C_\tau |x|e^{-c_\tau |x|}$ using $E_\Delta\ge c|k|$. In the limit the prefactor becomes $(|x|^2-x_i^2)/(2|x|)$. Permutation symmetry of the integer lattice replaces it inside the sum by $|x|/3$. Consequently $D_d$ tends to zero, while $B$ has norm at most $1/V$. Equation (19) proves the independent Gaussian radii claim at the midpoint, including the component variance $1/2$.

At $d=N/2$ the ordered, macroscopically rescaled connected correlation in (20) is
$$
 \lim_{\substack{N\to\infty\\N\ \mathrm{even}}}
 N^8\lim_{g\downarrow0}
 \left\langle
 \frac{l(l+2)}{\beta}(0)\,\frac{l(l+2)}{\beta}(N/2)
 \right\rangle_{\rm conn}
 =
 1+6\left(\frac23+\frac13
 \sum_{\substack{h\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 \frac{2\pi|h|}{\sinh(\pi|h|)}\right)^2 .
 \tag{21}
$$
The right side is finite and strictly positive. This is a gauge-invariant electric-energy observable at half the torus period. Proving the corresponding limit at $g^2=K_0/\log N$, with the mass tuned by the supersymmetry identities, requires uniform control of the compact integral before the two limits can be combined.

The exact coefficient (21) is in $(68.006538588,68.006538590)$. For the enclosure group the sum by $j=\max_i|h_i|$. Each of the $24j^2+2$ terms is bounded by $14j e^{-\pi j}$ for $j\ge1$, using monotonicity of $x e^{-\pi x}$ for $x\ge1$. These shell majorants decrease by a factor at most $8e^{-\pi}<1/2$. Thus the tail beyond shell eleven is at most $28\cdot12(24\cdot12^2+2)e^{-12\pi}$. [Outward-rounded finite sum](verify_flux_current.py) · [Independent derivation](joint_law_review.md)

## A finite-coupling tail comparison

The imaginary-angle measurement has a positivity property in the original transfer even at signed mass. At a fixed imaginary class angle $i\theta$, $\theta>0$, write $f_l=\sinh((l+1)\theta)/[(l+1)\sinh\theta]$. It is positive, and a marked temporal kernel has absolute value at most the original kernel times $\exp[\beta(\cosh\theta-1)]$ by (18). Let $A$ be the transfer with this multiplier on the distinguished bond, in the spatially centered convention of [the time-replication proof](tube_review.md). It is a positive operator because its kinetic multipliers are positive. The factorial kinetic decay makes it trace class at fixed cutoff and coupling. Replicating this mark at every time gives
$$
 \frac{\operatorname{Tr}_{\rm phys} A^N}{Z_1}
 \le \exp[N\beta(\cosh\theta-1)]\,\min(Z_{\rm abs}/Z_1,Z_2/Z_1).
$$
For the first comparison take absolute values in the spacetime integral. For the second quantize in a spatial direction perpendicular to the distinguished bond. The product of the $N$ marked-to-original kernel ratios is a bounded, gauge-invariant spatial multiplication on one slice in this quantization. Its norm is at most the displayed exponential. Removing the fermion parity in the trace costs the additional antiperiodic spin partition $Z_2$, by the trace norm of its positive transfer. Schatten Hölder applied to the $N$ original slots, with either one or two slots marked, gives
$$
 \mathbb E_Q f_l\le e^{h+\beta(\cosh\theta-1)},\qquad
 \mathbb E_p(f_l f_k)\le e^{2h+2\beta(\cosh\theta-1)} .
 \tag{22}
$$
Here $h=N^{-1}\min\{\log(Z_{\rm abs}/Z_1),\log(Z_2/Z_1)\}$ is the original thermal cost and $p$ is the physical midpoint law. Both exponents use the time root of that cost.

For $A_0>0$ let $L=\lceil A_0\beta\rceil$ in the measurement $w$ of (15) and set $I(A_0)=A_0\operatorname{arsinh}(A_0)-\sqrt{1+A_0^2}+1$. For $j=1,2$, $l^j\mathbf 1_{l>L}\le C_{\theta,\delta} e^{-(\theta-\delta)L} f_l$ at any $0<\delta<\theta$, by absorbing the polynomial into $e^{\delta l}$. Take $\theta=\operatorname{arsinh}(A_0)$ in (22) and then $\delta$ sufficiently small. For each $\epsilon>0$ this proves uniformly in period and allowed mass
$$
 M(1)\le C_{A_0,\epsilon}\exp[h-\beta(I(A_0)-\epsilon)],\qquad
 M(1/2)\le C_{A_0,\epsilon}\exp[2h-2\beta(I(A_0)-\epsilon)] .
 \tag{23}
$$
For nonnegative mass $h=0$ at every period. At either mass sign $Z_{\rm abs}/Z_1\to1$ at fixed period, so the ordered upper decay rates are at most $-I(A_0)$ and $-2I(A_0)$, respectively. The critical finite-coupling cost in (22) is still undetermined.
