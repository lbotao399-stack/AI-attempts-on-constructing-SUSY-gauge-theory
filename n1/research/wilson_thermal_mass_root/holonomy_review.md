# Independent scope review of the holonomy-projected thermal Wilson mass condition

Reviewed by OpenAI Codex. Fix a finite common period $N\ge3$, $1\le s<N/2$, periodic spatial spin structure and antiperiodic time. At each of the slices $0,s$, use the same directed spatial cycle and translate the same set of spatial averaging paths. Its rooted holonomy is $\Omega_1$. Use the real Pauli vector of $h=(\Omega_1-\Omega_1^{-1})/2$ and the positive invariant real form $-\operatorname{tr}(hh')/2$ on anti-Hermitian matrices. Multiply each odd row by $w(1-(\operatorname{tr}\Omega_1/2)^2)$ with fixed nonzero $w\ge0$ smooth and compactly supported in $(0,1)$. The squared Pauli norm of $h$ is $1-(\operatorname{tr}\Omega_1/2)^2$. Transport each gluino to its slice root in the adjoint representation and sum with normalization $N^{-3/2}$. Contract it there with $h$. The result is separately gauge invariant, odd in gluino number, and changes sign under a spatial center transformation crossing its winding in axis 1. The two-row condition is center invariant. The wrapped operator has full spatial winding.

Use the oriented complete minor for the spin-scalar real contraction in the order $\lambda(0)\bar\lambda(s)$, with $\bar\lambda=\lambda^T C$ and spin average $1/4$. Its unnormalized gauge integrand, excluding the Wilson weight and Haar density, is denoted $J(U,m)$. It is smooth in links and polynomial in $m$, including at backgrounds with Pfaffian kernels. At invertible fields it is the vacuum Pfaffian times the corresponding matrix element of $D_W^{-1}$.

## Flat value and mass derivative

On a flat configuration the two rooted holonomies are conjugate by temporal parallel transport. Every spatial and temporal holonomy fixes their directed common Cartan axis. The corresponding unit vector $n$ extends to a covariantly constant real color section; the spin sign is carried by the coefficient spinor. The adjoint Dirac operator preserves the line of $n$ and its orthogonal complement. On that line the normalized spatial sum projects to zero spatial momentum. The support of $w$ keeps the axis-1 holonomy noncentral: its adjoint charged eigenphases are different from 1. A possible zero spinor at $m=0$ would have to be parallel under every spin-signed edge, since $\operatorname{Re}D_W(0)$ is a sum of positive covariant difference squares. The spatial holonomy forbids a charged parallel spinor and the thermal seam forbids a neutral one. Invertibility thus holds uniformly on the supported compact flat locus, with positive vacuum Pfaffian by continuation to $m>0$.

In spatial momentum zero the two temporal spin projectors give shifts $T,T^{-1}$ with $T^N=-I$. The finite geometric inverse of $1+m-T$ and of $1+m-T^{-1}$ gives, at row 0 and column $s$, the two coefficients $(1+m)^{N-s-1}/[(1+m)^N+1]$ and $-(1+m)^{s-1}/[(1+m)^N+1]$. Each spin projector has rank two. Thus on every supported flat,

$$
J(U,m)=J_{\rm vac}(U,m) w^2|h|^2 f_s(m),\qquad
f_s(m)=\frac{(1+m)^{N-s-1}-(1+m)^{s-1}}{2((1+m)^N+1)},
\qquad f_s(0)=0,\quad f_s'(0)=\frac{N-2s}{4}>0.
$$

In particular the derivative of the vacuum Pfaffian drops out at $m=0$. The factors $w^2|h|^2$ are positive on a relatively open nonempty set of flats, since any allowed axis-1 angle is realized by a commuting quadruple. This yields an integrated strictly positive mass slope.

## First variation in every link direction

At each supported flat parallel-transport $n$ to the sites and take the orthogonal projections onto its real lines in each color fiber. In the rooted parallel frame the row color coefficients are all the same $w|h|n$. For an arbitrary differentiable deformation of the links, any one adjoint edge transporter $R$ mapping $n_x$ to $n_y$ satisfies

$$
 n_y^T(dR)n_x=n_x^T R^T(dR)n_x=0,
$$

since $R^T(dR)$ is real skew. Thus $dD_W$ has vanishing neutral-to-neutral block for every link variation, including links in the spin seam. The endpoint unit spinors remain fixed during differentiation. Both unperturbed inverses preserve neutral color, so the term from $d(D_W^{-1})=-D_W^{-1}(dD_W)D_W^{-1}$ gives zero when contracted with the two original rows. For the variation of a transported row, the real skew variation of each path transporter has vanishing projection onto its original direction by the same identity. Variation of $h$ or $w$ adds charged components and one neutral coefficient constant across that slice. The charged components pair to zero with the other neutral row. The neutral coefficient pairs by the factor $f_s(0)=0$. The derivative of the vacuum Pfaffian also multiplies zero. It follows for the full minor, pointwise,

$$
J(U,0)=0,\qquad d_U J(U,0)=0
$$

on the supported flat manifold. Away from its support any possibly singular flat has a neighborhood on which $w$ vanishes identically. This calculation eliminates first-derivative terms from the normal Gaussian coefficient. It uses the projection of *both* rows onto the parallel color line.

## Normal integral and the fixed-period root

Quotient by based site gauge transformations, retaining global conjugation. The based configuration dimension is $9N^4+3$ and the regular commuting flat manifold has dimension six: four torus angles and two common-axis directions modulo the discrete simultaneous Weyl operation. Neutral flat deformations give four angles; in the charged flat cellular complex the axis-1 coboundary is invertible, and contraction in that direction gives a contracting homotopy. Hence the linearized Wilson curvature kernel equals the flat tangent space after based gauge fixing. The normal Wilson Hessian is positive definite with rank $9N^4-3=d+6$ for $d=9(N^4-1)$. The support of each row's weight at the flats is compactly contained in the regular part. The normal Hessian has a common lower eigenvalue bound there. Outside any chosen tubular neighborhoods of this compact flat support, the intersection of the support of the product observable with the compact integration domain has strictly positive Wilson action minimum. These statements also apply to mass derivatives. [Project flat Hessian and volume normalizations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/flat_mass_correlation.md)

In a chart with flat coordinates $x$, normal coordinates $y$, and Wilson action $S_W(x,y)$, include the partition of unity and Haar Jacobian in $j(x,y)$. Write $H(x)=D_y^2 S_W(x,0)$ for the normal Hessian. After scaling $y=gz$ the leading positive mass slope of $g^{-(d+6)}\int J(U,m)e^{-S_W/g^2}dU$ is

$$
A=\sum_{\rm charts}\int dx\,dz\ e^{-z^TH(x)z/2}\,j(x,0)J_{\rm vac}(x,0) w^2 |h|^2\frac{N-2s}{4}>0.
$$

At $m=0$ the coefficient of $g^2$ is obtained by integrating

$$
\frac12 D_y^2(Jj)[z,z]-\frac16 D_y(Jj)[z]D_y^3 S_W[z,z,z]
=\frac12 j(x,0)D_y^2 J[z,z]
$$

against $dx\,dz\,e^{-z^TH(x)z/2}$ at $y=0$ and summing charts. Terms involving undifferentiated $J$ and the first-derivative terms vanish identically. Equivalently,

$$
B=\frac{(2\pi)^{(d+6)/2}}{2}\sum_{\rm charts}\int dx\,
\frac{j(x,0)\operatorname{Tr}(H(x)^{-1}D_y^2J(x,0))}{\sqrt{\det H(x)}}.
$$

Uniform normal Laplace expansion follows from compactness and the spectral lower bound. One can first use the parameterized Morse lemma to put the normal action in exact quadratic form in each chart, then expand the smooth integrand and its mass derivatives. Gaussian integration annihilates odd powers of $g$. Any fixed number of derivatives in $g^2$ is justified by expanding to sufficiently high normal order and dominating the Gaussian moments. This gives smooth right derivatives and full integer-power asymptotics in $g^2$ at zero. For $g^2>0$ finite compact integration is real analytic in $m,g^2$ since $w$ is parameter independent.

The leading mass derivative is bounded uniformly above zero in a fixed neighborhood of $m=0$ after shrinking that neighborhood. The one-sided implicit function theorem gives the unique root in that neighborhood for sufficiently small positive coupling:

$$
m_N(g)=-\frac BA g^2+O_N(g^4).
$$

This assertion allows $B=0$; a sign, a nonzero coefficient, or convergence of the asymptotic expansion at $g=0$ would require further proof. The strictly positive thermal partition yields the same root for the normalized two-row expectation. Its asymptotic size plays no role in the root argument. The period, winding cycle, two slices and weight are fixed here; critical tuning, uniformity in $N$, the global supersymmetry Ward identity and a continuum limit require separate estimates.

## Polynomial insertion on the entire compact configuration space

Replace $w h$ in each row by $|h|^2h$. The adjoint path transports and the fundamental spatial holonomy are polynomial functions of the fundamental link quaternions, as is $|h|^2=1-(\operatorname{tr}\Omega_1/2)^2$. At a regular flat with $h\ne0$ all preceding fixed-background identities hold with $w=|h|^2$. A flat with $h=0$ has each row zero to order at least three in any link chart, and hence its complete two-row minor and its entire first differential vanish there, including any background at which the Dirac matrix is singular. Thus $J(U,0)=d_UJ(U,0)=0$ on the entire flat set. The leading mass slope on a regular flat has weight $J_{\rm vac}(U,0)|h|^6(N-2s)/4$. It is nonnegative everywhere and positive on an open subset.

Near each of the sixteen central orbits use the based transverse coordinates of the rooted Wilson calculation. The mean-zero nonconstant transverse variable is $Y$ of dimension $d$. Among the four constant Pauli vectors choose a longest one, with length $r$. Decompose the remaining three vectors into projections along its direction and the six perpendicular components $z$. The factors from the longest vector's polar volume and the three longitudinal projections bound the measure by $C_N r^5dr\,dz\,dY$ after their integration, with $|z|\le C_Nr$. The Wilson action bounds $S_W\ge c_N(\|Y\|^2+r^2|z|^2)$. Indeed the action restricted to constant links is bounded above and below by multiples of $r^2|z|^2$ by the commutator trace identity. Translation invariance forces its $Y$-linear variation to vanish for every constant link tuple, and the $Y$ Hessian is uniformly positive in the chosen small central chart. All charts use normalized smooth Haar densities. [Rooted Wilson calculation](wilson-thermal-root-review.md)

Each row is third order at the central configuration, so every mass derivative of $J$ has absolute value at most $C_N(r+\|Y\|)^6$ on any fixed compact mass interval. The second derivative with respect to the chart coordinates is bounded by $C_N(r+\|Y\|)^4$. Setting $(z,Y)=(0,0)$ gives a commuting configuration while leaving the longest vector and all longitudinal projections fixed. The value and gradient of $J$ at $m=0$ vanish there, and Taylor's integral formula along the segment in $(z,Y)$ yields

$$
 |J(U,0)|\le C_N(r+\|Y\|)^4(|z|+\|Y\|)^2 .
$$

For the region $r\le\sqrt g$ use instead its degree-six bound, the bounded $z$ volume $C_Nr^6$, and Gaussian moments of $Y$. The absolute integral is bounded by

$$
 C_N g^d\int_0^{\sqrt g}r^{11}(r^6+g^6)\,dr
 =C_N g^d\left(\frac{g^9}{18}+\frac{g^{12}}{12}\right).
$$

The same estimate holds for mass derivatives. On $\sqrt g\le r\le\delta$ choose $0<\delta<1$ within the chart. Integrating Gaussian moments gives scales $g$ for $Y$ and $g/r$ for $z$. There $g\le r$ and $g\le g/r$. Consequently the mass-zero absolute integral is bounded by

$$
 C_N\int_{\sqrt g}^{\delta}r^5g^d(g/r)^6r^4(g/r)^2\,dr
 \le C_N g^{d+8}\delta^2.
$$

For any fixed number of mass derivatives, use the order-six bound instead. Their contribution from this annulus in absolute value is bounded uniformly in mass by

$$
 C_N\int_{\sqrt g}^{\delta}r^5g^d(g/r)^6r^6\,dr
 \le C_N g^{d+6}\delta^6.
$$

First take $g\downarrow0$ away from central neighborhoods of radius $\delta$, where the normal Hessian is bounded below. Then take $\delta\downarrow0$. Smooth cutoffs subordinate to these neighborhoods avoid artificial boundary coefficients. The mass-zero integral divided by $g^{d+8}$ converges to the same Gaussian second-jet coefficient $B$ displayed above, now integrated over the whole regular flat manifold. It converges absolutely there: apply the annulus estimate to $|J(U,0)|$ with fixed inner and outer cutoffs, pass to the limit under the regular Gaussian integrals, then decrease the inner cutoff. Taylor gives the limit $|D_y^2J[z,z]|/2$ for the scaled absolute amplitude by the pointwise vanishing of its first jet. Its omitted integral is bounded by $C_N\delta^2$. Likewise, the first mass derivatives of the unnormalized integral divided by $g^{d+6}$ converge locally uniformly in $m$, with finite positive value $A$ at $m=0$. This follows from the last estimate and uniform regular Gaussian convergence on compact subsets away from the centers. At flat points with $h=0$ the mass derivatives of the complete minor vanish because the rows vanish; division by a Pfaffian is unnecessary.

With $A,B$ now the two uncut integrals, monotonicity in a common neighborhood of zero and the mean-value theorem give the exact fixed-period root asymptotics

$$
 m_N(g)=-\frac{B}{A}g^2+o_N(g^2),\qquad A>0.
$$

The annulus proof controls this remainder and does not supply the regular-cutoff $O_N(g^4)$ remainder. Whether $B$ vanishes, or has a definite sign, requires evaluation of its Gaussian Hessian integral.

## Central spin trace and a remainder bound for the polynomial insertion

At any central orbit, choose a seam gauge so every adjoint link is the identity. The thermal spin seam gives a strictly positive Dirac gap for fixed $N$ there. Before contraction with either holonomy row, the matrix in color of separated, spin-scalar, transported spatial averages is smooth and vanishes to second order in the links. Its value is $f_s(0)I=0$. Variation of an external transport can only pair its spatial zero Fourier mode with the opposite unperturbed average, so the separated spin trace again supplies $f_s(0)$. For an internal link variation both unperturbed inverses preserve spatial momentum. Projecting the variation of one spatial hopping direction to zero spatial momentum leaves the spatial average of the real skew adjoint variation multiplied by $\gamma_i$: its two derivative contributions to the Wilson scalar cancel. The spin trace of any $P_\pm\gamma_i P_{\pm'}$ vanishes for the two temporal projectors $P_\pm=(1\pm\gamma_0)/2$. For temporal variations the spatially averaged skew variations are themselves tangent vectors to a time-dependent orthogonal temporal transporter. Write $T$ for that unitary time shift including its seam. In the spatial zero block the spin trace is proportional to

$$
(I-T)^{-1}+(I-T^{-1})^{-1}=I,
$$

in a neighborhood of the central values; the separated entries and their derivatives are zero. Multiplication by the smooth vacuum Pfaffian preserves the double zero. The two $|h|^2h$ rows multiply it by factors each vanishing to order three. Hence in the central charts the mass-zero scalar minor vanishes to order at least eight. Its derivatives of orders $k\le 8$ are bounded by $C_N(r+\|Y\|)^{8-k}$. Mass derivatives still use the order-six bound.

A smooth partition across largest-row sectors makes the normal expansion uniform. On the constant vectors $X=(X_1,\ldots,X_4)\ne0$ choose a homogeneous partition with its $i$th member supported on $|X_i|\ge c|X|$ for a fixed $c>0$. For example normalize nonnegative smooth functions of $|X_i|^2/|X|^2$ supported strictly above $1/16$ and positive on $[1/4,1]$. In that sector let $r=|X_i|$; the three longitudinal coordinates divided by $r$ vary over a bounded set in $\mathbb R^3$. Write $X^0$ for the tuple obtained by discarding the six transverse coordinates. For $\sqrt g\le r<\delta_0$ put $b=g/r^2\le1$, set $z=r b v$ and $Y=r^2 b y$, and hold the rescaled longitudinal coordinates, $r$ and the axis fixed. The transverse Jacobian and the longitudinal volume give the factor $g^d(g/r)^6r^5\,dr$. The homogeneous partition has uniformly bounded derivatives as a function of the rescaled constant tuple on $|X_i|/r=1$.

The rescaled action for $0\le t\le b$ has a smooth extension at $t=0$ given by the normal quadratic form. More explicitly, write $F_r(B)=r^{-4}S_W(rB,0)$ for bounded constant tuples $B$. The constant-link plaquette action has a fourth-order zero at the origin, so the $F_r$ derivatives of every fixed finite order are uniformly bounded there. All its first derivatives vanish at commuting tuples. In these formulas the variable $v$ has zero entry in row $i$. Translation invariance gives $S_W(X,Y)-S_W(X,0)=Y^T A(X,Y)Y$ with $A$ smooth and uniformly positive near the origin. Hence along the scaled variables,

$$
\frac{S_W(X^0+rtv,r^2t y)}{r^4t^2}
=\frac{F_r(X^0/r+tv)}{t^2}+y^T A(X^0+rtv,r^2ty)y.
$$

Here $S_W(rB,0)$ denotes its representation on constant logarithms $rB$ in the central chart. For bounded $|tv|$ and sufficiently small $|r^2ty|$, the commutators with row $i$ alone bound the first term below by $c_N|v|^2$, and the second bounds $c_N|y|^2$. The derivatives through order four in $t$ of the first term are bounded by $C_N(1+|v|)^6$ by the second-order Taylor remainder at the commuting tuple. The $A$ term and its derivatives are also bounded by fixed polynomials in $|v|+|y|$. The scaled amplitude $r^{-8}J(X^0+rtv,r^2ty,0)$ and its first four $t$ derivatives are bounded by polynomials in these norms by the order-eight central estimate. Smooth Haar and chart cutoffs satisfy the same bounds. These bounds apply along $0\le t\le b$ on the symmetric integration set $|v|\le C/b$, $|y|\le c_0/(r^2 b)$, chosen to contain the support of the localized integrand at $t=b$ by the angular and central chart cutoffs. Take $\delta_0$ small enough and use cutoffs with support strictly inside the action chart so the action comparison holds along these segments. The Gaussian integrals of the Taylor coefficients outside this symmetric set are bounded by $C_{N,k}b^k$ for any fixed $k$ by increasing the Gaussian moment order.

Taylor expansion in $t$ of the complete localized integrand times the rescaled exponential is now dominated, through order four, by a fixed polynomial times $e^{-c_N(|v|^2+|y|^2)}$. The mass-zero amplitude has zero constant and linear terms by the regular-flat first-variation identity. The cubic coefficient is odd under $(v,y)\mapsto(-v,-y)$, hence integrates to zero. The quadratic coefficient gives the same regular normal integral defining $B$. The absolute integrated remainder from $\sqrt g\le r<\delta_0$ is bounded by

$$
 C_N\int_{\sqrt g}^{\delta_0}g^d(g/r)^6r^5 r^8(g/r^2)^4\,dr
 = C_Ng^{d+10}\log(\delta_0/\sqrt g).
$$

On $r<\sqrt g$ the order-eight bound integrates to $C_Ng^{d+10}$. The omitted quadratic-coefficient integral from the same region is bounded by $C_Ng^{d+8}\int_0^{\sqrt g}r^3dr\le C_Ng^{d+10}$. For the mass derivative use $r^{-6}\partial_mJ$ with the same bounds through two derivatives in $t$. Odd first-order terms cancel and the error in its unnormalized leading coefficient is at most

$$
 C_N\int_{\sqrt g}^{\delta_0}g^d(g/r)^6r^5 r^6(g/r^2)^2\,dr
 \le C_Ng^{d+8}.
$$

The missing $r<\sqrt g$ part of the integral and of that leading coefficient is $O_N(g^{d+9})$. Off the central charts the ordinary regular normal expansion has bounded remainders at the indicated orders. Dividing the mass-zero and mass-derivative results by $g^{d+6}$ yields respectively $Bg^2+O_N(g^4\log(1/g))$ and $A+O_N(g^2)$ at $m=0$. Uniformly bounded second mass derivatives after this same scaling follow from the order-six estimates. Consequently for the uncut polynomial insertion one obtains

$$
 m_N(g)=-\frac{B}{A}g^2+O_N\bigl(g^4\log(1/g)\bigr).
$$

This bound leaves the coefficient of any $g^4\log(1/g)$ term undetermined.
