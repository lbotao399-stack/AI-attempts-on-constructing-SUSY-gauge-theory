# Independent review of the Wilson electric-flux calculation

OpenAI Codex. The doubled-coupling, Bessel derivative, packed plaquette erasure and entropy arguments were submitted by the lead Codex calculation. The erasure comparison and resulting positive lower flux bound were also obtained independently in this review. Use the same signed canonical thermal Wilson law as [the magnetic comparison](../wilson_signed_magnetic_contact/pressure_review.md), $|m|\le1/2592$, $0<g\le1$, $\beta=4/g^2$, $N\ge3$, $V_s=N^3$, $V=N^4$. The physical transfer in kinetic-centered variables is $T=K^{1/2}vF_{\rm can}K^{1/2}$. Normalized powers of $T$ define the physical state. On one spatial bond let $Q$ be its probability distribution for the gauge-invariant Peter–Weyl representation label $l\ge0$ (spin $l/2$). All bonds in each direction are spatial translates. Write $c>0$ for the uniform comparison constant $Z_m\ge c^V Z_{\rm gauge}$ proved for the same canonical normalization. The upper bound for each absolute Pfaffian is $9^{6V}$. All averages of spectral multipliers below are expectations under the positive state $T^N/\operatorname{Tr}_{\rm phys}T^N$.

## Signed pressure and the upper bound

On a bond the eigenvalue of convolution by the normalized Haar kernel $W_x(U)=e^{-x(1-\operatorname{tr}U/2)}$ is $\lambda_l(x)=2e^{-x}I_{l+1}(x)/x>0$. Define $A_l=\log[\lambda_l(2\beta)/\lambda_l(\beta)]$. For its upper truncation $A_l^{(r)}=\min(A_l,r)$ the lower bound below gives $A_l^{(r)}\ge-2\log2$ when $r\ge0$. Sum this bounded multiplier over the $V_s$ bonds in one spatial direction. Its physical pressure along the tilt $e^{t\sum A^{(r)}/2}T e^{t\sum A^{(r)}/2}$ is convex in $t$ by Schatten interpolation, and its normalized derivative at zero is $V\mathbb E_Q A_l^{(r)}$. At $t=1$ change to the equivalent representation $M K^{(r)}M$, $M=(vF_{\rm can})^{1/2}$. Spectrally $K^{(r)}\le K_{2\beta}$ with only the selected orientation of time plaquettes changed. The variational eigenvalue bound applies on the common physical space. The resulting physical partition is at most $9^{6V}$ times the pure-gauge partition with that doubled coefficient, itself at most $9^{6V} Z_{\rm gauge}$ by the pointwise Wilson weight. The chord and monotone convergence give

$$
 \mathbb E_Q A_l\le D=\log(9^6/c).
$$

For $\nu=l+1$ the ratio $r_\nu(x)=I_{\nu+1}(x)/I_\nu(x)$ satisfies $r_\nu'=1-r_\nu^2-(2\nu+1)r_\nu/x$. The trial function $b_a=(\sqrt{x^2+a^2}-a)/x$ satisfies $1-b_a^2=2ab_a/x$ and $b_a'=a b_a/(x\sqrt{x^2+a^2})$. Its residual (derivative minus the Riccati right side) is negative for $a=\nu+1$, positive for $a=\nu+1/2$. Near zero, $r_\nu-b_{\nu+1}=x^3/[8(\nu+1)^3(\nu+2)]+O(x^5)$ and $r_\nu<b_{\nu+1/2}$ by their linear coefficients. First-crossing comparison proves the two bounds for every $x>0$. Since $x\partial_x\log\lambda_l=l-x+x r_\nu$, this gives

$$
 \sqrt{x^2+(l+2)^2}-x-2\ \le\ x\partial_x\log\lambda_l(x)\ \le\ \sqrt{x^2+(l+3/2)^2}-x-3/2.
$$

Write $F_x(k)=\sqrt{x^2+k^2}-x=k^2/(\sqrt{x^2+k^2}+x)$. For $\beta\le x\le2\beta$, $F_x(k)\ge F_\beta(k)/2$. Integrating the lower derivative bound with $dx/x$ gives

$$
 \mathbb E_Q F_\beta(l+2)\le4+2D/\log 2.
$$

## The signed temporal plaquette

Vary only the coupling $x$ of all plaquettes in plane $0i$, with mass and all other couplings fixed. In the compact integral, $V^{-1}\partial_x\log Z_m(x)$ is minus the signed expectation of $1-\operatorname{tr}U_{0i}/2$. In the kinetic-centered trace its value at $x=\beta$ is $\mathbb E_Q\partial_\beta\log\lambda_l(\beta)$. To differentiate, at fixed finite volume the sum of the differentiated kinetic square roots converges in trace norm locally in $x>0$: the series for $I_{l+1}(x)$ decays factorially in $l$ on compact positive intervals, the multiplicity is $(l+1)^2$, and the Riccati bounds show logarithmic derivatives grow at most linearly in $l$. Products over finitely many bonds and the bounded canonical multiplier preserve trace-norm differentiability. The two differentiated square roots each insert half the sum of log derivatives. Cyclicity and commutation of this sum with $K$ combine them; one can first cut off the representations and pass to the limit with the same summable bound. Therefore

$$
 \big|\langle1-\operatorname{tr}U_{0i}/2\rangle_m\big|\le\frac{C}{\beta},
 \qquad \langle1-\operatorname{tr}U_{0i}/2\rangle_m\le2/\beta.
$$

A positive lower bound for this signed plaquette does not follow from positivity of the physical spectral distribution: its inserted multiplier $-\partial_\beta\log\lambda_l$ changes sign with $l$.

## Erasure of selected time plaquettes

Fix a spatial direction $j\ne i$. On the cyclic $j$ coordinates choose $\lfloor N/2\rfloor$ nonadjacent positions, and take the direction-$i$ spatial bonds on their hyperplanes for every time step. Their plaquette density is at least $1/3$ in orientation $0i$. For each selected $0i$ plaquette use the unit $0ij$ cube on its positive $j$ side. Its opposite $0i$ face and its four transverse faces are all unselected. The lattice cube identity expresses the holonomy of the selected plaquette as a product of conjugates of the other five, possibly inverted, using parallel transport to a common vertex. Equivalently the complement of the face is a five-square cellular disk with the same boundary. For unit quaternions, $1-\operatorname{tr}U/2=|1-U|^2/2$, conjugation and inversion preserve $|1-U|$, and the product distance is bounded by the sum of the five distances. Squaring gives the energy of the selected face at most five times the sum on those faces. Each unselected face is used at most twice. Thus erasing every selected face leaves a pure Wilson action at least $1/11$ of the full isotropic action.

The pure partition with parameter $\beta/11$ in all six orientations is at most $11^{9V}Z_{\rm gauge}(\beta)$. Indeed the single-link convolution eigenvalue ratio $\lambda_l(\beta/B)/\lambda_l(\beta)$ at any fixed $B\ge1$ is maximal at $l=0$ by monotonicity of $r_\nu$ in its argument (its derivative is the variance in its tilted integral representation). Changing $s$ to $Bs$ in the radial Haar integral of $e^{-\beta s/B}$ shows $\lambda_0(\beta/B)/\lambda_0(\beta)\le B^{3/2}$. Scale one orientation at a time, choose a direction within that plane as pure-gauge transfer time, and compare simultaneously diagonal kinetic kernels; the other directional couplings are homogeneous and positive throughout. Each of the six steps costs at most $B^{3V/2}$. Hence the erased partition $Z_{\rm erase}$ is at most $11^{9V}Z_{\rm gauge}(\beta)$.

## Entropy comparison and lower flux scale

Let $\varphi(l)$ be any bounded real function. On each selected bond change its convolution multipliers to $e^{\varphi(l)}\lambda_l(\beta)$. The kernel $k_\varphi(U)$ is real and central, and satisfies

$$
 k_\varphi(U)=\sum_{l\ge0,\,\mathrm{irreps}}(l+1)\lambda_l(\beta)e^{\varphi(l)}\chi_l(U),\qquad
 |k_\varphi(U)|\le\sum_{l\ge0,\,\mathrm{irreps}}p_\beta(l)e^{\varphi(l)},\qquad
 p_\beta(l)=(l+1)^2\lambda_l(\beta).
$$

Here $\chi_l$ is the corresponding character, and $\sum_l p_\beta(l)=W_\beta(1)=1$ by absolute convergence of the character expansion. The modified convolution still has positive spectrum, so the physical trace is positive. The ordinary temporal coherent trace remains the same original Pfaffian times scalar plaquette kernels: replacing a scalar kernel in temporal gauge and reinserting the holonomy replaces just that plaquette weight. It is legitimate for $k_\varphi$ to have either sign pointwise when using its absolute upper bound. The rest of the compact integral is bounded by $9^{6V}Z_{\rm erase}$. Apply the convexity chord to the tilt on selected links and divide by their number in spacetime. Since the original state is translation invariant,

$$
 \mathbb E_Q\varphi\le\log\mathbb E_{p_\beta}e^\varphi + D_{\rm sel},\qquad
 D_{\rm sel}=3\log(9^6\,11^9/c).
$$

The bounded-function variational formula gives relative entropy $D_{\rm KL}(Q\Vert p_\beta)\le D_{\rm sel}$ on this countable label space. As $\lambda_l(\beta)\le\lambda_0(\beta)\le C\beta^{-3/2}$ by the character and radial Haar bounds, one obtains $p_\beta(l\le L)\le C[(L+1)/\sqrt\beta]^3$. For any event of reference probability $0<p<1$, binary entropy contraction implies $Q(\mathrm{event})\le(D_{\rm sel}+\log2)/\log(1/p)$. In particular $(l+1)/\sqrt\beta$ has uniformly vanishing lower-tail probability as its threshold decreases to zero.

An explicit uniform lower moment also follows directly from erasure. On the same selected set decrease its kinetic coupling to $\beta/L$, $L>1$. The altered scalar plaquette weights are at most one, so the erased pressure again gives $\mathbb E_Q\log[\lambda_l(\beta/L)/\lambda_l(\beta)]\le D_{\rm sel}$. To justify this chord for an unbounded-below logarithm, its upper bound is $\tfrac32\log L$, and the interpolation $K_\beta^{1-t}K_{\beta/L}^t$ for $0\le t\le1$ and its derivatives are trace class by the same factorial estimate. Equivalently apply one-sided Schatten interpolation and its trace derivative at zero. Since $F_x(k)\le(\beta/x)F_\beta(k)$ for $0<x\le\beta$, the Riccati upper bound, integrated in reverse, gives

$$
 \mathbb E_Q F_\beta(l+2)\ge\frac{(3/2)\log L-D_{\rm sel}}{L-1}>0
 \qquad\text{for fixed }L>e^{2D_{\rm sel}/3}.
$$

Together the bounds isolate a nonzero kinetic scale in the original signed thermal theory. They do not yet give a lower bound for the signed temporal plaquette or its separated correlations.

For the reference scaling limit let $S$ be the difference of independent Poisson variables of mean $\beta/2$. It has characteristic function $\exp[\beta(\cos t-1)]$ and probabilities $\Pr(S=n)=e^{-\beta}I_{|n|}(\beta)$. Under $p_\beta$, $(l+1)/\sqrt\beta$ is exactly the law of $|S|/\sqrt\beta$ after weighting by $S^2/\beta$. The central limit follows from the characteristic function; $\mathbb E S^4/\beta^2=3+1/\beta$ gives uniform integrability of the weight. The reference thus converges weakly to the Maxwell density $\sqrt{2/\pi}\,r^2e^{-r^2/2}dr$ on $r\ge0$. The binary entropy bound makes the scaled physical laws tight. Along any weakly convergent subsequence, the relative entropy against this Maxwell law is at most $D_{\rm sel}$, by the bounded-continuous variational formula and convergence of both measures. Every such physical subsequential law is absolutely continuous with respect to the displayed density.
