# The cost of a sparse excess of rough plaquettes

Li Botao with OpenAI Codex. Wilson–Majorana B08/C14 on the original thermal torus of the [running-mass event comparison][event]. Take $V=N^4$, $3\mid N$, $\beta=4\log N$, $m=-A/\beta$ with fixed $A>0$. Write $p_m$ for the oriented Pfaffian and $Z_m>0$ for its signed Haar integral with the Wilson weight. The total Wilson deficit is $E$. For $-1<c<1$ fix one plaquette orientation and let $B$ mean that at least $k$ plaquettes of that orientation have fundamental half-trace at most $c$. Suppose $k=o(V)$ and $k/[V\beta^{-5/2}(1+\log\beta)]\to\infty$. Then

$$
 \lim_{N\to\infty}\frac1{\beta k}
 \log\frac{\int_B |p_m|e^{-\beta E}dU}{Z_m}
 =
 \lim_{N\to\infty}\frac1{\beta k}
 \log\frac{\int_B H_t e^{-\beta E}dU}{Z_m}
 =-(1-c),\qquad t=|m|e^{-1/2}.                                    \tag{1}
$$

Here $H_t$ is the product of the singular magnitudes with one representative per skew pair, replacing every magnitude below $t$ by $t$. Equation (1) also holds for the union over the six orientations. The upper bound follows from the positive-mass face tilt in [the comparison][event]. Its logarithmic comparison cost divided by $\beta k$ tends to zero. The subset entropy per marked face is at most $\log(eV/k)=O(1+\log\beta)$, the seam error tends to zero, and the exceptional mass $e^{-V/2}$ in (1) of that reference needs a refinement when $\beta k$ is comparable to or larger than $V$.

For this last point keep the energy cutoff variable. The half-stiffness proof gives $\nu_+(E>C_0 V/\beta)\le\exp(CV-C_0 V/2)$. For sequences with $\beta k/V$ bounded, choose $C_0$ sufficiently large and fixed. For $\beta k/V\to\infty$ use the global fieldwise bound $H_t\le p_+$ and $\log(Z_{+|m|}/Z_m)\le C_A V/\beta=o(\beta k)$. Subsequence selection covers all sequences. Taking the tilt parameter $\lambda\downarrow0$ after the limit gives the upper coefficient $-(1-c)$ at every stated $k$.

## Deforming pairs of transverse sheets

Use the absolute-Pfaffian probability proportional to $|p_m|e^{-\beta E}dU$. Its [energy bound][endpoint] gives $\mathbb E E/V\le C/\beta$. Translation invariance bounds the mean deficit of each face by $C/\beta$, even for the physical temporal seam, which translates by a fermionic change of variables.

Write $\mu,\nu$ for the two coordinate directions of the target faces. Fix $0<\eta<1/2$, and choose $M=\lceil(1+\eta)k/(2N^2)\rceil$ pairs of sheets. At a chosen pair $(x_\mu,x_\nu)$ select the outgoing $\nu$-bond at every site as the other two coordinates vary. Each sheet contains $N^2$ selected bonds. Use distinct even values of $x_\mu$ among $0,2,\ldots,2\lfloor N/2\rfloor-2$ at each $x_\nu$. There are $N\lfloor N/2\rfloor$ choices. Each selected bond borders exactly two target faces, neither shared by another selected bond. Their total number is $2MN^2$; its ratio to $k$ tends to $1+\eta$ since $k/N^2\to\infty$.

Fix $0<\epsilon<(1+c)/4$. In each sheet partition its two transverse circles into intervals of lengths between $\ell$ and $2\ell$, with $\ell=\lfloor\beta^{1/4}\rfloor$. In each resulting rectangle transport a fixed fundamental $SU(2)$ rotation of half-trace $c-2\epsilon$ from its root along transverse coordinate-ordered paths. Denote its conjugate at the source of a selected bond by $h_x$. Multiply that bond on the left by $h_x$, allowing an additional independent left rotation of chord at most $\epsilon/4$ on each selected bond. Use the operator norm for fundamental chords. All axes and roots may be chosen before the integration. Each $h_x$ depends only on unselected transverse links. Conditional on those links and on the additional rotations, the transformation preserves product Haar.

A target face contains exactly one changed bond. Cyclicity and conjugation express its new half-trace as the half-trace of the product of a conjugate of $h_x$ or $h_x^{-1}$ with a conjugate of its old plaquette, up to a noise error at most $\epsilon/4$. Its difference from $c-2\epsilon$ is bounded by the old plaquette chord plus $\epsilon/4$. Since the squared fundamental chord equals twice the deficit, the expected fraction of target faces with old chord greater than $\epsilon$ is at most $C/(\beta\epsilon^2)$. The expected mean chord on all target faces is at most $C/\sqrt\beta$. With probability tending to one the exceptional fraction is below $\eta/(2(1+\eta))$ and the mean chord is at most $\epsilon$. On these inputs every noise choice gives at least $k$ rough faces. The increase on the target faces is at most $(1-c+4\epsilon)2MN^2$.

The other affected faces each have two selected bonds at adjacent transverse sites. If the transverse connecting link is $U_\sigma(x)$, the change of their half-trace before noise is bounded by
$\|h_x-U_\sigma(x)h_{x+\hat\sigma}U_\sigma(x)^{-1}\|$. Indeed the original plaquette acquires the left rotation and the transported inverse on its two ends. Inside a rectangle, moving the last transverse path step to its ordered position takes at most $2\ell$ transpositions. Each inserts a conjugate of one actual elementary plaquette or its inverse. Unitarity and the triangle inequality bound the expected mismatch by $C\ell/\sqrt\beta$. Across patch boundaries use the bound two, on a fraction at most $C/\ell$ of transverse edges. The number of these transverse faces, including the patch interiors, is $2MN^2$. Thus with probability tending to one their mean mismatch is at most $\epsilon$. Each noise changes a transverse face by at most an additional $\epsilon/2$. No other plaquette changes. On the intersection of these good input events, uniformly over all noises,

$$
 E(U')-E(U)\le (1-c+6\epsilon)2MN^2 .                                \tag{2}
$$

## Retaining the original Pfaffian through its zeros

As a function of one selected link, the original Pfaffian is a polynomial of uniformly bounded degree in its four real quaternion coordinates. Each entry of an adjoint link is quadratic. Every occurrence in a Pfaffian monomial uses a row at one of two incident sites, with twelve spin/color rows per site. Thus degree $48$ is a valid uniform upper bound.

For any such polynomial $f$ of degree at most $d$, its absolute value at any specified group element is bounded by $C_d r^{-2d}$ times the mean of $|f|$ on a chord neighborhood of radius $r$ about any other element, using the following explicit probability there. In stereographic coordinates use
$q(y)=((1-|y|^2)/(1+|y|^2),2y/(1+|y|^2))$. Multiply the center by $q(y)$ for $y$ uniform on the Euclidean ball $|y|\le r/2$, with $0<r\le1$. After multiplication by $(1+|y|^2)^d$ the function is a polynomial of degree at most $2d$. On the rescaled unit ball its coefficient norm is bounded by a constant times its absolute integral, by finite dimensionality and injectivity of restriction to an open ball. Scaling back multiplies this bound by at most $(2/r)^{2d}$. The same coefficient norm controls the supremum of the original rational function over all $y$, since every degree is at most $2d$ and the denominator is $(1+|y|^2)^d$. Continuity includes the omitted antipode. The constants are independent of the two group elements and of the polynomial coefficients.

Apply this estimate at each selected bond conditional on the starting field, with $r=\epsilon/4$. Left and right translations are orthogonal on the quaternion coordinates, so one can use a left noise with fixed distribution. Independence and successive integration give

$$
 \mathbb E_{\rm noise}|p_m(U')|
 \ge (C_{48}^{-1}r^{96})^{MN^2}|p_m(U)|.
$$

For every fixed noise, Haar preservation bounds the absolute-Pfaffian integral on $B$ from below by the transformed integral over good starting fields. Use (2), average in the noises, and divide by $Z_m$. The absolute partition dominates $Z_m$ and its good fraction tends to one. The logarithm of the noise price is bounded in magnitude by $C_\epsilon MN^2$. First take $N\to\infty$, then $\epsilon,\eta\downarrow0$. The lower coefficient is at least $-(1-c)$. Since $H_t\ge|p_m|$, this also proves the second equality of (1).

## A spatial slice in the signed thermal state

Fix a purely spatial orientation. Let $\Pi$ be multiplication by the indicator of at least $s$ such rough faces on one spatial slice. Use the positive [spatial-cut transfer][spatial] $T$ on the physical Hilbert space, with $Z_m=\operatorname{Tr}T^N$ in the common thermal units. This gauge-invariant multiplication commutes with the spatial half-density and has the stated Euclidean insertion. Its original signed one-slice expectation $p=\operatorname{Tr}(\Pi T^N)/Z_m$ is nonnegative. Hölder's inequality for trace ideals applied to $T^{1/2}\Pi T^{1/2}$ and $T^{N-1}$ gives

$$
 p^N\le \operatorname{Tr}[(T^{1/2}\Pi T^{1/2})^N]/Z_m .
$$

The right side is the original signed integral with the same spatial restriction on every slice. Its absolute value is bounded by the absolute-Pfaffian integral on at least $Ns$ rough faces of the chosen orientation in spacetime. If $s=o(N^3)$ and $s/[N^3\beta^{-5/2}(1+\log\beta)]\to\infty$, equation (1) gives

$$
 \limsup_{N\to\infty}\frac{\log p}{\beta s}\le -(1-c).                \tag{3}
$$

For bounded operators inserted at other clocks in the same spatial transfer, suppose there are $r\ge1$ unmarked steps on both sides of $\Pi$, with $2r\le N$. Group those steps as $T^r\Pi T^r$. Its Schatten norm of order $N/(2r)$ is bounded by $(\operatorname{Tr}\Pi T^N)^{2r/N}$. Indeed its nonzero spectrum equals that of $\Pi T^{2r}\Pi$ on the projected space. In an eigenbasis of this compression use scalar Jensen for the power $N/(2r)$ against the spectral measure of $T^{2r}$ in each vector. Sum the resulting diagonal entries of $T^N$. Applying trace Hölder to the other transfer intervals and the bounded operators gives an absolute signed correlation at most $p^{2r/N}$ times the product of their operator norms. For $r/N$ bounded below, (3) suppresses the contribution in the actual signed trace at speed $\beta s$. Its use for an electric clover crossing a transfer cut requires the corresponding placement and norm estimate. The signed two-history Ward determinant on typical configurations remains to be evaluated.

[event]: running_mass_event_comparison.md
[endpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pfaffian_pressure.md
[spatial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_gauge_matching.md
