# Integrating later angular factors in the conditional Wilson density

Issue 149, Wilson–Majorana B08/C14. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. The [original four-dimensional angular estimate](all_period_angular_ward.md) holds with $u=77/100$, and the [spatial flag common to arbitrary temporal assignments](../reviews/conditional_angular_forest.md) holds with $u_{\rm spatial}=319/1000$. In particular with $\beta=4\log N/K$ at fixed $K>0$,
$$
\begin{array}{c|cc}
m&-12/(25\beta)&12/(25\beta)\\\hline
\displaystyle\liminf_N\beta\log(\Lambda_+/\Lambda_-)
  \text{ is at least}&29/100&5/4\\
\displaystyle\limsup_N\frac\beta N\log[(|P(N/3)|+|\widehat\delta(N/3)|)/Z_N^2]
  \text{ is at most}&-29/150&-5/6 .
\end{array}                                                         \tag{1}
$$
The first row covers all spatial periods; the second covers all $3\mid N$ and the original two independent signed histories. The same upper exponents hold for the full two-plane Wronskian. The [nonnegative-mass parity theorem](all_spatial_periods_gap.md) gives a further ground-gap improvement at the positive endpoint.

## A conditional mean retaining every later test

Keep the local order and the heavy spatial or spacetime axis of the [two-endpoint argument](ward_link_stars.md). In the integral over a fixed set of sphere directions, each angular factor is strictly positive at finite $\beta$. When removing one target factor, form the conditional probability proportional to the original forced Wilson law times *all* other as-yet-unpeeled factors, including the heavy ones. Earlier factors have already been removed. A uniform upper bound on this conditional mean says precisely that integrating the target times all later factors costs that bound times the integral with only the later factors. It therefore iterates in the original order.

For a single later link with angular weight $\lambda_e$ and endpoints $n,n'$ on the unit sphere, its log factor is $-\lambda_e\beta|n-R(U)n'|^2$. Under left or right quaternion rotation through adjoint angle $s\theta$ the dot product $n\cdot R(U)n'$ is a constant plus a sinusoid of amplitude at most one. Its log factor consequently has second derivative at least $-2\beta\lambda_e s^2$, at every angle and every configuration. In the units of the four-times-Hessian cost from the two-endpoint proof this is an added price $8\lambda_e s^2$. Include this curvature in the radial logarithmic convexity proof, along with the Wilson curvature. Only the original positive forced fermion factor is frozen on the initial fiber using its bounded linkwise logarithmic derivative. The comparison with the reference radial Gaussian is thus valid in this conditional probability even when some of the later angular factors are themselves being varied.

Work at the target $Q:x\to y$ with light orientation $\mu$. Its three perpendicular axes are ordered by previously peeled light orientations, then later light orientations, then the heavy angular axis; for $p=3$ the last of the three is the temporal axis with both endpoint speeds zero. Use the same speeds $a_i$ on the two signed arms of perpendicular axis $i$ at $x$; at $y$ use the opposite rotation with these same speeds and generator $Y=Q^*XQ$. The previously peeled outer collinear arm at $x$ has speed $u_x=(\sum_i a_i)/3$; the later collinear arm at $y$ has speed $u_y=2\sum_i a_i/(6+8\lambda)$ in the far-end rotation. Its test costs at most $8\lambda u_y^2$. The six parallel helpers at $x\pm\hat i$ are all spatial links when temporal links are fixed. In axis $i$ the negative helper has been peeled and the positive one is later. Rotate each parallel helper about the conjugate generator in [the central plaquette identity](ward_link_stars.md#elementary-wilson-curvatures). All targets retained for this bound lie at least two sites inside the open rectangle. All individual Haar changes are triangular in the initial target and then the initial side links; their generators are constant along the corresponding rotations.

For a fixed signed perpendicular arm of speed $a_i$, the target plaquette costs $(1-2a_i-c)^2$ when its parallel helper rotates by $c$. The helper's other five plaquettes cost $5c^2$. If its own test is later, add $8\lambda c^2$; if already peeled, add zero. Missing factors only reduce this upper price. Minimization gives $c=(1-2a_i)/6$ on the negative helper and $c=(1-2a_i)/(6+8\lambda)$ on the positive helper. Their combined contribution is
$$
 \left(\frac56+\frac{5+8\lambda}{6+8\lambda}\right)(1-2a_i)^2.
$$
At either target endpoint two noncollinear outward arms have Wilson cost equal to their squared speed difference. Every cross-axis pair of perpendicular axes has four such faces at each endpoint, and there are two faces per axial direction at each of the two collinear arms. The reweighted tests on perpendicular arms have four copies per axis, with speeds $a_i$; their weights are zero for earlier axes, $\lambda$ for later light axes, and $r\lambda$ for the heavy axis. Thus at the $j$th step, $j$ counting the number of previous orientations, the upper curvature price is
$$
\begin{aligned}
 C_j={}&\left(\frac56+\frac{5+8\lambda}{6+8\lambda}\right)
                 \sum_{i\;\mathrm{perpendicular\ axes}}(1-2a_i)^2
       +8\sum_{i<k\;\mathrm{perpendicular\ axes}}(a_i-a_k)^2\\
     &+2\sum_{i\;\mathrm{perpendicular\ axes}}[(a_i-u_x)^2+(a_i-u_y)^2]
       +8\lambda u_y^2
       +32\lambda\left(\sum_{i\;\mathrm{later\ light\ axes}}a_i^2+
                                          r a_{\rm heavy}^2\right).
\end{aligned}                                                        \tag{2}
$$
For $p=3$ the fixed temporal arms cannot rotate and are assigned $a_i=0$ here. A possible light factor already removed because of the boundary or the high-set restriction can always be overestimated at its later price. Formula (2) accounts for every moving Wilson plaquette by the same local two-star geometry, now including the far collinear arm and the positive as well as negative parallel helpers. The far collinear arm has six faces with the far perpendicular arms; it shares none of the six target plaquettes or the other parallel-helper faces.

By the [radial conditional inequality (1)](angular_wilson_chains.md#the-marginal-angular-law-of-adjacent-parallel-bonds) the target costs at most $C_j/(C_j+8\lambda)+o(1)$ uniformly on this conditional measure, since its complete angular-plus-Wilson Hessian is bounded below by $-\beta C_j/4$. After every light factor has been removed the remaining integral contains just the original forced measure and the heavy-line factors. The exact forest integral, the anisotropic tangent determinant and the curved-box probability from [the weighted-axis proof](angular_axis_forest.md) now apply directly.

## Rational witnesses

For four angular dimensions take axis weights $(6,5,5,5)$, $r=6/5$, $\lambda=1$. In increasing order of $j=0,1,2$ the perpendicular speeds in hundredths and their costs in (2) are
$$
 \begin{array}{c|c|c}
 j&100(a_1,a_2,a_3)&C_j\\\hline
 0&(9,9,8)&96346/21875\\
 1&(21,11,10)&7196/1875\\
 2&(27,27,13)&108611/37500 .
 \end{array}
$$
For three angular dimensions take weights $(13,10,10)$, $r=13/10$, $\lambda=2$. The corresponding two rows are $(4,4,0)$ at $524173/103125$ and $(15,4,0)$ at $1924597/412500$. Substitution in the [two-endpoint forest exponent](ward_link_stars.md#probability-exponent-and-physical-normalization) gives strictly less than $-1/1000$ in both dimensions at the coefficients stated above. The [exact rational calculation](check_reweighted_stars.py) verifies the five costs, the sixteen weighted lattice return terms and both logarithmic margins.

With this strict conditional box probability the original positive auxiliary comparison, signed bordered mass restoration and temporal winding argument on the polynomial long rectangle give (1). More generally the [two-plane Wronskian and Ward conditioning](all_period_angular_ward.md) hold on all cubic periods $3\mid N$ and $-b/\beta\le m\le\rho_N\to0$ for every fixed $0<b<77/100$, with the respective updated scaled upper rates. The signs of the two physical mixed products at $N/3$ are undetermined.
