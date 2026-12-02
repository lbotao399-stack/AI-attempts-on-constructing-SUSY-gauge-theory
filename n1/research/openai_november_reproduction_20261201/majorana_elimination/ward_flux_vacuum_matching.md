# The unchanged Majorana vacuum on the two equal-action flux families

Wilson–Majorana B08, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex, derivation. Input [8eb83cf1][input]. Use the two periodic [Cartan fields and complete current readings][flux] at period $N$, $3\mid N$, time $t=N/3$ and stiffness $4\log N$. Their plaquette angles have magnitude at most $6\theta$ with $\theta=2\pi/N^2$. Fix $m=-1/2$ or $m=-1/2592$ throughout the cutoff limit. The [November QCD marked-density calibration][qcd] and the [chiral same-partition reading][chiral] require the two vacuum factors before averaging the source. The native Wilson operator supplies the following comparison uniformly over all four Cartan holonomies:
$$
 \left|\log\frac{\operatorname{Pf}_{\rm pulse}}
                       {\operatorname{Pf}_{\rm uniform}}\right|
 \le \frac{C_m}{N}
 \quad\text{for all sufficiently large admitted }N.                    \tag{1}
$$
The constant and onset may depend on the fixed bare mass. This estimate compares the two signed vacua themselves. After integrating the original center lifts and all torons, the ratio of the **raw two-history Ward numerators** tends to $-1/4$.

## Gap and local logarithm

For the free Wilson operator $D_m$ the squared singular value at momentum $p$ is
$$
 m^2+2(1+m)\sum_{\substack{\mu\\\mathrm{lattice\ axes}}}(1-\cos p_\mu)
    +2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}
                   (1-\cos p_\mu)(1-\cos p_\nu)\ge m^2.
$$
Inside a lifted cube of radius $R<N/4$ a Cartan gauge makes each link angle at most $C R\theta$ in absolute value on the two fields, including on a cube crossing a seam. Use the gauge defined by paths in successive coordinate directions from a root. For a link between two vertices the difference of their ordered paths is a product of plaquettes: commute the one extra step past at most $C R$ later steps. Summing the plaquette angles yields the asserted lift. The thermal sign is a local choice of fermion frame on this contractible cube. This also removes any flat Cartan holonomy from the local estimate.

Use translates of a Lipschitz cutoff supported in a cube of radius $\lfloor N/10\rfloor$, normalized so their squares sum to one. For example take a product of one-dimensional tent functions, with value one at the center and zero at the support boundary, and divide all translates by the square root of the sum of their squares, constant by translation. The squared differences across an edge, summed over all translates, are at most $C/N^2$ by the tent slope and its squared sum. Write these cutoffs as $\chi_z$ for lattice centers $z$. In each local gauge, including one extra layer of sites, $D_m\chi_z$ differs on that support from the free action by at most $C/N$ times the norm of the localized vector. Extend it by zero to use the free gap. The sum of squared commutator norms $\|[D_m,\chi_z]\psi\|^2$ is at most $C\|\psi\|^2/N^2$, since the Wilson stencil has eight bounded hops. Therefore
$$
 (|m|-C/N)\|\psi\|
 \le\left(\sum_{\substack{z\\\mathrm{cutoff\ translates}}}
             \|D_m\chi_z\psi\|^2\right)^{1/2}
 \le \|D_m\psi\|+(C/N)\|\psi\|.
$$
The lower singular bound $|m|/2$ holds for sufficiently large $N$, uniformly in the four torons. The positive orientation then holds even at formerly exceptional direction-three angles by continuity and [the charged and neutral block proof][flux].

Put $A=D_m^\dagger D_m$ and take $c=100$, exceeding the squared Wilson norm on the two masses. The log magnitude of the original Pfaffian is $\operatorname{Tr}\log A/4$ in the fixed charge orientation. With $q_m=1-m^2/(4c)<1$, the series
$$
 \log A=(\log c)I-
 \sum_{\substack{j\ge1\\\mathrm{logarithm\ orders}}}
                 \frac{(I-A/c)^j}{j}
$$
converges in operator norm. Terms after $J=\lfloor N/32\rfloor-1$ cost at most $C_m N^4 q_m^J$ in the trace. For $j\le J$ a diagonal entry of the $j$th polynomial uses only links in a cube of radius $2j+2$ about the site. It has exactly the same value on the infinite lattice if the local gauge above is extended by identity links outside that cube. A local frame change conjugates the diagonal block and preserves its trace.

## Quadratic response and the four pulse boundaries

On that infinite lattice multiply the local real Cartan angles by a real parameter in $[0,1]$. Their magnitudes are at most $C(j+1)\theta\le C/N$, so the whole operator stays within $C/N$ of free in operator norm. Its singular gap is at least $|m|/2$ throughout for large $N$. The $h$th derivative of $I-A/c$ has norm at most $C_h[(j+1)\theta]^h$ for $1\le h\le3$, by differentiating the finite hopping stencil. Differentiating the trace at a single site of $-(I-A/c)^j/(4j)$ consequently costs at most
$$
 C_m(j+1)^{2h-1} q_m^{\max(0,j-h)}\theta^h,\qquad 1\le h\le3 .
$$
There are at most $C_h j^h$ placements and at most $h$ differentiated factors. All other factors have norm at most $q_m$. The finite spin-colour trace at the site changes only the constant. Conjugating the common Cartan generator to its negative exchanges the two charges, so the linear derivative of that trace vanishes on every local profile.

Outside distance $2j+2$ of the pulse's four time boundaries the electric and magnetic plaquette angles are constant throughout the cube. A local ordered gauge linear in these constants can be used. The quadratic trace term is one common coefficient times the sum of their squares. Reflection in the time axis changes the sign of the electric plane only, which removes the mixed term. Permuting the time and second spatial axes interchanges the two planes up to sign. These transformations of the isotropic Wilson stencil act unitarily on the gamma matrices and on the lattice; within the cube equal Cartan curvatures differ by a local gauge. The polynomial at its central site cannot detect the thermal seam. The quadratic coefficient at each order is bounded by $C_m(j+1)^3q_m^{\max(0,j-2)}$, giving an absolutely convergent sum of coefficients. For instance at $j=1$ there is no plaquette and at $j=2$ the coefficient is $-2/c^2$ per plane. Indeed the eight signed plaquette words in $(D_m^\dagger D_m)^2$ each have spin trace $-1/2$ and adjoint colour trace $1+2\cos(2\phi)$ at fundamental plaquette angle $\phi$. All shorter closed walks are independent of flux. Multiply the resulting quadratic coefficient by $-1/(8c^2)$. This is one term of the logarithm series, not its total.

For a fixed order there are at most $C N^3(j+1)$ exceptional sites; on these use the second derivative bound for both the local trace and the removed constant-field quadratic term. On the other sites use the cubic Taylor remainder. The exact equality of the Wilson actions implies that the two sums over all plaquettes of squared angles differ by at most $CV\theta^4$, $V=N^4$, by the fourth-order remainder of $1-\cos\phi$. Thus after summing the polynomially weighted geometric series the log ratio is bounded by
$$
 C_m\big[N^3\theta^2+N^4\theta^3+N^4\theta^4+N^4q_m^J\big].
$$
This proves (1). Center signs leave the adjoint Pfaffian unchanged. Since the two all-positive-face center weights agree exactly and the relative weight of other lifts is at most $66N^{-21}/(1-66N^{-21})$, integrating over the torons and center lifts preserves a vacuum ratio $1+O_m(N^{-1})$. The [opposite signed readings][flux] then give the claimed raw numerator ratio with error $O_m(N^{-1})$. The same holds for the raw denominator ratio and with the original mean-excess cut on the center lifts.

## Two independent draws from a mixture

Give the uniform-field family prior probability $w\in[0,1]$ and the pulse-field family probability $1-w$ before Wilson and Majorana weighting, using the same normalized center and toron priors in both. The two histories are independent draws from this law. Denote the two one-history integrated vacuum weights by $Z_{\rm uniform}$ and $Z_{\rm pulse}$. The uniform fraction after vacuum weighting is exactly
$$
 \frac{wZ_{\rm uniform}}{wZ_{\rm uniform}+(1-w)Z_{\rm pulse}}=w+O_m(N^{-1}).
$$
The estimate and its first derivative error with respect to $w$ are uniform on $[0,1]$, by (1) and the positive denominator. The unperturbed original rows are affine in the electric cross-reading $X$ and share the same magnetic square $B^2$. In pure uniform units $X/B^2=1$; the pulse value is $-1/4+O(N^{-4})$ by the equal-action identity. Substituting the **averaged rows into the determinant** gives a linear dependence on the averaged $X$: its quadratic terms cancel in [equation (1) of the spin calculation][flux]. For the actual center means all row errors are bounded by $C N^{-21}B^2a^{t-1}$, $a=1+m$. Their convex combinations and their first derivatives with respect to $w$ obey the same bound with a mass-dependent constant. The reference determinant has magnitude bounded below by $c_m B^4a^{2t-2}$ at fixed negative mass for sufficiently large $N$. It follows that
$$
 \frac{P(w)/Z(w)^2}{P_{\rm uniform}/Z_{\rm uniform}^2}
     =\frac{5w-1}{4}+O_m(N^{-1})
$$
uniformly with its first derivative, where $Z(w)=wZ_{\rm uniform}+(1-w)Z_{\rm pulse}$. This proves the same limit and derivative convergence for the raw ratio $P(w)/P_{\rm uniform}$. The two endpoints have opposite signs, and the normalized ratio has strictly positive derivative for all sufficiently large admitted periods. Its unique simple zero as a function of the **gauge prior** lies at $1/5+O_m(N^{-1})$. The denominator has the same leading dependence; its value at the numerator zero is unresolved. The original unrestricted Wilson measure has its own gauge weights. These two restricted families do not set its bare mass.

The [equal-volume Haar estimate](ward_flux_haar_neighborhoods.md) extends the raw ratio and prior dependence to product balls of radius $N^{-4}$ in all nonabelian links.

[Exact finite replay](check_flux_vacuum_matching.py). Distinct internal OpenAI Codex reviewer `scope_review` checked the gap localization, local trace comparison, curvature symmetries, vacuum normalization and the independent-history mixture.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8eb83cf1234811682461d227a0c475b5de7b5a68
[flux]: ward_matched_flux_orbits.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L167-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
