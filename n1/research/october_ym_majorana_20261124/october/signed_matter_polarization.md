# The adjoint Majorana contribution on a shrinking annulus of the interacting Wilson lattice

Use the original thermal $SU(2)$ Wilson integral at $g_N^2=K/\log N$ for fixed $K>0$, with $m_N\to0$ and $-d_0(4/g_N^2)/2\le m_N\le1/2592$. Perturb a forward link in the fermion hopping term by left multiplication by $\exp(sT)$, and use its inverse in the backward term. Here $T$ is the adjoint action of the source's Cartan generator $-\mathrm i\sigma_3/2$, so $\operatorname{tr}_{\rm ad}(T^2)=-2$. To compare two links use parallel transports of this generator from a common root along the original fixed tree. All transports use the undeformed gauge variables. Average the common root color frame by probability Haar. The Wilson plaquette term and the physical Pfaffian orientation are those of the undeformed ensemble. The two link parameters are independent. Let $H_{\mu\nu,N}(z)$ be their mixed derivative of **minus the log of the full partition function**, at zero parameters, for the links based at $z$ and $0$ in frame directions $\mu,\nu$. This inserts the original hopping currents with the signed vacuum normalization. At any finite lattice the oriented Pfaffian is a polynomial in the matrix entries and the vacuum partition is positive. Differentiating the compact integral also covers backgrounds with zero Pfaffian.

Use the common diverging lattice cutoff $L_N$ of the [joint microscopic and short-distance theorems](../wilson/signed_window/uv_supercurrent_limit.md), enlarging its finite lists of moments to include the two transported hopping insertions if needed. For radii $M_N\to\infty$, $R_N/M_N\to\infty$, $R_N\le L_N$, and any smooth compactly supported $\varphi$ equal to one near zero, the response to the quadratic Taylor term of a Fourier probe of real covector $p$ is
$$
 \lim_{N\to\infty}\frac{1}{\log(R_N/M_N)}
 \sum_{z\;\mathrm{sites}}
    -\frac{(p_i z^i)^2}{2}\,
       [\varphi(z/R_N)-\varphi(z/M_N)]\,H_{\mu\nu,N}(z)
 =\frac{|p|^2\delta_{\mu\nu}-p_\mu p_\nu}{6\pi^2}.             \tag{1}
$$
The Taylor coefficient is that of $\cos(p_i z^i)$. The subtraction of test functions vanishes identically on every fixed lattice neighborhood of the coincident links for sufficiently large $N$.

**Original insertions.** Each parameter derivative differentiates the Wilson forward and backward hoppings together. On the free lattice their spin-color coefficients at zero momentum add to
$$
 -\tfrac12(I-\gamma_\mu)T+\tfrac12(I+\gamma_\mu)T
        =\gamma_\mu T .
$$
Before taking this limit they sit on opposite oriented endpoints of the link. For disjoint links the mixed second derivative of the Dirac matrix vanishes. A single current expectation vanishes by color averaging. At fixed offsets the [joint source limit](../wilson/signed_window/joint_microscopic_gluino_curvature.md) applies to the two original bilinears and their transports. A contraction internal to either bilinear at the free limit has color trace zero. The two remaining Wick contractions give the second derivative of the free Majorana logarithm. Equivalently $-\log\operatorname{Pf}(CD_W)$ has second derivative $+\tfrac12\operatorname{Tr}(D_W^{-1}\partial_\mu D_W D_W^{-1}\partial_\nu D_W)$ on disjoint links; this identity is used on the limiting free propagator at separated endpoints, after the original polynomial calculation. The overall $1/2$ is the Majorana factor.

For an integer $z\ne0$ write $n=z/|z|$. The infinite free lattice kernel from $0$ to $z$ is $\gamma^i n_i/(2\pi^2 |z|^3)$ up to an absolute error $C(1+|z|)^{-4}$. At $-z$ the leading term changes sign. The same error bound holds after any one of the fixed link-endpoint shifts. In the product of the kernels, the leading spin trace is $\operatorname{tr}(\gamma_\mu\gamma^i n_i\gamma_\nu\gamma^k n_k)=4(2n_\mu n_\nu-\delta_{\mu\nu})$. Including the reversed propagator, $\tfrac12\operatorname{tr}_{\rm ad}(T^2)=-1$ and the two propagator denominators, the fixed-offset limit of $H_{\mu\nu,N}(z)$ is
$$
   -\frac{\delta_{\mu\nu}-2n_\mu n_\nu}{\pi^4 |z|^6}
              +O((1+|z|)^{-7}).
$$
The bound is uniform in direction by the dyadic estimate in the short-distance theorem.

**Angular integration.** On the unit three-sphere the mean of $(p_i n^i)^2$ is $|p|^2/4$. The mean of $n_\mu n_\nu(p_i n^i)^2$ is $(\delta_{\mu\nu}|p|^2+2p_\mu p_\nu)/24$, by fourth moments of four independent Gaussian components divided by the fourth radial moment. Thus the angular integral in (1) is
$$
 \frac{2\pi^2}{2\pi^4}
 \left[\frac{|p|^2\delta_{\mu\nu}}4
       -\frac{|p|^2\delta_{\mu\nu}+2p_\mu p_\nu}{12}\right]
 =\frac{|p|^2\delta_{\mu\nu}-p_\mu p_\nu}{6\pi^2}.
$$
The radial integral on each ray is $\log(R_N/M_N)$. After multiplication by the two powers of $z$, both the lattice remainder and the error from replacing each unit cell by its integral have bound $C_p(1+|z|)^{-5}$ away from the origin, summable in four dimensions. The actual finite-volume error on the support is bounded by $C_{p,\varphi} L_N^6 e^{-L_N^2}$ by the joint diagonal. This proves (1).

**An exact force measurement using gauge links alone.** Choose the root paths in the complement of the two marked links. This is possible inside a fixed enlargement of each finite box: bypass each marked bond on a square using the two transverse directions if necessary. At fixed remaining links the rooted generators at the two marked bases are then independent of both integration variables. Give each marked link two parameters, a gauge-action rotation and a fermion hopping rotation, always using its same generator. In the Haar integral change each marked link variable to the one rotated in its gauge action. Left invariance and composition in its one-parameter subgroup give the exact four-parameter identity
$$
 Z(s_{\rm g},s_{\rm f},t_{\rm g},t_{\rm f})
     =Z(0,s_{\rm f}-s_{\rm g},0,t_{\rm f}-t_{\rm g}).
$$
This holds before root averaging and on the full thermal torus. Hence the two gauge derivatives of $-\log Z$ give the same $H_{\mu\nu,N}(z)$ as the two fermion derivatives. A mixed gauge and fermion derivative gives its negative. For bonds that share no plaquette, let $\partial_s S_{\rm g}$ and $\partial_t S_{\rm g}$ denote the two rooted derivatives of the full Wilson gauge action, including $\beta$. Its mixed derivative is identically zero, so exactly
$$
 \langle (\partial_s S_{\rm g})(\partial_t S_{\rm g})\rangle_c
             =-H_{\mu\nu,N}(z).
$$
Thus the annular quadratic moment of these two original gauge forces, with weight $+(p_i z^i)^2/2$, equals the right hand side of (1). In the pure Wilson law the same connected correlation vanishes identically for every such pair, by the same change of variables in the absence of a fermion factor. In the signed theory it reads the fermionic matter response directly. Its short-distance value is consistent with the full free Majorana Wick prediction for the corresponding hopping currents.

With the original tree-level action $\tfrac1{4g^2}\int F_{ij}F^{ij}$ in a unit Cartan direction, its transverse quadratic Hessian has scalar coefficient $1/g^2$. Consequently (1) gives $1/(6\pi^2)$ per logarithmic interval for this fermionic response, or $2/(3\pi^2)$ in the Wilson convention $\beta=4/g^2$. This recovers exactly the difference between the [October pure slope](su2_dimension_and_trace.md) and the [one-loop supersymmetric slope](../../stage30_20261124/wilson/ward/compact_one_loop.md),
$$
              \frac{11}{3\pi^2}-\frac3{\pi^2}
                  =\frac{2}{3\pi^2}.
$$
The calculation measures the signed compact ensemble with the two external sources in its fermion factor. A full effective gauge coupling on a fixed physical interval also requires variation of the gauge action, the mixed responses and control of the scale iteration.
