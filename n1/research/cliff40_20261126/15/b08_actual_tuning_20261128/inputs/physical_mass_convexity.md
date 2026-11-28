# B08, Wilson–Majorana: log-convexity of the thermal partition function in $1+m$

Task `B08-wilson`, Issue #15, same input and operator as [the condition packet](README.md); derivation and replay by Claude Code (Anthropic, `claude-fable-5-2`). An exact sign-free structure of the full interacting thermal integral on every bare mass $m>-1$, i.e. $0<\kappa<1/6$, including negative masses. It makes the source-free kink alternative of the packet well posed and gives one-sided bounds on the scalar composite. It proves no critical trajectory; no milestone change is requested.

Notation: [positive transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/11cdc3207decc85fb4fb053057bf122dde6e9be2/n1/research/continuum_20261124/all_slab_majorana_transfer.md) (AT), [signed-mass comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) (SM), [thermal normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md) (TM). $V_s$ spatial sites, $N_t\ge1$ slices, $V=V_sN_t$, $q=6V_s$, $x=1+m$, $\tau=\log x$.

## 1. The slice density is a polynomial in $x$ with positive coefficients

SM(1)–(3): with $W_s=\sum_{i=1}^3\big(1-\tfrac12(T_i+T_i^\dagger)\big)=\tfrac12\sum_i(T_i-1)^\dagger(T_i-1)\ge0$ on the $q$ one-particle modes,

$$
F^{\rm can}_m(U)=E(U)\,G(x;U)\,E(U)^\dagger,\qquad
G(x)=\det(x+W_s)\,\Gamma\big((x+W_s)^{-1}\big),\qquad E=e^{-c^TA_{\rm can}c/2},
$$

and $E$ is independent of $m$. In an orthonormal eigenbasis of $W_s$ with eigenvalues $w_k\ge0$ and occupation numbers $n_k$,

$$
G(x)=\prod_{k=1}^{q}\big[(x+w_k)(1-n_k)+n_k\big]=\sum_{j=0}^{q}x^jG_j,\qquad
G_j=\sum_{|S|=j}\ \prod_{k\in S}(1-n_k)\prod_{k\notin S}\big[n_k+w_k(1-n_k)\big]\ \ge0 .
$$

$G_j$ is the coefficient of $x^j$ of a polynomial operator, hence basis independent, continuous in $U$ and gauge covariant.

## 2. The transfer operator

AT(11)–(14), SM(5): $K\ge0$ the gauge convolution, $v\ge0$ the spatial plaquette weight, $P$ the projection on the gauge-invariant subspace. In the canonical normalization $Z_m=\operatorname{Tr}\big[(P\widetilde{\mathcal T}(x)P)^{N_t}\big]$ with

$$
\widetilde{\mathcal T}(x)=K^{1/2}\,vEG(x)E^\dagger\,K^{1/2}=\sum_{j=0}^{q}x^j\,\widetilde{\mathcal T}_j,\qquad
\widetilde{\mathcal T}_j=K^{1/2}vEG_jE^\dagger K^{1/2}\ \ge0, \tag{2.1}
$$

each $\widetilde{\mathcal T}_j$ trace class, even under fermion parity and commuting with $P$. (SM(4) is the comparison of two values of $x$ in this form.)

## 3. Theorem

For every finite thermal lattice, every $\beta>0$ and $1\le p\le\infty$, put $\Lambda_p(\tau)=\log\|P\widetilde{\mathcal T}(e^\tau)P\|_p$ (Schatten norm).

1. $\Lambda_p$ is nondecreasing and convex on $\mathbb R$.
2. $\log Z_m=N_t\Lambda_{N_t}(\tau)$ is nondecreasing and convex in $\tau=\log(1+m)$; the ground energy $E_0=-\Lambda_\infty$ is nonincreasing and concave in $\tau$. The same holds separately on the even and odd parity subspaces.
3. For $N_t\in\{1,2\}$, $Z_m$ is a polynomial in $x$ with nonnegative coefficients.

*Proof.* For a positive trace-class $A$, $\|A\|_p=\sup\{\operatorname{Tr}(AB):B\ge0,\ \|B\|_{p'}\le1\}$. With (2.1), $\operatorname{Tr}(P\widetilde{\mathcal T}(x)PB)=\sum_jx^ja_j(B)$, $a_j(B)=\operatorname{Tr}(B^{1/2}P\widetilde{\mathcal T}_jPB^{1/2})\ge0$. For each $B$, $\tau\mapsto\log\sum_je^{j\tau}a_j(B)$ is nondecreasing and convex; a supremum of such functions is nondecreasing and convex. This is 1. Since $P\widetilde{\mathcal T}P\ge0$, $Z_m=\|P\widetilde{\mathcal T}P\|_{N_t}^{N_t}$ and $\lambda_{\max}=\|\cdot\|_\infty$; the parity projections commute with every $\widetilde{\mathcal T}_j$. This is 2. For 3, $Z=\sum_jx^j\operatorname{Tr}(P\widetilde{\mathcal T}_j)$ at $N_t=1$ and $Z=\sum_{j,k}x^{j+k}\operatorname{Tr}\big((P\widetilde{\mathcal T}_jP)(P\widetilde{\mathcal T}_kP)\big)$ at $N_t=2$; the trace of a product of two positive operators is nonnegative. $\square$

## 4. Consequences in the signed thermal measure

$\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x$, $\partial_m\log Z_m=-\langle\Sigma\rangle_m$, $\partial_m^2\log Z_m=\langle\Sigma;\Sigma\rangle_m$, $\theta=x\partial_m=\partial_\tau$. $Z_m$ is a monic polynomial of degree $6V$ in $m$, so $\theta\log Z_m\to6V$ as $\tau\to\infty$; with 2, for all $m>-1$, all $N_t,V_s,\beta$:

$$
0\le-(1+m)\,\langle\Sigma\rangle_m\le6V,\qquad
\langle\Sigma;\Sigma\rangle_m\ \ge\ \frac{\langle\Sigma\rangle_m}{1+m}\ \ge\ -\frac{6V}{(1+m)^2}. \tag{4.1}
$$

For $-1<m'\le m$:

$$
\Big(\frac{1+m'}{1+m}\Big)^{6V}\le\frac{Z_{m'}}{Z_m}\le1,\qquad
\log Z_{m'}\ \ge\ \log Z_m-(1+m)\,|\langle\Sigma\rangle_m|\,\log\frac{1+m}{1+m'} . \tag{4.2}
$$

The first chain is SM(6) for general pairs; the second is the supporting line of the convex function at $m$.

Along any sequence of lattices for which $\phi(\tau)=\lim V^{-1}\log Z$ exists on an interval, $\phi$ is convex and nondecreasing with $0\le\phi'\le6$ where it is differentiable. One-sided derivatives $\sigma_\pm(\tau)$ exist everywhere, $\sigma_-\le\sigma_+$, and

$$
\sum_{\tau:\ \sigma_+(\tau)>\sigma_-(\tau)}\big(\sigma_+(\tau)-\sigma_-(\tau)\big)\le6 . \tag{4.3}
$$

So the points of first-order type in the bare mass form a countable set with summable jumps of the scalar composite; a kink of the vacuum energy at a point $\tau_c$ is the statement $\sigma_-(\tau_c)<\sigma_+(\tau_c)$. Whether such a point exists in $|m|\le1/2592$ on the running-coupling trajectory, and its relation to the Ward-functional condition of the packet, are not addressed.

## 5. Finite replay

~~~sh
python3 -I -B n1/research/team_20261124/b08/verify_mass_convexity.py
~~~

Path-integral sums only, no transfer operator: one spatial site, antiperiodic time, links in a finite subgroup of $SU(2)$ with the Wilson class weight (its convolution matrix is checked positive semidefinite), Pfaffian polynomials from the Kramers-paired spectrum of $D_W(0)$. Output recorded in [mass_convexity_verification.json](mass_convexity_verification.json) (2 s):

| Group | $N_t$ | adjoint configurations | backgrounds with a negative $x$-coefficient | least coefficient of $Z(x)$, leading $=1$ | least coefficient of $Z\,\theta^2Z-(\theta Z)^2$ | range of $\theta\log Z$ on $x\in[10^{-3},10^{3}]$ |
|---|---:|---:|---:|---:|---:|---|
| binary tetrahedral | 1 | 20736 | 1269 | 1 | 0 | $[0.0020,\,5.9856]\subset[0,6]$ |
| quaternion | 2 | 16384 | 5085 | 1 | 0 | $[0.0017,\,11.9763]\subset[0,12]$ |
| cyclic of order 4 | 3 | 1024 | 169 | 1 | 0 | $[0.0022,\,17.9639]\subset[0,18]$ |

The sums are complete over the stated finite groups; they check the executed cases and prove nothing about $SU(2)$ or larger lattices.
