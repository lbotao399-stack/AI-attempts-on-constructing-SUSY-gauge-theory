# A common local operator subtraction for the scalar excess

Two different questions arise when the physical period changes at fixed lattice spacing and bare parameters. An identity counterterm calibrated at a reference period requires a comparison of two thermal readings. A prescribed *quadratic field* counterterm can subtract the same diagonal part of the unmarked two-insertion hole excess on every period without comparing states. We give its exact kernel, a finite-range implementation and the narrowly specified thermal comparison still required for a reference identity. The physical one-point scalar and its critical matching are unchanged by the quadratic-in-source subtraction.

## Two local readings of the same signed state

Use $B=x+W_s=(x+3)I-A$, $x=1+m\ge x_->0$, in the original compact Wilson–Majorana AP transfer. The spatial shifts making up $A$ are real orthogonal in adjoint color and scalar in coherent spin. Let $\omega$ denote the positive normalized one-slice hole pairing of [scalar_excess.md](scalar_excess.md), equation (2), and $\Pi_y$ the rank-six coherent projection at site $y$. For any real symmetric scalar spatial mass perturbation $\delta B$ on this same slice, its normalized first insertion is the thermal reading of
$$
 {\cal H}(\delta B)=\mathrm d\Gamma\big[(B^{-1/2}\delta B B^{-1/2})^{\mathsf T}\big].
$$
This is an identity for the unsquared signed law with integrated temporal seam. In the complementary exterior basis the relative multiplier is the exterior action of $(B^{-1/2}(B+\delta B)B^{-1/2})^{\mathsf T}$. The mass-independent shear stays in the same density. [Original spatial scalar kernel and coherent map](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md#L36-L127) · [Complementary-basis derivative and the original logarithmic mass](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L90-L124)

Set $\sigma=V^{-1}\partial_m\log Z=r/x$ and $\kappa=c/x^2$, where $c=E(1,1)/V_s$ is the homogeneous coefficient of the equal-slice hole excess. Write $\operatorname{sym} X=(X+X^*)/2$ and define
$$
 L_y(J)=\mathrm d\Gamma\big[(\operatorname{sym}(\Pi_y J))^{\mathsf T}\big],\qquad
 J_1=B^{-1},\quad J_2=B^{-1}/x-B^{-2}.
$$
Then exactly
$$
 \sigma=\omega(L_0(J_1)),\qquad
 \kappa=\omega(L_0(J_2)).                                            \tag{1}
$$
Indeed summing over roots gives the full homogeneous first derivative and polarized excess. Each summand has the same reading by spatial translation. This rooting does not require $R(U)$, the one-particle hole density, to commute with $B(U)$ on any field. In particular $\|L_y(J)\|\le\|\operatorname{sym}(\Pi_y J)\|_1\le6\|J\|$. The first inequality follows by a singular-value expansion and the CAR creation-annihilation bound. As $J_2=W_s/[x(x+W_s)^2]$, $0\le J_2\le I/(4x^2)$. Thus $0\le\kappa\le 3/(2x^2)$ from the unrooted trace and the maximum $6V_s$ holes. No price grows with the spatial volume.

## A quadratic-in-source prescription on every period

For physical scalar profiles $\phi,\psi$, the baseline logarithmic-mass convention is $m(u,v)=x\exp((a/x)(u\phi+v\psi))-1$ sitewise. Put $h=\phi\psi$ on the slice, acting by spatial multiplication. As a *subtracted* mixed source mark use the additive spatial mass kernel
$$
 \Delta B_{\rm diag}[h]=a^2\left(h/x-\operatorname{sym}(hB^{-1})\right).               \tag{2}
$$
In other words use $B(u,v)-uv\Delta B_{\rm diag}[h]$ through degree $uv$. This term changes neither the zero-source action nor either first derivative. It is real symmetric in site and adjoint-color indices and acts identically on both coherent spin indices, so it represents an actual quadratic Majorana mass insertion, including its sign from changing the Berezin action. For the *unmarked* signed state, on each time slice,
$$
 \omega\!\left({\cal H}(\Delta B_{\rm diag}[h])\right)
       =a^2\kappa_{a,P}\sum_y h(y).                                  \tag{3}
$$
The left is linear in $h$ and translation invariant. At $h=I$ its one-particle matrix before transposition equals $a^2J_2$ because $B^{-1}$ commutes with $B^{-1/2}$. These facts give (3) even though a general $h$ does not commute with $B$. For a joint test $F$ use $h_t(y)=F(at,ay;at,ay)$ at each slice. Summing (3) subtracts exactly $\mathcal C_{a,P}(F)$ of [scalar_excess.md](scalar_excess.md), equation (7), and the proved cutoff- and volume-uniform bound for the remaining hole excess applies. The rule (2) uses only the Wilson operator, bare parameters and source. The numerical identity coefficient on the right of (3) may depend on the state and the periods.

A single finite-range rule suffices. Let $H=A/3$, $q=3/(x+3)$, and use in (2)
$$
 G_n=(x+3)^{-1}\sum_{k=0}^n q^k H^k .
$$
This polynomial uses paths of at most $n$ bonds and $\|B^{-1}-G_n\|\le q^{n+1}/x$. Each term of $h(B^{-1}-G_n)$ has a trace norm bounded in sum by $6\sum_y|h(y)|\,q^{n+1}/x$. Applying the exterior first derivative and summing slice costs gives the uniform error in (3)
$$
 6x_-^{-2}a^{-2}q_-^{n+1}\,\left(a^4\sum_{t,y}|h_t(y)|\right),
 \qquad q_-=3/(x_-+3).                                               \tag{4}
$$
At a fixed scale $\ell_0>0$, choose $q_-^{n+1}\le(a/\ell_0)^3$ with the smallest nonnegative $n$. The error is $O(a)$ on compact physical tests and the range $na$ tends to zero. For small enough $a$ the same finite stencil fits in a common embedded chart on every period under comparison. Its coefficients involve no state or period measurement.

There is also an operator identity that cancels the *whole* intrinsic hole excess, with a different contact prescription. For a real additive profile $F=\sum_j u_j a\phi_j$ on one slice set
$$
 \widetilde B(F)=B^{1/2}\exp(B^{-1/2}FB^{-1/2})B^{1/2}
     =B+F+\tfrac12FB^{-1}F+\tfrac1{3!}FB^{-1}FB^{-1}F+\cdots .
$$
It is a real, positive, gauge-covariant spatial scalar kernel. Its first variation is exactly the prescribed additive one. On **all** hole degrees the relative middle Fock multiplier is
$$
 \Gamma\!\left[(B^{-1/2}\widetilde B(F)B^{-1/2})^{\mathsf T}\right]
      =\exp\!\left(\mathrm d\Gamma[(B^{-1/2}FB^{-1/2})^{\mathsf T}]\right).           \tag{5}
$$
This follows on each exterior power by tensoring the one-particle exponential; the factor generators commute on distinct tensor slots. The operator logarithm near zero is linear in the complete profile. In particular the mixed quadratic additive tag is $\tfrac{a^2}{2}(\phi B^{-1}\psi+\psi B^{-1}\phi)$ instead of the baseline $a^2\phi\psi/x$. Its difference from the baseline cancels (1) of [scalar_excess.md](scalar_excess.md) *before* thermal averaging. Higher mixed coefficients retain every ordering of their noncommuting spatial profiles and are all on the same time slice. Every coefficient at a fixed source degree has exponentially local path tails by the convergent resolvent expansion above. Equation (5) gives a constructive alternate scheme for pure scalar equal-time contacts. It does not eliminate connected thermal cumulants of the exponential, provide mixed contacts with other physical fields, or show agreement with a separately fixed renormalization prescription. The first physical mass response, which also needs an identity subtraction, has not been subtracted.

## Comparing reference identity coefficients on a shrinking physical neighborhood

There is a sharper locality estimate for the two marks in (1). Around the root use a spatial lattice cube $\Lambda_R=[-R,R]^3$ embedding without self-overlap. Let $B_\Lambda$ be the Dirichlet compression (keep the diagonal, discard hops that leave the cube). Define $J_{1,\Lambda}$ and $J_{2,\Lambda}$ as above using $B_\Lambda$ on the cube and zero-extend the resulting operators. Their rooted marks involve only the links and hole CAR variables in this cube.

Here are explicit period-independent operator errors. Choose $x'=x_-/2$, $q'=3/(3+x')$, $\eta=q_-/q'<1$, and $\theta=\operatorname{arcosh}(1+x')>0$. Set
$$
 C_1=\frac{6}{(3+x_-)(1-q')},\qquad
 C_2=\frac{6}{(3+x_-)^2(1-\eta)(1-q')}.
$$
Then for $p=1,2$,
$$
 \|\Pi_0(B^{-p}-B_\Lambda^{-p})\|\le C_p e^{-\theta(R+1)} .          \tag{6}
$$
On the left the inverse powers of the compression are extended by zero. To see this, $H=A/3$ expands as the simple random walk with six equally likely directions and an orthogonal parallel transport along each path. The restricted expansion discards exactly paths exiting the cube. A single transported rooted path has norm at most one. For $p=1$ the normalized walk weights are $q^n/(3+x)$; for $p=2$ they are $(n+1)q^n/(3+x)^2$. Use $(n+1)\eta^n\le (1-\eta)^{-1}$ to dominate the latter by a geometric series at $q'$. If $\tau$ is the first exit time, $\sum_n(q')^n\Pr(\tau\le n)=\mathbb E[(q')^\tau]/(1-q')$. For each coordinate $j$ and sign, $(q')^n\exp(\pm\theta X_n^j)$ is a positive martingale since $q'(2+\cosh\theta)/3=1$. Stopping at $\tau\wedge n$ and then using Fatou bounds the expectation of each stopped value by one. Summing over the six possible outward faces gives $\mathbb E[(q')^\tau]\le6e^{-\theta(R+1)}$. Before exit this calculation is identical on the torus and the lifted cube. The discarded paths may wrap around the torus afterwards and are all counted in the error.

For $p=1,2$ the trace norm of the symmetrized rooted error is at most six times (6), by the rank of $\Pi_0$. Thus $\sigma$ and $\kappa$ differ from the local readings in (1) computed with $J_{1,\Lambda}$ and $J_{2,\Lambda}$ by at most $6C_1e^{-\theta(R+1)}$ and $6(C_1/x_-+C_2)e^{-\theta(R+1)}$, respectively, **on each of the actual states**. No boundary condition has been changed in those states. Only the operator doing the reading uses a Dirichlet cube.

Fix matching bare parameters at spacing $a$ and a reference period $P_*$. Choosing $R$ so $e^{-\theta(R+1)}\le(a/\ell_0)^4$ gives errors $o(a^3)$ for both observables with physical range $O(a\log(\ell_0/a))$. Hence a bound of order $a^3$ for the difference between the two *local first* readings, and of order $a^2$ for the two *local second* readings, is equivalent up to these controlled errors to the respective coefficient estimates at full periods $P,P_*$. If one has a bound $d_R$ on the difference of the two positive states on all common gauge-invariant cube marks of norm at most one, sufficient bounds for these two local differences are $(6/x_-)d_R$ and $[3/(2x_-^2)]d_R$. It suffices to compare the two named marks individually. The spatial gauge marginal alone need not determine their hole occupations. The exponential rate in (6) controls the dependence of the *observables* on distant links and does not prove decay of this remaining difference of states.

For changes of thermal length alone, at the same spatial lattice, mass and coupling, one can test the latter comparison using only source-free partitions. With the polar unitary of [scalar_excess.md](scalar_excess.md), $\beta>0$, the physical one-slice states at lengths $N$ and $M$ are unitary images of $T^N/Z_N$ and $T^M/Z_M$ by the same unitary. Their trace-norm distance is at most
$$
 2\sqrt{1-\frac{Z_{(N+M)/2}^2}{Z_N Z_M}},\qquad Z_s=\operatorname{Tr}_{\rm phys} T^s .              \tag{7}
$$
In the common eigenbasis, apply Cauchy–Schwarz to $|\sqrt{p_i}-\sqrt{q_i}|(\sqrt{p_i}+\sqrt{q_i})$ for the two spectral probability distributions. If $N+M$ is even the numerator uses an actual AP period; otherwise $s$ denotes only a spectral power. Formula (7) can be large even if the local readings agree and does not compare different spatial Hilbert spaces. Bounds of order $a^3$ or $a^2$ on the respective physical local differences have not been obtained on the prescribed interacting history. Neither an extensive pressure estimate nor the local operator replacement (2) proves a common *identity* counterterm on that history.

## Exact finite algebra check

SymPy rational arithmetic checked (3) and the mixed derivative of (5) with three modes. Take $x=1$, $B=Y^2$ and a hole matrix $R_0$ where
$$
 Y=\begin{pmatrix}2&1&0\\1&3&1\\0&1&2\end{pmatrix},\qquad
 R_0=\tfrac17\begin{pmatrix}3&1&0\\1&4&1\\0&1&3\end{pmatrix}.
$$
Average over the three simultaneous cyclic permutations of $B,R_0$. For each diagonal $h$ with entries $(1,0,0)$, $(-2,3,7)$ and $(2,2,2)$, direct rational matrix multiplication returned the translation average in (3), with $a=1$ and $\kappa=\operatorname{tr}(R_0(B^{-1}-B^{-2}))/3$. For $D=Y^{-1}\operatorname{diag}(1,0,-1)Y^{-1}$ and $C=Y^{-1}\operatorname{diag}(0,2,1)Y^{-1}$, all minors of $I+uD+vC+uv(DC+CD)/2$ were expanded. On each of the four exterior grades $0,1,2,3$ their $uv$ coefficient equaled $(\mathrm d\Gamma(D)\mathrm d\Gamma(C)+\mathrm d\Gamma(C)\mathrm d\Gamma(D))/2$. This checks the coefficient order in the proposed operator prescription. It evaluates no Wilson thermal state or difference between physical periods.
