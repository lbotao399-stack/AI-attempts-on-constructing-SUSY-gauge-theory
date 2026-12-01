# Soft Wilson modes of the time-vector ghost

Independent calculation by OpenAI Codex. The [two-ghost link calculation](link_ghost_review.md) gives the time-vector component on spatial gauge-invariant link polynomials as the derivation with link tangent $F_{0i}(x)U_i(x)+U_i(x)F_{0i}(x+e_i)$. The two-gluino remainder is a site gauge variation. Use isotropic lattice units and temporal gauge on the tested interval.

## Original tree-level multiplier

Write $A_i(t,x)$ for the first field derivative of the stored spatial link at the identity. The [four original temporal clover leaves](../wilson_temporal_clover_sources/operator_review.md) give the linearized matrix at the initial site as $[\partial_t^c A_i(t,x)+\partial_t^c A_i(t,x-e_i)]/2$, where $\partial_t^c A(t)=[A(t+1)-A(t-1)]/2$. Adding the final-site clover gives the link tangent at momentum $k$ as
$$
 \delta_0 A_i=(1+\cos k_i)\partial_t^c A_i
             =2\cos^2(k_i/2)\partial_t^c A_i .
$$
Use link-midpoint Fourier coefficients, $\widehat k_j=2\sin(k_j/2)$ and $q=\sum_{j\,\mathrm{spatial\ axes}}\widehat k_j^2$. On transverse modes the quadratic Wilson equation is $A(t+1)-2A(t)+A(t-1)=q A(t)$. A decaying solution has $A(t)=e^{-Et}A(0)$ and $q=2(\cosh E-1)$, or $E=2\operatorname{arsinh}(\sqrt q/2)$. This is the decaying transfer solution away from sources, not a nonzero globally periodic Euclidean harmonic. Relative to the continuous derivative of this exponential the multiplier of $\delta_0/2$ is
$$
 (1-x)R,
 \qquad x=\widehat k_i^2/4,\qquad R=\sinh E/E .
$$
At $q=0$ take the continuous multiplier $R=1$; both time derivatives vanish on a constant mode.

Let $s=q/6$. Coefficient comparison of the convergent even series gives
$$
 0\le1+s-R\le q^2/180 .
$$
In fact the coefficient of $E^{2n}/(2n)!$ on the left for $n\ge1$ is $(2n-2)/[3(2n+1)]$. For $q^2/180=(\cosh E-1)^2/45$ it is $(2^{2n-1}-2)/45$: equality holds for $n=1,2$ and the latter coefficient bounds the former for $n\ge3$. Thus $1\le R\le1+s$. For $0\le q\le1$, $0\le x\le q/4$, so
$$
 |(1-x)R-1|\le q/4,\qquad
 0\le1-(1+x)(1-s)(1-x)R\le 23q^2/240.
$$
Indeed $0\le1-(1-s)R=(1+s-R)+s(R-1)\le q^2(1/180+1/36)$, and the additional factor $1-x^2$ costs at most $x^2\le q^2/16$. The estimates are componentwise. Applying the orthogonal transverse projection cannot increase the corresponding Euclidean vector error.

On the output link tangent converted to its initial-site Lie-algebra frame, let $\mathcal L_j$ be twice the local value minus its spatial neighbors parallel transported back to the site. For an adjoint site field $Y$ the two transported values are $\operatorname{Ad}_{U_j(x)}Y(x+e_j)$ and $\operatorname{Ad}_{U_j(x-e_j)^{-1}}Y(x-e_j)$. Thus $\mathcal L_j$ has linearized symbol $\widehat k_j^2$ on a tangent vanishing at the trivial background. The ordered product $(1+\mathcal L_i/4)(1-\sum_{j\,\mathrm{spatial\ axes}}\mathcal L_j/6)$ has the stated correction multiplier $(1+x)(1-s)$. As a single composed stencil its radius is two. The literal radius-one choice $1+\mathcal L_i/4-\sum_{j\,\mathrm{spatial\ axes}}\mathcal L_j/6$ also has absolute error at most $23q^2/240$: its corrected multiplier exceeds the product version by $xs(1-x)R\le7q^2/144$. This is a local correction to the tree-level output comparison. The original ghost derivation remains the one specified by (15).

## A noncentral compact background and a hard transverse solution

Let the spatial periods in directions $1,2$ be even. For $p=(-1)^{x_1+x_2}$ and arbitrary real $\theta_t$ set $U_1(t,x)=\exp(i p\theta_t\sigma_3)$, $U_2(t,x)=\exp(-i p\theta_t\sigma_3)$ and all other links to the identity. For $i=1,2$ take $s_1=1$, $s_2=-1$. In the original leaf order the four oriented temporal plaquettes have Cartan phases
$$
 s_i p(\theta_{t+1}-\theta_t),\quad
 s_i p(\theta_t-\theta_{t-1}),\quad
 -s_i p(\theta_t-\theta_{t-1}),\quad
 -s_i p(\theta_{t+1}-\theta_t).
$$
Their imaginary matrices cancel pairwise; the $03$ leaves are identities. All three $F_{0i}$ vanish exactly. The oriented spatial $12$ plaquette has matrix $\exp(4ip\theta_t\sigma_3)$, whence its half-trace is $\cos(4\theta_t)$. The projected ghost variation therefore annihilates it at every choice of $\theta_t$, including noncentral spatial plaquettes. This compact-field assertion imposes no field equation.

For the distinct on-shell test use $\theta_t=\varepsilon e^{-Et}$ on an interior source-free time interval. The coefficient linear in $\varepsilon$ has $k=(\pi,\pi,0)$ with opposite amplitudes in directions $1$ and $2$. Their midpoint phases coincide, so the mode is transverse and $q=8$. Hence $\cosh E=5$ and $E=\log(5+2\sqrt6)$. For the original gauge singlet $1-\operatorname{tr}U_{12}/2$, its quadratic coefficient in $\varepsilon$ is exactly
$$
 \tfrac12\left.\frac{d^2}{d\varepsilon^2}
     [1-\cos(4\varepsilon e^{-Et})]\right|_{\varepsilon=0}
 =8e^{-2Et}.
$$
The projected ghost gives zero on the same coefficient; its continuous time derivative is $-16E e^{-2Et}$ and its central time difference is $-8\sinh(2E)e^{-2Et}$. Here only the underlying transverse field is placed on the linearized Wilson shell. No exact nonlinear periodic-time solution, continuum Ward identity or renormalized charge is inferred.

## A sequence of covariant spatial stencils

Keep $Q_\xi U$ as in (15). Replace only $F_{0i}$ in $Q_\xi\lambda=-g^{-1}\gamma(F)\xi$ and give $F_{i0}$ its opposite sign. At each fixed time let $T_i$ be the positive spatial shift with adjoint parallel transport back to the initial site, $T_i^\dagger$ its reverse. On the finite periodic lattice both preserve the supremum of the invariant color norm. Put
$$
 X_i=(2-T_i-T_i^\dagger)/4,\qquad
 P=\frac16\sum_{j\,\mathrm{spatial\ axes}}(T_j+T_j^\dagger).
$$
For integer $n\ge1$ and $w=u(1-u)$, $r=6w/(1+6w)$, define
$$
 p_n(P)=\int_0^1\left[(1-r)\sum_{k=0}^{n-1}r^kP^k+r^nP^n\right]du,
 \qquad
 F_{0i}^{(n)}=\sum_{j=0}^{n}X_i^j p_n(P)F_{0i}.
$$
Both $P$ and $X_i$ are contractions, the second by the absolute coefficient sum $(2+1+1)/4$. The coefficients in the integral are nonnegative and sum to one before expanding spatial steps. Expanding the $P$ and $X_i$ paths gives absolute coefficient sum at most $n+1$, including all orientations. The extension moves the clover base by at most $2n$ spatial steps, and each transport uses the adjoint link in its actual path order. All magnetic clovers retain their original values.

On a flat transverse mode $X_i$ has symbol $x=\widehat k_i^2/4$ and $P$ has symbol $z=1-q/6\in[-1,1]$. For the dispersion above,
$$
 F(q)=\frac{E}{\sinh E}
   =\int_0^1\frac{du}{1+wq}.
$$
Indeed putting $v=2u-1$ gives $4\operatorname{artanh}\sqrt{q/(q+4)}/\sqrt{q(q+4)}$ for $q>0$; at $q=0$ the integral is one. For each $u$ the denominator $1+wq$ equals $(1-r z)/(1-r)$. The truncated geometric identity is exact:
$$
 (1-r)\sum_{k=0}^{n-1}(rz)^k+(rz)^n-
 \frac{1-r}{1-rz}=(rz)^n\left(1-\frac{1-r}{1-rz}\right).
$$
Since $0\le r\le3/5$, $1/4\le F(q)\le1$, integration proves $|p_n(z)-F(q)|\le(3/5)^n(1-F(q))$. With constant ghost polarizations on the tested endpoints the modified projected link flow divided by two has tree-level on-shell multiplier, relative to the derivative of $e^{-Et}$,
$$
 (1-x^{n+1})\frac{p_n(z)}{F(q)},\qquad
 \left|(1-x^{n+1})\frac{p_n(z)}{F(q)}-1\right|
 \le x^{n+1}+3(3/5)^n .
$$
The expression at $q=0$ is its continuous value. At $x=1$ the multiplier vanishes exactly, and the preceding compact example with all $F_{0i}=0$ remains blind for every $n$. With $n=\lceil(\log N)^2\rceil$ the error times $N^D$ tends to zero for every fixed $D$ on $x\le1-\eta$, for each fixed $\eta>0$. This uniform domain excludes a fixed neighborhood of the affected component's Nyquist momentum. If the physical period is fixed with spacing $a$ equal to that period divided by $N$, the physical radius also tends to zero.

There is a separate deterministic smooth-field estimate. For $h=F_{0i}/a^2$ keep the indicated noncommuting operator order. The coefficients of $p_n$ for each $u$ have mean power $r(1-r^n)/(1-r)\le6w\le3/2$. Its integrated mean is at most $6\int_0^1u(1-u)\,du=1$. Telescoping $P^k-I$ gives $\|(p_n(P)-I)h\|_\infty\le\|(P-I)h\|_\infty$. For $j\ge1$ first write $X_i^j p_n(P)h=X_i^j h+X_i^j(p_n(P)-I)h$. Thus
$$
\left\|F_{0i}^{(n)}/a^2-h\right\|_\infty
\le n\|X_i h\|_\infty+(n+1)\|(P-I)h\|_\infty
\le C a^2(3n+2)/4
$$
when $\|(2-T_j-T_j^\dagger)h\|_\infty\le Ca^2$ in each spatial direction. This hypothesis is on the normalized field and does not follow for quantum configurations from the tree-level symbol. The stencil singles out the time direction.

At every finite $n$ the new gluino shift transforms at its site in the adjoint representation, is independent of the gluino, and multiplies the original profile at that site. The compact-link variation and its vanishing Haar divergence are unchanged. The fermionic divergence is zero, including for nonconstant antiperiodic spinor profiles. Write $Q_\xi^{(n)}$ for this derivation and $F^{(n)}-F$ for the change of the antisymmetric clover tensor. Retaining the original action, current $S_\mu$ and local defect $B$, its exact first variation reads
$$
 Q_\xi^{(n)}S_{\rm total}
 =\frac1g\sum_{x\,\mathrm{lattice\ sites}}\xi_x^T C
 \left[\sum_{\mu\,\mathrm{axes}}\partial_\mu^c S_\mu+B
  +\gamma\big((F^{(n)}-F)^A\big)(D_W\lambda)_A\right](x).
$$
Here the color contraction uses the original adjoint metric. The additional term follows from the gluino contribution $(\delta\lambda)^T C D_W\lambda$, using $\gamma(F)^T C=-C\gamma(F)$. The exact Ward identity uses the displayed new defect and $Q_\xi^{(n)}O$ on the test source, with its original graded order and seam. A second variation also differentiates every spatial transport in $F^{(n)}$. These change-of-variables identities supply neither interacting time-translation closure nor a conserved supercharge.

For a fixed original polynomial source the [first-variation transfer compression](ward_compression_review.md) can still be used at this growing stencil radius. In a single summand every additional long transporter is a spatial adjoint product on one time slice. Retain it as one matrix of norm one. The new temporal fundamental indices belong to the two temporal edges of one original elementary clover leaf; their static endpoints can be joined by its single spatial bond. A temporal term in $D_W\lambda$ adds only its original adjoint hop. Thus the static comparison regions, time extents, charged slab counts and Fock row degrees stay bounded independently of the long spatial path. The rectangular row estimate is uniform for that path; summing the absolute scalar weights costs at most $n+1$. At $n=\lceil(\log N)^2\rceil$ this factor is absorbed by the same choice of inverse-power precision. This argument applies to the original source differentiated by the displayed finite-$n$ variation.

## Exact non-Abelian link average and curvature error

At a fixed time let $Q_+$ and $Q_-$ denote the two outgoing leaves of the temporal clover on $U_i(t,x)$, with the original positive orientation, and put $E_i^{\rm out}=(Q_+-Q_+^{-1}+Q_--Q_-^{-1})/4$. This is the traceless anti-Hermitian part of the transported central velocity $[\widetilde U_i(t+1)-\widetilde U_i(t-1)]U_i(t,x)^{-1}/2$, with the two neighboring links transported to the endpoints of the central link by the original temporal links. The other two leaves at $x$ are exactly the outgoing pair at $x-e_i$ conjugated by $U_i(t,x-e_i)^{-1}$, in reverse pair order. Consequently $F_{0i}=(I+T_i^\dagger)E_i^{\rm out}/2$ on every compact configuration, including through a temporal gauge seam. For the gauge-reduced projected tangent $D_i=(\delta_0 U_i)U_i^{-1}$,
$$
 D_i/2=(I+T_i)F_{0i}/2=(I-X_i)E_i^{\rm out} .
$$

For the requested finite-$n$ ordering the corresponding tangent $D_i^{(n)}$ obeys
$$
 \frac{D_i^{(n)}}2=(I-X_i^{n+1})p_n(P)E_i^{\rm out}+
 \frac14(I+T_i)\sum_{j=0}^{n}X_i^j [p_n(P),T_i^\dagger]E_i^{\rm out} .
$$
Here $T_i$ commutes with $X_i$ since $T_i$ is unitary. The integrated mean step estimate gives $\|[p_n(P),T_i^\dagger]\|\le\|[P,T_i^\dagger]\|$ in either the supremum or spatial Hilbert norm. Among the six terms in $P$, four compare two paths differing by precisely one spatial plaquette and two commute. If $d$ denotes the maximum spatial plaquette norm $\|\operatorname{Ad}_{U_p}-I\|$ on the given slice, then $\|[P,T_i^\dagger]\|\le2d/3$. The second term on the right has supremum norm at most $(n+1)d\|E_i^{\rm out}\|_\infty/3$.

In the spatial Hilbert norm the soft-band estimate is uniform in $n$. Let $\Pi_\eta$ project the selfadjoint contraction $X_i$ onto its spectrum in $[0,1-\eta]$, $0<\eta\le1$. The unitary shift gives $|I+T_i|=2(I-X_i)^{1/2}$ and hence $\|\Pi_\eta(I+T_i)\sum_{j=0}^n X_i^j\|\le2/\sqrt\eta$. For every configuration $p_n(P)$ differs from $p_\infty(P)=\int_0^1(1-r)(I-rP)^{-1}\,du$ in operator norm by at most $2(3/5)^{n+1}$. Indeed at fixed $u$ the residual is $(rP)^n[I-(1-r)(I-rP)^{-1}]$, and the bracket has norm at most $2r$ by its convergent geometric series. Consequently
$$
 \left\|\Pi_\eta\!\left[D_i^{(n)}/2-p_\infty(P)E_i^{\rm out}\right]\right\|_2
 \le\left[(1-\eta)^{n+1}+2(3/5)^{n+1}
                  +\frac{d}{3\sqrt\eta}\right]\|E_i^{\rm out}\|_2 .
$$
This is a finite-configuration comparison with a spatially filtered tangential central velocity. The remaining term depends explicitly on spatial curvature; $p_\infty(P)E_i^{\rm out}$ has not been identified with the interacting Hamiltonian flow.
