# One electric bond, the charged complement, and time replication

Independent derivation by OpenAI Codex. Use the [signed electric Wilson transfer](../wilson_signed_electric_flux/README.md), $\beta=4/g^2\ge4$, $N\ge3$ and $|m|\le1/2592$. Let $e=(x,y)$ be one oriented spatial bond. Its Peter–Weyl label is $l=0,1,\ldots$ and its projection $P_l$ commutes with both endpoint gauge actions. The one-link temporal kinetic eigenvalue is $\lambda_l(\beta)=2 e^{-\beta} I_{l+1}(\beta)/\beta$. Write $Q(l)$ for the electric measurement at one transition in the ordinary physical thermal trace, and $Z_1$ for the original partition with antiperiodic time.

## The exact time root

Put $B=vF_{\rm can}$, the positive spatial Wilson and fermion multiplication, and $T=K^{1/2}BK^{1/2}$ for kinetic convolution $K$. On the invariant Hilbert space the positive transfer $T'=B^{1/2}KB^{1/2}$ has the same nonzero eigenvalues. A single Fourier projection at the kinetic step marks the positive operator $A=B^{1/2}K^{1/2}P_l K^{1/2}B^{1/2}$. Schatten Hölder yields, for even or odd periods alike,

$$
 Q(l)=\frac{\operatorname{Tr}_{\rm phys}(A(T')^{N-1})}{Z_1}
 \le\left[\frac{\operatorname{Tr}_{\rm phys}(P_l T P_l)^N}{Z_1}\right]^{1/N}.
$$

Indeed $A$ and the compression $P_lTP_l$ are the two products of a map and its adjoint. Here and below the trace of the power is intended.

## Disconnecting the spatial bond in fixed gauge-charge sectors

Delete the four spatial plaquette weights incident on $e$ and scale the two spatial fermion hops on $e$ to zero. Denote the resulting multiplication and transfer by $B_0,T_0$; the bond's temporal convolution is retained. Its spatial gauge link is absent from $B_0$. The ratio of the scalar magnetic multiplications lies between $e^{-8\beta}$ and one. While varying the fermion bond strength in $[0,1]$ the spatial shifts, including spin seams and the link with reduced strength, are contractions. The logarithmic one-slice bound in quadratic-form order follows from the [exact coherent source norm, Eq. (8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md): the derivative inserts the original bond bilinear, a sum of six Schmidt pairs of unit site rows. The bound on the density-normalized derivative is $6(18145/81)$. Integrating the upper and lower differential inequalities on each fixed vector yields

$$
 e^{-8\beta-6(18145/81)} B_0\le B\le e^{6(18145/81)} B_0.
$$

These are full kinematic-space inequalities. They survive congruence, gauge projection, adjoining identity transfers on finite exterior charge spaces, and compression to a fixed $P_l$. Positive eigenvalue min–max applies to traces of powers; it does not require an operator-order comparison of powers.

Since $B_0$ is independent of $U_e$, the kinematic space separates into $L^2(SU(2))$ and the complementary gauge–Fock space, and $T_0=K_e\otimes T_{\rm rest}$. The physical subspace still couples the two factors. The $l$ sector of $L^2(SU(2))$ is the endpoint representation $V_{l/2}\otimes V_{l/2}^*$ of the two local gauge groups. Thus, writing $Z_{{\rm rest},l}$ for the trace of $T_{\rm rest}^N$ with precisely these static charges and the full original Gauss constraints,

$$
 \operatorname{Tr}_{\rm phys}(P_l T_0 P_l)^N
       =\lambda_l(\beta)^N Z_{{\rm rest},l},\qquad
 Z_0=\sum_{k\,\mathrm{representations}}
         \lambda_k(\beta)^N Z_{{\rm rest},k}.
$$

The representation dimensions are already included by the invariant trace. Introduce the same pair of static charges on the full original graph and write $Z_{{\rm stat},l}(T)$ for its positive thermal trace. For $T_0$ the contribution where the actual detached bond has label zero is $\lambda_0(\beta)^N Z_{{\rm rest},l}$. Positivity and the uniform lower one-slice comparison bound this from above by $e^{(8\beta+6(18145/81))N}Z_{{\rm stat},l}(T)$. Combining with the upper comparison on the marked trace gives the original-time inequality

$$
 Q(l)\le e^{8\beta+12(18145/81)}\,
 \frac{\lambda_l(\beta)}{\lambda_0(\beta)}
 \left(\frac{Z_{{\rm stat},l}(T)}{Z_1}\right)^{1/N} .
$$

The two static characters have product norm at most $(l+1)^2$. With nonnegative mass their fixed-holonomy Wilson measure is nonnegative and $Z_{{\rm stat},l}(T)\le(l+1)^2 Z_1$. At arbitrary signed mass quantize the *reconnected homogeneous model* in one spatial direction. The two old temporal Polyakov characters are gauge-invariant, bounded slice multiplications. Quantization represents the original spatially periodic spin by the parity trace, with ordinary partition $Z_2$ after that one spin flip. Physical Schatten Hölder, or its single-slice version if the characters share a slice, gives $0\le Z_{{\rm stat},l}(T)\le (l+1)^2Z_2$. No reflection positivity of an inhomogeneous cut transfer in a rotated direction is needed.

## Tail and second moment

Put $H=N^{-1}\log(Z_2/Z_1)\ge0$. The preceding inequality implies

$$
 Q(l)\le e^{C\beta+H}(l+1)^{2/N}\lambda_l(\beta)/\lambda_0(\beta).
$$

The integral of the Wilson weight on the ball of class angles at most $\beta^{-1/2}$ bounds $\lambda_0$ below by $c\beta^{-3/2}$. The series for $I_{l+1}$ gives $I_{l+1}(\beta)\le (\beta/2)^{l+1}\exp[\beta^2/(4(l+2))]/(l+1)!$. Hence if $l\ge C_0\beta$ for a sufficiently large absolute $C_0$, all powers of $l,\beta$ and the factor $e^{C\beta}$ are absorbed, leaving $Q(l)\le\exp[H-c l\log(1+l/\beta)]$. In particular the bound is at most $e^{-c' l}$ above

$$
 L=C_1\left(\beta+\frac{H}{\log(2+H/\beta)}\right).
$$

Indeed $l\log(1+l/\beta)\ge 2H/c$ on that range, by separating bounded $H/\beta$ from large $H/\beta$ and using $\log(1+x/\log(2+x))\ge\tfrac12\log x$ for sufficiently large $x$. Below $L$, rationalization gives

$$
l(l+2)\le (2\beta+L+2)(\sqrt{\beta^2+(l+2)^2}-\beta).
$$

The existing uniform bound on the expectation of this last factor, [Eq. (9)](../wilson_signed_electric_flux/README.md), and the exponential high tail prove $\mathbb E_Q[l(l+2)]\le C(\beta+H/\log(2+H/\beta))$. Thus $\log(Z_2/Z_1)\le C\beta N$ suffices for an order-$\beta$ second moment. The nonnegative-mass result also follows by omitting $H$ via the original positive measure. On arbitrary signed masses the prior area bound $\log(Z_2/Z_1)\le CN^3$ supplies an unconditional period-dependent estimate. Neither that area bound nor the finite-coupling spectral estimate proves $H\le C\beta$ at the candidate tuning.

**Minimum of the two free energies and the second logarithm.** The exact time root also admits a direct spacetime numerator bound. In each marked transition replace the one Wilson plaquette weight by $(l+1)\lambda_l\chi_{l/2}(U_p)$. The original weight on this plaquette is at least $e^{-2\beta}$ and $|\chi_{l/2}|\le l+1$. Taking absolute values only at this stage gives $Q(l)\le e^{2\beta}(l+1)^2\lambda_l(Z_{\rm abs}/Z_1)^{1/N}$. Together with the static bound this gives

$$
Q(l)\le e^{C\beta+h}(l+1)^2\lambda_l/\lambda_0,
\qquad h=N^{-1}\min\{\log(Z_{\rm abs}/Z_1),\log(Z_2/Z_1)\},
$$

using $\lambda_0\le1$. The same cutoff $L$ now uses this $h$. In the reference law $p_\beta(l)=(l+1)^2\lambda_l$, assign an auxiliary integer uniformly from the weights $-l,-l+2,\ldots,l$ in each representation. Its moment-generating function evaluated at real $z$ is exactly $e^{\beta(\cosh z-1)}$ by the character expansion at $\operatorname{diag}(e^z,e^{-z})$, convergent absolutely by the Bessel power series. At least $(l+1)/4$ weights are $\ge l/2$. Chernoff with the scalar optimum therefore yields

$$
\Pr_{p_\beta}(l\ge a)\le4\exp[-\beta J(a/(2\beta))],\qquad
J(x)=x\operatorname{arsinh}x-\sqrt{1+x^2}+1.
$$

In fact $J(x)=\int_0^x\operatorname{arsinh}t\,dt\ge(x/2)\log(1+x/2)$. Consequently a positive constant times $l\log(1+l/\beta)$ has uniformly bounded exponential moment under $p_\beta$, by integrating its exponential tail. The bounded relative entropy of $Q$ with respect to $p_\beta$ gives $\mathbb E_Q[l\log(1+l/\beta)]\le C$. For integers $1\le l\le L$, $(l+2)/\log(1+l/\beta)\le C[\beta+L/\log(2+L/\beta)]$, using monotonicity of $x/\log(1+x)$ and handling $l\le\beta$ directly. Summing the uniform exponential high tail above $L$ proves

$$
\mathbb E_Q[l(l+2)]\le C\left(\beta+
                 \frac{h}{\log^2(2+h/\beta)}\right).
$$

## The signed temporal clover and gluino in the original Hilbert space

Use $D^j=L_e^j+R_{e'}^j$ for the sum of left and right electric generators on the outgoing and incoming bonds of one axis at the source site, in the normalization of [the clover transfer identity, Eqs. (1)–(2)](../wilson_temporal_clover_sources/README.md). These generators are skew adjoint, commute with $K$, and transform by the adjoint color at that site. First, the exact identity

$$
\operatorname{Tr}P T^{N-1}(D^j)^\dagger T D^j
=\operatorname{Tr}P T^N(D^j)^\dagger D^j
+\tfrac12\operatorname{Tr}P T^{N-1}[D^j,[D^j,T]]
$$

follows by expanding the double commutator and cycling the two terms containing $(D^j)^2$. Here $P$ is the physical projector; no exchange of an individual colored $D^j$ with $P$ is involved. At fixed cutoff the smooth kinetic factors justify cyclicity for these derivatives, using finite spectral cutoffs before passage to the smooth kernels. The commutator is $K^{1/2}((D^j)^2B)K^{1/2}$ with the ordinary differentiated multiplication. After summing colors its normalized trace is the positive spatial-slice state of the operator $B^{-1/2}((D^j)^2B)B^{-1/2}$ summed over $j$. Indeed $T'=B^{1/2}KB^{1/2}$ is the representation of that state. In differentiating $B=vF_{\rm can}$ one has

$$
 |D^j\log v|\le C\beta\sum_{p\,\mathrm{incident\ spatial\ plaquettes}}\sqrt{u_p},
 \qquad |(D^j)^2\log v|\le C\beta,
 \qquad u_p=1-\operatorname{tr}_{\mathbf2}U_p/2 .
$$

The first inequality differentiates the plaquette quaternion under the edge rotations, and the second follows from its uniformly bounded second derivatives. The spatial positive-slice pressure tilt by $+\beta\sum_p u_p/2$ on that plane yields $\langle u_p\rangle_m\le C/\beta$ by the pure one-plane comparison. The Fock terms $F_{\rm can}^{-1/2}(D^jF_{\rm can})F_{\rm can}^{-1/2}$ and the corresponding second derivative have bounded pointwise norm: differentiating the joint coherent polynomial inserts finitely many two- and four-row terms on the two incident bonds. Apply the exact coincident row bounds before any trace. Hence the total normalized double-commutator correction above is bounded in absolute value by $C\beta$. The diagonal generator trace is bounded by $C\mathbb E_Q[l(l+2)]$ by the two bond Casimirs and Cauchy–Schwarz. Substitution in the clover identity yields a two-sided bound $|\langle |F_{0i}|^2\rangle_m|\le C[\beta+h/\log^2(2+h/\beta)]/\beta^2$ throughout the signed domain. This yields $C/\beta$ whenever $h\le C_0\beta$, for example for all allowed signed masses when $\beta\ge cN^2$ by the original spatial spin-area estimate.

For an electric gluino source in the original time transfer, its annihilation component has exactly $T_{O^j}=c^jT$ and its creation component $T_{O^j}=T c^{j\dagger}$, up to the fixed spin coefficients. Indeed in canonical normalization the [one-row Berezin map, Eq. (2)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) is $c^j F_{\rm can}$ or $F_{\rm can} c^{j\dagger}$, and $c^j$ commutes with the gauge convolution. These fixed site operators commute with the gauge-variable derivatives $D^j$. For each component rearrange the two half-clovers without commuting $c^j$ through $T$:

$$
\begin{aligned}
c^j (D^j T+T D^j)&=2(c^jD^j)T-c^j[D^j,T],\\
(D^j T+T D^j)c^{j\dagger}&=2T(D^j c^{j\dagger})+[D^j,T]c^{j\dagger}.
\end{aligned}
$$

Sum over the adjoint color and divide by $\beta$ as required for a full electric clover. Both $J=\sum_{j\,\mathrm{colors}}c^jD^j$ and its adjoint act on the physical space. Their two thermal quadratic forms $\langle J^\dagger J\rangle,\langle JJ^\dagger\rangle$ are bounded by a fixed multiple of $\mathbb E_Q[l(l+2)]$: apply Cauchy–Schwarz over three colors, the contraction bound for each $c^j$, and the commutation of $D^j$ with $c^j$. This part of the source is a physical insertion next to one full time step.

Write $B^{1/2}K^{1/2}=U T^{1/2}$ for the polar decomposition. The partial isometry is unitary on the closures of the ranges, which are dense because $K$ is injective and $B$ is boundedly invertible at each finite cutoff. It intertwines the original gauge projection and $UTU^\dagger=T'$. The other part of the annihilation source is $T^{1/2} U^\dagger Y U T^{1/2}$, with

$$
 Y=\sum_{j\,\mathrm{colors}}
    (B^{-1/2}c^j B^{1/2})(B^{-1/2}(D^jB)B^{-1/2}).
$$

The creation remainder is the corresponding adjoint. The first factor in each summand has uniform pointwise norm by the half-conjugated CAR bound. The second is $(D^j\log v)I$ plus the bounded Fock bond source. The color sum is physical. Consequently $Y^\dagger Y$ and $YY^\dagger$ have physical $T'$-thermal expectations bounded by $C\beta$, by the same spatial plaquette estimate. A magnetic source has the same centered transfer form with pointwise insertion norm bounded by $C|F_{ij}|$, and both its quadratic expectations are at most $C/\beta$ by the magnetic contact bound.

For two gluino sources with non-overlapping time slabs and no common plaquette contact, the preceding expansion reduces every term to two physical operators $X,Y'$ separated by $T^a,T^{N-a}$ with $0\le a\le N$, including half-step shifts. In the physical trace Hilbert–Schmidt Cauchy–Schwarz followed by log convexity gives

$$
\frac{|\operatorname{Tr}_{\rm phys}(X T^a Y' T^{N-a})|}{Z_1}
\le \max\{\langle X^\dagger X\rangle,\langle XX^\dagger\rangle\}^{1/2}
      \max\{\langle (Y')^\dagger Y'\rangle,\langle Y'(Y')^\dagger\rangle\}^{1/2}.
$$

Indeed the two positive Hilbert–Schmidt factors are spectral sums of squared matrix elements times $\lambda_i^{N-a}\lambda_j^a$, each no larger than the maximal endpoint by Hölder. This applies to unbounded $J$ by finite spectral truncation and its finite thermal quadratic forms. Inserting the two factors $1/\beta$ when both sources are electric yields $C[\beta+h/\log^2(2+h/\beta)]/\beta^2$. A mixed source uses the geometric mean with the magnetic bound. Thus two full magnetic-plus-electric gluino sources, in particular the original full current and its curvature–gluino probe at separated times, satisfy the same uniform upper bound in absolute value at arbitrary signed mass. Their normalization by $1/g$ at both ends is uniformly bounded whenever $h\le C_0\beta$. This controls the signed spacetime correlation; the derivation leaves the separate-link absolute Pfaffian minors out of the observable.

## A physical phase-space bound on separated currents

The following independent physical phase-space estimate is also available without estimating the static partition. Keep spatial period $N$ but vary the thermal period $M\ge3$ using the same transfer. The original signed electric entropy proof is valid on this rectangle; the spatial independent-set density is still $\lfloor N/2\rfloor/N$, every translated quantity has multiplicity $MN^3$, and comparing the pure orientation couplings allows arbitrary periods. Normalize $\widetilde T=T/\|T\|_{\rm phys}$ and $z(M)=\operatorname{Tr}_{\rm phys}\widetilde T^M$, so $z(N)\ge1$. At every such $M$ the entropy moment gives $\mathbb E[l\mathbf1_{l>A\beta}]\le C_A$ and $\mathbb E[l^2\mathbf1_{l\le A\beta}]\le C_A\beta$ at any fixed $A>0$.

Clip the two bond representations in $J$ at $A\beta$ separately. For a tail term of $J/\sqrt\beta$, split $|D_e^j|^{1/2}\mathbf1_{l>A\beta}$ on both sides of its polar sign, and apply Hilbert–Schmidt Hölder to its sandwich by $P\widetilde T^{M/2}$. The fixed site $c^j$ and its adjoint are contractions commuting with this absolute derivative and its polar sign. Hence the trace norm of this compressed sandwich is at most $\operatorname{Tr} P\widetilde T^M |D_e^j|\mathbf1_{l>A\beta}/\sqrt\beta\le C z(M)/\sqrt\beta$. This argument splits each colored term before summing and compares both Hilbert–Schmidt norms using the original physical thermal state. It avoids any operator-order claim about the absolute value of a sum. The clipped $J/\sqrt\beta$ and the canonical force or magnetic terms above have both positive quadratic expectations bounded by $C$.

For a two-point function with actual transfer gaps $a,N-a\ge M$, the mixed-time sandwich of a high term has Hilbert–Schmidt norm at most $C z(M)/\sqrt\beta$ by multiplying the short symmetric sandwich by contractions. The low and other terms have Hilbert–Schmidt norm at most $C\sqrt{z(N)}$ by the positive spectral endpoint bound. Dividing by $z(N)$ gives bounded normalized two-point functions if $z(M)^2/z(N)\le C\beta$. With $z(M)^2/z(N)=o(\beta)$ the clipping error tends to zero. For a fixed number of distinct time sources with all gaps (including half-step shifts) at least $M$, the short symmetric sandwiches of clipped and other terms have trace norm at most $Cz(M)$ by thermal Cauchy–Schwarz at $M$. Splitting all intervening powers and multiplying the Schatten bounds gives uniformly bounded normalized correlations if $z(M)$ is bounded, and the sum of all terms containing a high factor is at most $C_k/\sqrt\beta$ for fixed order $k$. Uniform control of these physical thermal traces on the proposed running trajectory remains to be shown.

## Obstruction to a purely local comparison after disconnecting

At a second temporal kinetic coupling $b$ on this single disconnected bond, leaving everything else fixed, the physical partition is exactly $\sum_k\lambda_k(b)^N Z_{{\rm rest},k}$. In each fixed sector the exterior indeed cancels between two such sums' *summands*. It remains inside the sum in the partition ratio. Gauss projection and local Loewner comparison alone cannot bound that ratio at $b=2\beta$ by an absolute $e^{C\beta N}$.

For a finite explicit test take the complement to contain the singlet and one dual copy of the endpoint representation of spin $L/2$. Give its positive transfer eigenvalue $\lambda_L(\beta)/(2\lambda_0(\beta))$ in the former sector and one in the latter. The joint physical subspace has exactly one vector in each of the $0,L$ bond sectors. All local spatial interactions of the distinguished bond are zero; the Gauss projection and positive transfer are exact. The physical probability of $L$ at the starting coupling is $(1+2^{-N})^{-1}$ and the one-bond partition ratio is at least

$$
 (1+2^{-N})^{-1}\left(\lambda_L(2\beta)/\lambda_L(\beta)\right)^N.
$$

At fixed $\beta$ the Bessel power series gives $\lambda_L(2\beta)/(2^L\lambda_L(\beta))\to e^{-\beta}$ as $L\to\infty$. Thus the ratio can exceed every fixed local cost. The test concerns an arbitrary positive charged complement; realizing such an exterior in the homogeneous Wilson–Majorana lattice is a distinct problem. For that physical model the original-time static-pair inequality above isolates the additional dynamical input: a bound of the form $\log(Z_{{\rm stat},l}/Z_1)\le N(C\beta+c l\log(1+l/\beta))$ with $c$ strictly below the factorial decay coefficient would already control the high tail, without a bound on every exterior sector separately.
