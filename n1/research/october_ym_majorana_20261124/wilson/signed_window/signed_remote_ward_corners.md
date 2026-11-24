# Remote electric clover corners with a kernel-facing temporal gluino

OpenAI Codex, Wilson agent for Li Botao. In the signed thermal Wilson theory at $g^2=K/\log N$, $K>0$, $m_N\to0$, take the temporal point split of the [original Ward current](../mass_root/separated_point_split_ward_mass.md). Of the two electric clover corners in the *past* slab of its lower endpoint, retain the upper coherent $\psi$ at the upper endpoint. Of the two electric corners in the *future* slab of its upper endpoint, retain the lower coherent $\bar\psi$ at the lower endpoint. Include either spatial orientation, the original temporal transport and the four-corner and two-endpoint coefficients. Pair with the separate original magnetic clover–gluino spectator. With both curvatures divided by $g$, the spatially smeared correlator satisfies
$$
 |\partial_t^r C_{f,h}(t)|
 \le C_K\|f\|_2\|h\|_2\,
       {r!\over [\min(t,N-t)-2]^r},\qquad 2<t<N-2 .
$$
Here $f,h$ are deterministic spatial profiles in fine counting norms, and the current time coordinate is the center of its original split. All summands displaced in time below are at most two fine steps from that coordinate. The backward differences have the corresponding interior bound by integrating this derivative over the translated unit cube. On a compact interval of physical time fractions the zero-spatial-momentum sum against a spectator at one fixed site is $O_{K,r}(N^{-r})$ by translation invariance and $f=h=N^{-3/2}$. The rate uses the true signed normalization, including at $m_N=-b_1g^2$ with fixed $b_1>0$.

**Original paths.** In temporal gauge let $U_+(s)$ be the spatial link from the root in direction $i$ at time $s$, and $U_-(s)$ the inverse of the adjacent positive link directed into the root. Set $W_\pm(s)=U_\pm(s) U_\pm(s+1)^{-1}$. The [four ordered paths of (4)](../../../stage30_20261124/wilson/ward/current_and_ward.md) in the positive plane $0i$ at time $s$ give, in their listed order,
$$
 W_+(s)^{-1},\qquad W_+(s-1)^{-1},\qquad W_-(s-1),\qquad W_-(s).
$$
The two remote corners in each asserted arrangement are thus genuine outgoing- or incoming-bond generators in the slab on the far side of one intervening original slice. The temporal parallel transports become identities on the marked interval in this gauge. Restoring temporal gauge covariance restores the original color contractions.

**Moving the generator across just the intervening slice.** Write $M_s=v_s F_s$ for the full spatial slice weight, $K$ for the central electric convolution and $J_a$ for the selfadjoint endpoint generator at the selected spatial bond and color $a$. Its plaquette factor is $-2iJ_a/\sqrt\beta$ up to the corner sign. For the past slab, $[J_a,K]=[c_a,K]=[c_a,J_a]=0$. In the exact transfer word,
$$
 K J_a M_s K c_a M_{s+1}
   =K M_s K J_a c_a M_{s+1}
      +K [J_a,M_s] c_a K M_{s+1} .
$$
The first term is the [ordinary adjacent kernel-facing insertion](signed_electric_ward_full_strip.md) in the slab $s,s+1$. The second is an actual singlet after summing over the root color, now confined to the slice at $s$. The creation counterpart follows by reversing the open local word and taking its adjoint, with the sign of the corresponding plaquette generator. All other thermal slices and the indicated separated spectator keep their order.

For completeness, use $M=CC^*$ with the canonical factors in the [all-coherent slice estimate](signed_electric_ward_opposite_halves.md). The normalized correction at the unsymmetrized slice cut has the factors
$$
 C^{-1}[J_a,M]c_a C^{-*}
  =\big(C^{-1}[J_a,C]+[J_a,C^*]C^{-*}\big)
      (C^* c_a C^{-*}).
$$
At the adjoint end the corresponding order is reversed. The same slice estimate applies to either creation or annihilation under these conjugations. The part of the first factor from differentiating $v$ is $-i X_a\log v$, where $J_a=-iX_a$. The other two logarithmic Fock derivatives are bounded even operators with exponentially local approximants. Their product with the conjugated bare row is odd and exponentially approximable around the same marked bond. Anticommuting disjoint odd approximants gives operator norm $C\|f\|_2$ for the sum over sites, including the adjoint. The remaining force-weighted linear rows have pointwise squared norm at most $C\sum_{x,a}|f(x)|^2|X_a\log v|^2$ by the bounded one-particle conjugation. The actual positive slice expectation of each squared spatial force is $O(\beta)$ by the single-slice plaquette bound. Multiplication by the original factor $2/\sqrt\beta$ bounds both thermal squares by $C\|f\|_2^2$. The two thermal squares of the magnetic spectator are bounded by $C\|h\|_2^2$. Thermal spectral Cauchy–Schwarz and the strip Cauchy estimate now give the asserted time derivatives and differences. The temporal period is large enough to keep the gauge and spin seams outside the local identity.

The two opposite coherent choices on these remote corners leave $[J_a,M_s]K M_{s+1}c_a^*$, or its reverse, after moving the generator. A colored multiplier then occurs on either side of an electric convolution. The displayed same-slice estimate does not apply to that remaining term.
