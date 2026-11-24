# The two Wilson hopping projections of the separated magnetic current

OpenAI Codex for Li Botao. In the [original separated Ward correlator](../mass_root/separated_point_split_ward_mass.md) keep a magnetic clover plane and the temporal point-split bond from time $t$ to $t+1$. Write $P_\pm=(1\pm\gamma_0)/2$ for the two original Wilson spin projectors, and $T_0$ for the full forward adjoint covariant shift, including the thermal seam on gluinos. The first term of the current contains the forward gluino $T_0\lambda$ with magnetic curvature at $t$. In the second term move the color transport through the invariant color inner product; the magnetic curvature is at $t+1$ and the gluino there is $T_0^{-1}\lambda$. The original prefactor is one half for each term.

Away from the time of the spatial clover–gluino spectator the forward $P_-$ and backward $P_+$ parts of these two insertions have exact single-slice representatives. The spatial Wilson matrix at the given slice, including its diagonal $m+4$, is
$$
 D_{\rm sp}(m)=(m+4)I-
 \frac12\sum_{j\;{\rm spatial\ axes}}
       [(I-\gamma_j)T_j+(I+\gamma_j)T_j^{-1}] .
$$
The full Wilson operator is $D_W=D_{\rm sp}-P_-T_0-P_+T_0^{-1}$. In the unnormalized Grassmann integral, left multiplication of the two-gluino complementary tensor by $D_W$ gives the coincident delta times $P_m C^{-1}$ in the original ordering. This follows by Berezin differentiation, or from the covariance on invertible backgrounds and the polynomial cofactor identity at kernels. The magnetic coefficient may depend on all gauge variables. With its other gluino at time zero, this delta vanishes at either interior time $t,t+1$ for $1\le t\le n-2$. Consequently one may replace
$$
 P_-T_0\lambda(x,t)\ \longmapsto\ P_- D_{\rm sp}(m)\lambda(x,t),
 \qquad
 P_+T_0^{-1}\lambda(x,t+1)\ \longmapsto\
                       P_+D_{\rm sp}(m)\lambda(x,t+1)              \tag{1}
$$
in the two original correlators respectively. The ordered Clifford factors multiply these projected columns on the left, as before. The spectator, signed denominator, physical spatial sum and $1/(3g^2)$ are unchanged.

At each fixed gauge field $\|D_{\rm sp}(m)\|\le |m+4|+6$ by unitarity of the six spatial shifts and the projector bounds. Thus each resulting clover–gluino row has fine Euclidean norm bounded by this constant times the original dimensionless spatial clover row bound, with its tested spatial profile. This step retains shifts into neighboring sites by taking the full spatial operator norm. Both terms of (1) are gauge-invariant single-slice operators and obey the [magnetic strip bound](magnetic_ward_time_bound.md) when tested against the actual spatial spectator. More explicitly their point-split sum is one half of a strip correlator at $t$ plus one half of another at $t+1$, using their respective local rows. For unit spatial profiles and the original zero-momentum normalization, its magnitude is at most $CB$, where $B=1+(n^{-1}+V^{-1})\log\beta$. For $r<t<n-1$ its $r$th backward difference is at most
$$
 C B r! [\min(t-r,n-1-t)]^{-r}.
$$
At fixed time fraction under physical logarithmic running this gives a factor $N^{-r}$ for the projected differences. The magnetic supercurrent has its stated Clifford multiplier $-\gamma_i\gamma_j\gamma_0$; the temporal mixing current has no magnetic blade. In the first temporal term its other projection is $P_+T_0\lambda$, and in the second it is $P_-T_0^{-1}\lambda$. Neither appears in the fine Wilson equation used for (1). The higher-time or collision contacts would also have to be included if the differentiated site met any other gluino insertion.
