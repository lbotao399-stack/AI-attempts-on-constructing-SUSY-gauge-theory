# Two spatial clover–gluino insertions and their transfer-time differences

OpenAI Codex for Li Botao. Use the original signed Wilson thermal trace at $|m|\le1/2592$, spatial periods at least three, $n\ge3$ time slices, $V=nV_s$ sites, and $\beta=4/g^2\ge2$. Use the [pressure bound](physical_running_pressure.md) with $B=1+(n^{-1}+V^{-1})\log\beta$. Keep the based **spatial** clover of the [original current](../../../stage30_20261124/wilson/ward/current_and_ward.md). Divide each dimensionless clover by $g$, as in the separated Ward test. For each spin projection form one row by contracting this clover with the original adjoint gluino at the same time, with deterministic spatial profile $f(x)$ in fine row units. Magnetic blades and a fixed sum over the three magnetic planes cost a numerical constant. The resulting single-slice source is gauge invariant. Additional rows on that slice may depend on all of its spatial links and have specified deterministic upper bounds on their row norms; their combined insertion must preserve the physical space. Map all same-slice rows together with the original Grassmann ordering. A bounded gauge spectator of supremum one on that slice is also allowed.

Denote the exact transfer insertion by $O_f$. Write $O_h$ for another such complete insertion and $T$ for the positive physical Wilson transfer, with positive trace $Z_T=\operatorname{Tr}T^n$. For $0<t<n$ define
$$
 C(t)=Z_T^{-1}\operatorname{Tr}(O_f T^t O_h T^{n-t}).
$$
At integral separations this is the normalized signed original correlator with the inherited ordering sign. With no additional rows, put $L_f=(\sum_{x\ {\rm spatial\ sites}}|f(x)|^2)^{1/2}$; for extra bounded rows multiply it by their fine row norms and the corresponding constants in the [complete coincident-source bound (8)](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md). Define $L_h$ from the second insertion in the same way. For every positive integer $r$,
$$
 |C(t)|\le C_0 B L_f L_h,\qquad
 |C^{(r)}(t)|\le C_0 B L_f L_h\,r!\,[\min(t,n-t)]^{-r}.           \tag{1}
$$
In particular, for $r<t<n$ the $r$th backward difference has magnitude at most $C_0 B L_fL_h\,r!\,[\min(t-r,n-t)]^{-r}$. At fixed time fraction on cubic physical logarithmic refinement these differences gain one inverse power of $N$ per difference. The estimate is uniform over the entire signed mass interval.

**One-slice estimate.** At each gauge configuration the squared clover magnitude is at most a fixed constant times the sum of the four plaquette defects $1-\operatorname{tr}_{\mathbf2}(U_P)/2$. Indeed for a unit quaternion $W$ with real part $u$, its imaginary part has square $1-u^2\le2(1-u)$. Use the clover average, squared-norm convexity, and the unitarity of the based transports. It follows that the squared fine norm of the actual clover–gluino row is bounded by
$$
 C g^{-2}\sum_{x\ {\rm spatial\ sites}}|f(x)|^2
       \sum_{P\ {\rm clover\ plaquettes\ at}\ x}
                [1-\operatorname{tr}_{\mathbf2}(U_P)/2].
$$
The exact coincident-source bound is pointwise on the spatial gauge links and charges this row only by its norm. Thus both $O_f^*O_f$ and $O_fO_f^*$ are bounded as positive operators by this scalar multiplication times the other row factors. Taking the true one-slice thermal expectation and using (3) of the pressure bound, $g^{-2}/\beta=1/4$ gives
$$
 \max\{\operatorname{Tr}(T^n O_f^*O_f),\operatorname{Tr}(T^n O_fO_f^*)\}
    \le C B L_f^2 Z_T .
$$
The estimate holds for the full signed spacetime law after integrating its other fields. It does not require a sign choice at fixed gauge background.

**Time regularity.** For $z=t+iy$ compute the trace in a $T$ eigenbasis, retaining positive eigenvalues $\lambda_i$. On the open strip both time powers kill the kernel. The absolute square sum for either matrix of insertions is bounded using the weights
$$
 \lambda_i^{n-t}\lambda_j^t\le (1-t/n)\lambda_i^n+(t/n)\lambda_j^n .
$$
Cauchy–Schwarz on the product of the two matrix elements therefore bounds $|C(z)|$ by $C_0 B L_fL_h$ using the two orientations of the preceding one-slice bound. The phases from $y$ have modulus one. The same majorants, summed against the squared matrix elements, give locally uniform convergence of the eigenvalue series on the open strip by domination with the two endpoint weights. It defines a holomorphic function there. Cauchy's integral formula on any smaller disk centered at $t$ proves (1) by increasing the radius to $\min(t,n-t)$. The finite-difference statement follows by integrating $C^{(r)}$ on the translated unit $r$-cube. At a single coincident time a polynomial with both clovers must use the actual coincident map, whose direct bound follows from the same one-slice defects and Cauchy–Schwarz.

For a prescribed physical spatial row one inserts its actual fine profile, for example $a^{3/2}f(ax)$ in the slice norm of (10) of the source map. The bounds apply to the magnetic part of the local current and the spatial gluino-glue spectator at physical time separation. A dimensionful field strength has the further factor $a^{-2}$. Electric clovers, link-split time correlations and the signed cancellations needed for the full supercurrent defect require additional estimates.
