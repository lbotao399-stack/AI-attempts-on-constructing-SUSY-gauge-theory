# Absolute full Wilson mass column at prescribed physical time and spatial momentum

Use the physical thermal Wilson regulator and notation of [the slice bound](critical_mass_physical_time_slice_lower.md), with $m$ in any fixed compact subinterval of $(-1,\infty)$. At the sink use the complete six-clover mass spinor $\chi$, summed over its spatial slice. At the source use the original complete magnetic spectator or $\chi$, either at a specified site or independently summed over its spatial slice. Each spatial sum may carry any prescribed plane-wave phase of modulus one, including zero momentum. Let $\mathcal H_r$ be the resulting original undivided four-spin matrix, with the original $1/g$ at each end and the spatial sums taken before its norm. For some finite $P=P(K)$ and each input spinor $h$ of norm one, every $3\le r\le N-3$ satisfies

$$
 \frac{\int e^{-\beta E}\|\mathcal H_rh\|\,dU}
      {\int e^{-\beta E}|P_{m,s}|\,dU}
       \ge c g^{-2} N^{-P} C^{-1-\max(r,N-r)}.                      \tag{1}
$$

This includes the point magnetic source and exact zero spatial momentum of the sink in the [original Ward mass column](../mass_root/separated_point_split_ward_mass.md). If each of two plane waves is normalized in the spatial $\ell^2$ norm, the left side and its lower bound take the common factor $N^{-3}$. The same lower holds divided by the physical signed partition $Z_{m,s}>0$. The spin matrix precedes the two prescribed spin traces; the integral in (1) takes its norm before gauge averaging.

**The two ends of an electric face.** Fix an elementary temporal plaquette crossing from sink slice $t$ to $t+1$ or $t-1$. Multiply each of its four fundamental links by an independent center sign, and extract the coefficient of their product by averaging against that product on the sixteen signs. A clover leaf acquires one sign for each shared link. Only this plaquette has all four. In the summed mass row it occurs at both ends of its spatial edge in slice $t$, with the same ordered-plane orientation. The two based holonomies are cyclic conjugates; their imaginary adjoint vectors are related by transport along the shared spatial edge. Consequently the extracted four-spin row is, with the original common fixed leaf coefficient, precisely

$$
    g^{-1}\gamma_0\gamma_i\,v\cdot
       [f(x)u(x)+U_i(x) f(x+\hat i)u(x+\hat i)] .                  \tag{2}
$$

Here $i$ labels the spatial edge $x,x+\hat i$, $U_i(x)$ transports color in the adjoint from its second vertex to its first, $v$ is the based electric leaf color there, and $f$ is the sink profile. Reversing its boundary traversal uses the common orientation sign at both vertices. The upper and lower temporal faces on this edge give two separate tests of the same bracket. The unitary spin blade can be removed in each squared norm.

**A finite cube test.** Take the eight vertices of one elementary spatial cube on $t$. Its twelve internal edges, with both temporal faces, give a real $24\times24$ matrix via (2) on the $24$ color coordinates, initially with $f=1$ and the fixed nonzero leaf and coupling factors omitted. Its determinant is a nonzero polynomial in the fundamental quaternion coordinates of its finite patch of links. For an explicit test put all vertical links incident to these vertices equal to identity. Choose each spatial edge in slice $t$ to have diagonal adjoint matrix with diagonal entries $s_i^1,s_i^2,s_i^3\in\{-1,1\}$ of product one. The spatial links on slices $t+1,t-1$ can then be chosen separately for each edge to prescribe the two electric plaquette holonomies, because each of those temporal faces contains its own unique edge in the adjacent layer. Choose their two color vectors to be the two coordinate directions with component labels different from $i$. All these choices are fundamental $SU(2)$ links: every diagonal proper sign rotation has a lift and each unit imaginary quaternion is an allowed plaquette.

Use cube coordinates $x_1,x_2,x_3\in\{0,1\}$. Among entries with color label different from the edge direction, set

$$
  s_3^1(x)=(-1)^{x_2},\qquad s_3^2(x)=(-1)^{x_1},\qquad
  s_2^3(x)=(-1)^{x_1},
$$

and set every other such entry to $+1$. Determine each diagonal entry $s_i^i$ by the product-one rule. For each color $j$ the observed edges are exactly those in the two directions perpendicular to $j$. The two square faces normal to $j$ then separately have product of signs $-1$. A color in the observation kernel would satisfy $u^j(x)=-s_i^j(x)u^j(x+\hat i)$ along every edge of each of these squares. Multiplication around its four edges forces the value at each vertex to vanish. This proves injectivity on all $24$ coordinates, and tensoring with the identity proves it for all four spin components after the blades in (2) are removed.

The polynomial determinant is real analytic on a fixed finite product of $SU(2)$ groups and is nonzero at this test. Its Haar sublevel probability is at most $C v^\alpha$ for modulus below $v$, with constants independent of $N$ and of the exterior links. To see this directly, in an analytic chart around each zero some finite directional derivative of order $k$ is nonzero, since the group product is connected and the determinant is not identically zero. Shrink to a box with the modulus of that real derivative bounded away from zero. The one-variable sublevel bound $C v^{1/k}$ on lines follows by the divided difference formula on $k+1$ sublevel points separated by a fixed multiple of $v^{1/k}$; otherwise $k$ intervals of that length cover the sublevel. Integrate transverse coordinates with bounded chart density. Finitely many boxes cover the compact zero set, and the complement of their interiors away from zero has determinant bounded below. All matrix entries are uniformly bounded, so on success its least singular value is at least $c v$.

Conditioning on all links outside this fixed patch, the local Haar-to-absolute-vacuum comparison costs $C e^{C_0\beta}$, by the [bounded-degree Pfaffian argument](critical_mass_physical_spectator_overlap.md). The number of varied links and affected plaquettes is fixed. Taking $v=N^{-p_1}$ for sufficiently large fixed $p_1(K)$ and using a union bound over all $N^4$ cubes leaves total failure $O(N^{-8})$. Center flips leave each spatial adjoint link invariant and independently change electric observations only by row signs, so this cube success condition is invariant under all these flips. On its intersection with the [single-leaf color event](critical_mass_physical_time_slice_lower.md), the normalized absolute mass is at least $1-CN^{-8}$. Every sink vertex lies in eight cubes and every measured edge in a bounded number. Summing their squared estimates gives, for every sink slice and every spin–color field $u$ on it,

$$
  \sum_{\substack{p\ \mathrm{electric\ faces}\\p\ \mathrm{incident\ to\ the\ slice}}}
         \|\chi_p(f)u\|^2\ge c g^{-2}N^{-2p_1}\|fu\|^2 ,             \tag{3}
$$

where $\chi_p(f)$ is exactly the extracted row (2). Multiplication by any spatial plane wave preserves the norm on the right. The cover works at either parity of $N$.

**Original cofactor.** At the source select the positive-positive spatial plaquette in a fixed plane based at the prescribed source point. Extract its four-edge center character. For a point source precisely its single leaf survives. For a plane-wave source, the coefficient has four spin–color inputs supported on the distinct vertices of that same plaquette. Each is a fixed unitary blade and color transport times the same magnitude of the leaf vector, times the local phase and $1/g$. Applied by transpose to $h$ their direct-sum norm is at least $c g^{-1}N^{-p_2}$ on the single-leaf event, where $p_2=12+144/K$. This applies to both allowed complete source rows. Charge conjugation preserves this norm.

Act on this source by the exact slice inverse bound (1) in the linked theorem. Estimate its image by (3) and dominate its Hilbert direct-sum norm by the sum of its individual spin norms. After multiplication by $|P_{m,s}|$ this gives a lower $c |P_{m,s}|g^{-2}N^{-p_1-p_2}C^{-1-\max(r,N-r)}$ on the common event. At exact zeros this lower is zero and the undivided cofactor is polynomial. For each selected sink face, its four-edge character and the source character have disjoint patches. In the full two-row matrix their eight-sign coefficient equals exactly that selected pair applied to the original undivided bare cofactor: every adjoint matrix is unchanged. At most $48$ plaquettes are affected by the eight flips, giving weight comparison $e^{96\beta}$. Haar invariance and the common event's center invariance bound each selected pair integral by $e^{96\beta}$ times the integral of $\|\mathcal H_rh\|$ on that event. There are $6N^3$ sink faces. This proves (1), for example with $P=p_1+p_2+3+384/K$. Repeating the first-approach mesh selection after adding the two successful events gives the same estimate on its matched positive subset relative to that subset's own vacuum. The unconditioned signed spin projections and their relative signs require additional information.
