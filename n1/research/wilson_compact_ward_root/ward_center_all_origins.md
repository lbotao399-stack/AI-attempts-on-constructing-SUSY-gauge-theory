# A single center average at every physical Ward origin

Wilson–Majorana B08-wilson, [Issue 15][issue], input [b22fcc75][input]. At every required $N=3t\ge36$ there is a common average of **four** fundamental link lifts for even $N$ and **sixteen** for odd $N$ that makes each original one-history Ward row vanish at Haar stiffness, on every adjoint history. The same lifts serve all spatial and temporal origins, both spin projections, every mass, and all four-leaf clovers at $t,t-1,t+1$. The original gauge integral at $\beta=4\log N$ has a corresponding exact weighted sum. The [recorded six-row separation](ward_product_sampling.md) shows why adding this missing center information changes the archive's calibration test.

For a binary vector $h$ on a forward link, a mask $g$ multiplies that fundamental link by $(-1)^{g\cdot h}$, with the binary dot product. The tag of a face is the sum of its four link vectors modulo two. Its clover leaf acquires precisely the sign of this tag under $g$, including for an inverse orientation. Adjoint Wilson hopping, the thermal seam, the oriented Pfaffian and its saturated minors are identical on all lifts. A pair of leaves averages to zero over all masks whenever its two tags differ.

## Four lifts at even period

Divide the periodic time direction into four consecutive blocks labelled by the four different elements of $\mathbb F_2^2$, the two-bit vector space. At $N=4q$ take four lengths $q$. At $N=4q+2$ use $q-1,q+1,q+1,q+1$. The lengths have the same parity and the longest is at most $t-3$ (the first two respective periods are $36,42$). Write $s_j$ for the label at clock $j$. The sum of the four different labels is zero, so the successive partial sums $v_0=0$, $v_{j+1}=v_j+s_j$ are periodic. Leave temporal links unchanged. On the spatial link in direction $i=1,2,3$ with site coordinates $(j,x_1,x_2,x_3)$ use tag
$$
 v_j+\left(\sum_{\substack{1\le k<i\\{\rm earlier\ spatial\ axes}}}x_k\bmod2\right)s_j .
$$
Spatial parity is periodic. Taking the four-link boundary gives $s_j$ on every spatial plaquette. A temporal plaquette between clocks $j,j+1$ has tag $s_j$ or $s_{j+1}$ according to that spatial parity. This also gives the closing temporal plaquette by periodicity of $v$.

At source clock $o$ a leaf uses only endpoint clocks $o-1,o,o+1$. The three sink clocks use only $o+t-2,\ldots,o+t+2$. The cyclic distance between any source and sink endpoint clock is at least $t-3$. No block meets both sets. Every source tag is therefore different from every sink tag. Summation over the four masks cancels each pair on each field.

Four is minimal for universal leaf-pair cancellation even with arbitrary positive weights on lifts. Fix a spatial square at each of three clocks $o,o+t,o+2t$. Under a cancelling law, its three signs have pairwise zero product means by using separation $t$ cyclically. Divide the last two signs by the first. The resulting two binary signs have zero means and zero product mean. Inverting their four binary characters forces probability $1/4$ for each joint value.

## Sixteen lifts at odd period

Use four balanced blocks with lengths $\lfloor N/4\rfloor$ and $\lceil N/4\rceil$. The maximum is at most $t-3$ for odd $N\ge39$. Color each coordinate cycle by elements of $\mathbb F_2^2$: use the clock or coordinate modulo three, with $0,1,2$ the corresponding binary integers. Every admitted period is divisible by three. Call this color $\phi$. Consecutive sites have different colors even across the seam. Order the axes with time first. At each forward link in direction $\nu$ and site $x$, put
$$
 \sum_{\substack{\mu<\nu\\{\rm earlier\ lattice\ axes}}}\phi(x_\mu)
$$
in the two-bit slot of its tail's time block, initially using four such slots. The sum over slots of any face tag in plane $\mu<\nu$ is $\phi(x_\mu+1)+\phi(x_\mu)\ne0$. Its nonempty support meets at most two time blocks. Source and sink supports are disjoint by the separation just proved.

Replace a four-slot tag $(u_0,u_1,u_2,u_3)$ by $(u_1+u_3,u_2+u_3)$, which has four bits. If the difference of two tags maps to zero, its last three slots coincide. For disjoint source and sink supports, a common zero confines both nonempty supports to block zero. A common nonzero value occupies three slots. One leaf then occupies two of these with equal values. Those are all its slots and their sum is zero, contradicting the face calculation. Consequently the sixteen masks on the four compressed bits annihilate each separated pair.

The [independent reviewer][review] obtained the matching lower bound for **uniform averages over elementary abelian binary mask groups**. With at most eight masks the tags can be embedded in $\mathbb F_2^3$. On three spatial slices $t$ apart, take a fixed coordinate two-torus and the tags of its $N^2$ faces. Their binary sum is zero since every edge occurs twice. Pair cancellation at separation $t$ makes the three sets of possible tags disjoint. At least two sets omit zero. In either of those sets, the nonzero tags of odd multiplicity are an odd-cardinality subset of the seven nonzero three-bit vectors with sum zero. It consists of three vectors $i,j,i+j$ or all seven: a singleton has nonzero sum, and the complement of five consists of two distinct vectors of nonzero sum. Thus both disjoint sets contain the nonzero elements of a two-dimensional subspace of $\mathbb F_2^3$. Two such subspaces have a nonzero intersection. This contradiction excludes eight masks in that class.

## Conditional evaluation at the physical stiffness

For each one-history undivided row $R$ let $R_g$ and $E_g$ be its value and the total fundamental Wilson action deficit on lift $g$. The conditional row within this orbit is
$$
 \frac{\sum_{\substack{g\\{\rm center\ masks}}}e^{-\beta E_g}R_g}
      {\sum_{\substack{g\\{\rm center\ masks}}}e^{-\beta E_g}} .
$$
Haar invariance proves the full integral identity by averaging each raw integrand on its orbit, with the orbit-averaged Wilson density. Use separate orbit sums in the two independent histories. Equivalently, for one original representative sampled under the Wilson density, the conditional row above has the same integrated mean as its original row. A common adjoint-only sampling weight can be included before the orbit average with the corresponding observable denominator. The unweighted orbit sum of $R_g$ is zero, so one of the four or sixteen row evaluations can be recovered from the others. All rows and origins on a lift share the same Wilson action factor. For a center-dependent proposal of density $q$ relative to the Wilson measure, the conditional reading of $R/q$ is instead $\sum_g e^{-\beta E_g}R_g/\sum_g e^{-\beta E_g}q_g$ where the denominator is positive. The [thermal energy bound](ward_center_thermal_floor.md) puts all but an explicitly bounded contribution on one representative of each retained orbit.

[Exact check of face tags and seams](verify_ward_center_clocks.py) · [Separate internal Codex review][review]. The check covers every clock and every spatial color-neighbor type at nine periods from 36 through 60. It also enumerates the two-dimensional subspaces in the odd-period lower bound. The full physical orbit-weighted determinant has yet to be signed.

[review]: ward_sampling_moment_review.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b22fcc75c728668bb62304cb6fb3354fb5084cec
