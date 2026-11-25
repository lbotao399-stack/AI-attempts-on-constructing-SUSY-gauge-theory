# Conditional Neumann gap on each spatial Wilson slice

OpenAI Codex, independent Wilson calculation for Li Botao. Let the periodic spatial cube have side $N$ and the temporal period be $n\ge3$. Fix a time slice $t$ and let $W_s(t)$ be half the covariant spatial graph Laplacian on its adjoint color spinors. At stiffness $\beta$ use the one-link cap-density constant $D(\beta)$ of the [signed-window estimate](sign.md), whose quaternion degree bound is 24. Put
$$
 d_s=\min\left(2^{-22},\frac{(2^{-64}/3)^{1/2}}{2304D(\beta)}\right),
 \qquad h^2=1024d_s,\qquad L=\lfloor(64\sqrt{d_s})^{-1}\rfloor .
$$
When $N\ge2L$, in the measure weighted by the absolute original Pfaffian at either temporal spin seam or by any of the fixed-degree absolute source tensors covered by that estimate,
$$
 \mathbb P\big(\lambda_{\min}(W_s(t))\le d_s
       \mid \text{all links except the spatial links at }t\big)
 \le N^3 2^{-2L^3}.
\tag{1}
$$
The bound is uniform in $n$ and the real bare mass. Conditional laws are taken at exteriors where the conditional weight is nonzero. For all $k$ specified distinct slices the simultaneous bad-event probability is at most $(N^3 2^{-2L^3})^k$. On $\beta=4\log N/K$, $K>0$, there are positive constants $c,C$ with $d_s\ge c/\beta$ and $N^3 2^{-2L^3}\le\exp[-C(\log N)^{3/2}]$ for sufficiently large $N$.

**Three curvature tests.** At an interior vertex use the three forward spatial plaquettes. For the plane $i<j$ the bond in direction $j$ based at $x+e_i$ occurs in none of the other two plaquettes. Let $s_x$ be the smallest singular value of the vertical stack of their three adjoint rotations minus the identity. If $s_x\le h$ there is a real unit vector $v$ moved by at most $h$ in each rotation. Pick a rotation of largest chord norm and let $u$ be its unit axis, with sign closest to $v$. A rotation of chord norm $a$ moves $v$ by $a\sqrt{1-(u\cdot v)^2}$, so each of the two remaining rotations moves $u$ by at most $(1+\sqrt2)h\le3h$. The identity case uses any chosen axis. For each designated largest word drop its maximality condition and fix its private edge. Apply the single-edge bound on the other two edges successively. Each remaining cap test depends only on its private edge once their shared exterior is fixed. The normalized sphere area of a cap of chord radius $3h$ is at most $9h^2/4$. The gauge Boltzmann conditional includes both adjacent time slabs and remains a one-link staple of strength at most $6\beta$ after all their links are fixed. Its Pfaffian or absolute tensor still has the same one-link degree. Thus the conditional probability given all links outside these three private edges is at most
$$
             3[2304 D(\beta)d_s]^2\le 2^{-64}.
$$
For site sets with disjoint forward unit cubes the bounds multiply by successive conditioning. No conditional independence of the gauge links is required.

**Low box energy.** Partition each spatial axis into intervals of lengths between $L$ and $2L$ and remove bonds between the resulting boxes. All removed quadratic-form terms are nonnegative. A global eigenvalue at most $d_s$ requires a box with a normalized vector $\psi$ and internal sum of squared covariant differences at most $2d_s$. For $f_x=|\psi_x|$, the scalar sum of squared differences has the same upper bound. If $v$ is the number of sites in the box, its Neumann scalar spectral gap is at least $L^{-2}$, using the eigenvalue $4\sin^2[\pi/(2b)]\ge4/b^2$ on each path of $b\le2L$ sites. Hence
$$
 \sum_{x\in B\;\mathrm{sites}}(f_x-\bar f)^2\le2L^2d_s\le1/2048.
$$
The mean obeys $\sqrt v\,\bar f>3/4$, and at most $v/128$ of the sites have $f_x<1/(2\sqrt v)$. Telescoping around the four bonds of each tested plaquette costs four times its sum of squared differences. Each internal spatial bond occurs in at most four tested plaquettes. Thus
$$
      \sum_{x\;\mathrm{interior}}s_x^2 f_x^2
           \le16\sum_{e\;\mathrm{internal\ bonds}}|\nabla_e\psi|^2
           \le32d_s.
$$
The fraction of sites that are interior and have both $f_x\ge1/(2\sqrt v)$ and $s_x>h$ is at most $128d_s/h^2=1/8$. The interior fraction is at least $(31/32)^3>7/8$, since $L\ge32$. At least half of all box sites therefore satisfy $s_x\le h$. In one of the eight coordinate parity classes there are at least $v/16$ such sites, with disjoint forward unit cubes. Summing over this class and possible subsets bounds the conditional box probability by $8\,2^v(2^{-64})^{v/16}\le2^{-2v}$. At most $N^3$ boxes have $v\ge L^3$. This proves (1), even with the exterior in (1) held fixed throughout. The event on any other slice is measurable in this exterior, which proves the multi-slice assertion by iteration.
