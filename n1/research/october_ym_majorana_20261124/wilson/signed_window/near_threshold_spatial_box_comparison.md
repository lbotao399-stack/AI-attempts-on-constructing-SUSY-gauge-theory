# Wilson box comparison with an exponentially small remaining accretive margin

Use a fixed spatial-box construction on the periodic Wilson torus with lower Neumann threshold $d\to0$, side lengths between $L$ and $2L$, $L=\lfloor\epsilon/\sqrt d\rfloor$ for fixed $\epsilon>0$, and conditional forced bad-box probability at most $e^{-c_0 v}$ on each box of volume $v$. This is the original polynomial estimate, conditional on its full exterior, of the [joint spatial caps](joint_spatial_plaquette_caps.md); the final calculation below enlarges its available coefficient. Write $M=N^3$ for the spatial volume, $n\ge3$ for the temporal period, and put $h=m+d$. There are constants $c,\kappa>0$ depending only on the chosen box construction, with $\kappa<c$, such that uniformly for
$$
                  d e^{-\kappa L^3}\le h\le d
$$
the original signed Wilson thermal law and the comparison action with mass $d$ added only on bad boxes satisfy
$$
 \frac{Z_{F_k}}{Z_m}\le h^{-k}\exp(C n d M e^{-cL^3}),\qquad
 p_-(n;m)\le\frac{6M(1+h)}h
      \exp\{-n[\log(1+h)-C dM e^{-cL^3}]\}.
\tag{1}
$$
Here $F_k$ is the complete unnormalized $2k$-gluino comass of the original sea, at every permitted degree. The full kinematic and two-sided entropy comparison constants in the [all-sector theorem](kinematic_rare_box_transfer.md) and [all-gap proof](thermal_state_rare_box_comparison_review.md) hold with transfer error $u=C dM e^{-cL^3}$ and the same reference physical transfer maximum. This is uniform for one fixed comparison action as its mass approaches its own threshold.

**Neumann heat count.** For a box $B$ let $W_B$ be its covariant spatial half Laplacian with the crossing bonds deleted, including the fixed spin-color fiber. Its heat kernel is dominated blockwise by the free reflecting-walk heat kernel: subdivide the time evolution into short nearest-neighbor Markov steps, averaging the unitary adjoint parallel transports along the paths, with holding at the boundary. Thus for $s>0$
$$
 \operatorname{Tr}e^{-sW_B}
   \le 12\prod_{i\;\mathrm{spatial\ axes}}
       \sum_{q=0}^{b_i-1}\exp[-s(1-\cos(\pi q/b_i))]
   \le C(1+v s^{-3/2}).
$$
Here $b_i\in[L,2L]$ are the three side lengths. The scalar bound uses $1-\cos(\pi q/b_i)\ge2q^2/b_i^2$ and bounded box aspect ratio. Applying it at $s=1/E$ gives $\#\{\lambda(W_B)\le E\}\le C(1+v E^{3/2})$. In particular at most a fixed number of eigenvalues lie below $2d$. The rest satisfy
$$
      \sum_{\lambda(W_B)\ge2d\;\mathrm{eigenvalues}}\lambda(W_B)^{-1}
      \le C(d^{-1}+v)\le C_\epsilon v.
\tag{2}
$$
Indeed in the dyadic bins starting at $2d$ and ending at the fixed operator norm at most six, the contributions are bounded by $C[(2^j d)^{-1}+v(2^j d)^{1/2}]$. Both geometric sums give the stated bound, since $v\ge L^3$.

**Forcing a good box.** Fix one spatial box at one time, keeping the other auxiliary masses fixed. On a good target interpolate its added scalar $t$ from zero to $d$. The Hermitian part $H(t)$ of the complete spacetime Dirac matrix dominates the direct sum of the internal spatial box operators plus their site masses at each time, by positivity of the omitted temporal and crossing bonds. All blocks of this direct sum are strictly positive: a good box has $W_B>d$, a bad box receives the bonus $d$. Thus on compressing the inverse to the chosen good box its trace is at most $\operatorname{Tr}(W_B+m+t)^{-1}$. The real part of the full inverse is at most $H(t)^{-1}$ by positive-real-part factorization. On each eigenvalue above $2d$ use $\lambda+m+t\ge\lambda/2$. Each of the boundedly many lower eigenvalues on the good box has $\lambda+m+t\ge h+t$. The real logarithm of the ratio of forced to auxiliary Pfaffians is consequently at most
$$
                    C d v+C\log(1+d/h).
\tag{3}
$$
This uses the original factor one half in the scalar derivative of the log Pfaffian. On a bad box the two weights agree. On all configurations the forced scalar makes the fixed-box conditional a genuine positive polynomial of the original one-link degree. Its probability of the bad event is at most $e^{-c_0v}$ with either spin seam. Since $\log(1+d/h)\le \log 2+\kappa L^3$, (3) is at most $c_0 v/4$ at small fixed $\kappa$ and all sufficiently small $d$. It follows that the positive auxiliary conditional probability of a bad box is at most $e^{-3 c_0v/4}$, for every exterior and temporal extent.

**Every cofactor degree.** On a fixed history let $D$ be the auxiliary Dirac matrix, $H=\operatorname{Re}D\ge h I$, and $P$ the projection on all sites of all bad spacetime boxes. Use the exact factorization of the [all-degree comparison](arbitrary_time_signed_cofactor.md):
$$
  D_m=H^{1/2}(I+iJ)(I-X)H^{1/2},\qquad
  X=d(I+iJ)^{-1}H^{-1/2}P H^{-1/2},\quad J=J^*.
$$
For every exterior degree $j$, the singular-value inequalities give
$$
 \|\Lambda^j(I-X)\|\le\prod_l(1+s_l(X))
              \le\det_{\operatorname{ran}P}(I+d P H^{-1}P).
$$
The first bound follows from $s_l(I-X)\le1+s_l(X)$. The next uses $\|(I+iJ)^{-1}\|\le1$ and the equality of the nonzero spectra of $H^{-1/2}PH^{-1/2}$ and $PH^{-1}P$. Inverse form order after deleting crossing bonds bounds this last positive correction by the direct sum of $d(W_B+h)^{-1}$ on the bad boxes, where the auxiliary mass equals $m+d$. By (2), the log determinant on each such box is at most $C d v+C\log(1+d/h)$, again with only a fixed number of low eigenvalues. The two $H^{1/2}$ factors at degree $12Mn-2k$ cost at most $\det(H)h^{-2k}$ in product, and the $I+iJ$ exterior factor is at most $|\det(I+iJ)|$. Paired Majorana singular values and the square root give, on every background including singular original fibers,
$$
 F_k\le \operatorname{Pf}_{\rm aux}\,h^{-k}
       \prod_{B\;\mathrm{bad\ spacetime\ boxes}}
          \exp[C d |B|+C\log(1+d/h)].
\tag{4}
$$
Decrease $\kappa$ once to keep **both** constants in the forcing estimate and (4) within $c_0v/4$. Iterated conditional probabilities show that the mean of the product in (4) is at most $\prod_B(1+e^{-c_0|B|/2})$. The number of spacetime boxes is at most $nM/L^3$ and $L^{-3}\le C_\epsilon d$ eventually. The resulting log is at most $C n dM e^{-cL^3}$ for some $c>\kappa$. This determinant bound avoids the nonuniform cost $d/h$ per soft mode that would follow by replacing $\log(1+s_l)$ with $s_l$.

**Transfer and physical scales.** The canonical Fock comparison on a bad slice uses the spatial occupation matrix $B_m\ge(1+m)I$, with $1+m\ge1-d$, and costs $12d$ per bad site independent of $h$. Thus the preceding conditional probabilities still bound the true-vacuum normalization from below by the auxiliary partition times $\exp[-CndM e^{-cL^3}]$, by the [positive transfer argument](rare_spatial_boxes_negative_gap.md). This proves the first inequality of (1). The auxiliary winding bound has factor $(1+h)^{-n}$, giving the second. The same conditional estimates bound every one-slice positive penalty, its exponential moment, and its trace power with a finite static character insertion as in the [physical comparison](thermal_state_rare_box_comparison_review.md). Therefore the physical and all-color operator norm, same-scale semigroup, integer-gap coherent-insertion and relative-entropy estimates all retain their rare error, with constants independent of $h/d$ in the stated range.

If $M e^{-(c-\kappa)L^3}\to0$, the true finite-volume ground gap is at least $\log(1+h)-C dM e^{-cL^3}\ge h/2$ for all sufficiently large cutoffs. Logarithmic spatial running satisfies this growth condition. A diverging lower bound in physical energy additionally requires $Nh\to\infty$ at fixed side $\ell$. At the exponential endpoint of the hypothesis the bound still gives a positive fine-unit gap; it supplies no uniform physical source bound after multiplying a $2k$-row estimate by a spacing-scale factor $N^{-k}$ unless $Nh$ is controlled.

**Exact area of the two plaquette-cap test.** Take the maximal rotation axis $n_1$ in the [joint cap argument](joint_spatial_plaquette_caps.md). Let $A,B$ be its nonnegative chord displacements under the second and third rotations, and let $h_{\rm test}$ be the least-singular-value threshold of the three-face test. The three displacements $\delta_i$ of a common candidate unit vector have $\sum_i\delta_i^2\le h_{\rm test}^2$. The projective-axis triangle inequality gives $A\le\delta_1+\delta_2$, $B\le\delta_1+\delta_3$. Thus the allowed squared-chord region obeys
$$
 \min_{z\ge0}\{z^2+(A-z)_+^2+(B-z)_+^2\}\le h_{\rm test}^2 .
$$
To compute the area normalize $h_{\rm test}=1$. On $A\ge B$ put $x=A^2$ and $r=B/A$, with the zero point obtained by continuity. The minimizing $z$ is $A/2$ if $r\le1/2$, and $(A+B)/3$ otherwise. Hence the largest allowed $x$ is $2$ in the first case and $3/[2(1+r^2-r)]$ in the second. With $B^2=r^2 x$ and the second half-region by symmetry, the area in the **two squared chords** is
$$
 2\int_0^1 r\,x_{\max}(r)^2\,dr
 =1+\frac92\int_{1/2}^1\frac{r\,dr}{(1+r^2-r)^2}
 =\frac52+\frac{\pi}{2\sqrt3}.
$$
Indeed completing the square gives the last integral as $1/3+\pi/(9\sqrt3)$. Scaling restores the factor $h_{\rm test}^4$. Multiplication by $D_*(\beta)^2/16$ from conditional joint density and three choices of maximal face gives the one-vertex upper bound. Keeping the [single-threshold low-box proof](joint_spatial_plaquette_caps.md) with $h_{\rm test}^2=48d$ gives forced bad probability $e^{-c_0 v}$ for any fixed $u=dD_*(\beta)$ satisfying
$$
            0<u<\frac{1}{36\sqrt{5/2+\pi/(2\sqrt3)}} .
$$
This strict upper endpoint exceeds $\sqrt2/108$. For fixed $u$ the quantitative comparison above uses this construction's $c_0,\epsilon,\kappa$; taking $u$ itself to its endpoint would require control of these constants.
