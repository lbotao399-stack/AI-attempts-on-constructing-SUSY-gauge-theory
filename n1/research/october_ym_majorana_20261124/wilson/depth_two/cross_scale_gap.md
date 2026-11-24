# A gap for the actual twice-averaged fine matrix

Take a compatible finite torus and perform two side-three Wilson–Majorana blocks. Write $Q_1,Q_2$ for their actual forest averages of weight $1/9$ at each site. Their transports use the fine and first coarse link fields respectively. Keep the first coarse gauge field fixed temporarily. The normalized Majorana kernels compose with conditional mean $Q_2Q_1\lambda/3$ and contact covariance $(1/3+1/9)C^{-1}$. At last retained field zero the fine integration has matrix

$$
D_W(m)+\tfrac14 (Q_2Q_1)^\dagger Q_2Q_1 .
$$

Indeed the inverse contact coefficient is $9/4$ and the squared mean coefficient is $1/9$. The final zero-field Gaussian prefactor is $(4/9)^{6V_2}$, where $V_2$ counts the last coarse sites. All estimates below concern this actual matrix or an explicitly compensated reference. The normalized gauge kernels and original sources stay in the integral. [First kernel and orientation](../../../stage30_20261124/wilson/exact_blocking.md)

For a first coarse edge $e$, let $W_e$ be the ordered three-link fine straight transport between its roots. Write $\bar U_e$ for the actual first coarse link and $d_e$ for their distance in the adjoint operator norm. The real adjoint action is a rotation in three dimensions, hence

$$
d_e^2=\|\operatorname{Ad}(\bar U_e)-\operatorname{Ad}(W_e)\|^2
     =3-\operatorname{tr}_{\rm adj}(\bar U_e^{-1}W_e).
$$

Both compared transports have the same endpoint gauge transformations. On a $9^4$ fine block $B$ denote by $p_y$ the second-level forest path to its first-level subcell $y$. It has at most eight coarse edges. Use the following nonnegative gauge scalar on $B$:

$$
D_B=\frac1{81}\sum_{y\in B\;{\rm subcells}}
                  |p_y|\sum_{e\in p_y\;{\rm edges}}d_e^2 .
$$

Replace $\bar U_e$ by $W_e$ in $Q_2$ solely for comparison and call the resulting composed row $Q_{\rm fine}$. Telescoping the unitary edge products, pathwise Cauchy–Schwarz, and the norm bound of a block row give

$$
\|(Q_{\rm fine}-Q_2Q_1)\psi_B\|^2\le D_B\|\psi_B\|^2 .
$$

In detail, the squared norm of the difference of the two second-level rows is bounded by $1/81$ times the sum of the squared path-transport differences. Right multiplication by $Q_1$ has norm one.

Each comparison path from a fine site to its block root now consists entirely of original fine edges. It has length at most $3\cdot8+8=32$ and stays in $B$. The row $Q_{\rm fine}$ has weight $1/81$ on each of the 6,561 fine sites. Its squared norm on a field is $6,561$ times the squared norm of the average of the transported values. The mean minimizes squared deviations, so their variance is at most the sum of the squared deviations from the value at the root. Pathwise telescoping yields

$$
\|\psi\|^2-\|Q_{\rm fine}\psi\|^2
 \le \Lambda\sum_{e\;{\rm fine\ edges}}\|T_e\psi_{\rm end}-\psi_{\rm start}\|^2,
\qquad \Lambda=32\cdot6561=209952.
$$

Here $T_e$ includes the actual adjoint transport and spin-structure sign. Each edge in the sum has been charged at most the path length times the number of fine sites in its block. Distinct blocks have disjoint interior edges. The Wilson form on the right is $2\operatorname{Re}(\psi,D_W(0)\psi)$ times $\Lambda$.

Combining the two inequalities gives the following uniform alternative. If $D_B\le1/4$ in every block, the physical twice-lifted matrix at $m=0$ has real part at least $1/(4\Lambda)$. On arbitrary compact histories introduce the diagonal multiplication that takes the value $D_B/\Lambda$ on the sites of $B$. Then

$$
\operatorname{Re}\left[D_W(m)+\tfrac14(Q_2Q_1)^\dagger Q_2Q_1+
                    \sum_{B\;{\rm blocks}}(D_B/\Lambda)\mathbf1_B\right]
\ge \left(m+\frac1{2\Lambda}\right)\mathbf1 .
$$

Indeed

$$
\|\psi\|^2\le 2\|Q_2Q_1\psi\|^2+
 2\sum_{B\;{\rm blocks}}D_B\|\psi_B\|^2+
 2\Lambda\operatorname{Re}(\psi,D_W(0)\psi).
$$

The coefficient of $\|Q_2Q_1\psi\|^2$ after division by $2\Lambda$ is $1/\Lambda\le1/4$. On the good histories the middle term can instead be absorbed on the left. In particular the uncorrected good-history gap is at least $1/(8\Lambda)$ for $|m|\le1/(8\Lambda)$. The compensated bound applies even when the two gauge fields are individually flat but have incompatible transports. In the Berezin integral adding the positive term to the reference requires the opposite term in the physical interaction, namely the exponential of $+\frac12\sum_B (D_B/\Lambda)\lambda_B^TC\lambda_B$. Its support is the same block. No positivity or smallness of the scalar obtained after contracting this compensator is assumed.

## Probability of an interface mismatch under the actual gauge kernel

Fix the fine gauge links. Suppose every one of the 81 transports used at edge $e$ is within fundamental operator distance $\epsilon\le h/8$ of $W_e$, with $0<h\le1$. The path average $M_e$ is a real quaternion of norm $s\ge1-\epsilon$; its unit polar part $V_e$ satisfies $\|V_e-W_e\|\le2\epsilon$. Consequently $d_e>h$ implies $\|\bar U_e-V_e\|>h/4$, since passage to adjoint rotations is Lipschitz with factor two in the fundamental operator norm.

Let $t=4\kappa/g^2$ be the source gauge-kernel stiffness and $a=h/8$. Its conditional probability density with respect to normalized Haar is proportional to

$$
\exp\{ts[1-\|\bar U_e-V_e\|^2/2]\}.
$$

Dividing the integral over distances greater than $2a$ by the contribution from distances at most $a$ gives

$$
\mathbb P(d_e>h\mid U)\le
 \frac{\exp[-3t(1-\epsilon)a^2/2]}
 {(\theta-\tfrac12\sin2\theta)/\pi},
\qquad \theta=\arccos(1-a^2/2).
$$

The denominator is the exact Haar volume of that ball, from the radial density $(2/\pi)\sin^2\theta$. Distinct coarse links are conditionally independent for this normalized gauge kernel, so bounds for prescribed bad edges multiply. If every interface edge has $d_e\le1/16$, then $D_B\le64/16^2=1/4$. The probability estimate is conditional on the first fine links and on the stated 81-path alignment. Fixing final sources or reweighting by the twice-lifted Pfaffian changes the law and still requires a separate joint estimate.
