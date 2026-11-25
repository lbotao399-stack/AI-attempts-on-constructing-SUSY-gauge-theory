# A Ward-invisible extended crossing at the exact Wilson pole coefficient

For Li Botao, OpenAI Codex. In [the reflection-invariant spatial links](critical_mass_twist_zero_ward_obstruction.md) one can prescribe the periodic valence zero exactly at $w_*=-b_*/\beta$ for every fixed $b_*\ge b_{\rm pole}$. With the same link sequence, every fixed strict-subpole mass and valence margin admits its own compatible cutoff threshold beyond which all its box tests pass. The original thermal matrix is invertible at every real mass and all of its original clover Ward polynomials vanish on these fields.

**Quartic coefficient on the period-two cell.** Write $J_i=\operatorname{ad}(u_i)$ for the real adjoint generator on the color triplet and $z_i=(-1)^{x_i}$ for site parity. The forward adjoint transport is $e^{tz_jJ_j}$. In the period-two site frame $G(x)=\exp[(t/2)\sum_i z_iJ_i]$, with the sum over the three spatial axes, its transformed bond has the expansion
$$
 G(x)^{-1} e^{tz_jJ_j}G(x+\hat j)=I+t^2 B_j(x)+O(t^3),\qquad
 B_j(x)=-\tfrac14\sum_{i\ne j\;\mathrm{spatial\ axes}} z_i z_j[J_i,J_j].
                                                                  \tag{1}
$$
Indeed for $X=(t/2)\sum_i z_iJ_i$ and $Y=tz_jJ_j$ the ordered product is $e^{-X}e^Ye^{X-Y}=I-[X,Y]/2+O(t^3)$. Both the operator remainder and all edge coefficients are uniform in the cell signs.

On each finite rectangular open box $\Lambda$ of spatial sites, or on the periodic two-site cell in three directions, the lowest spatial Wilson half-Laplacian obeys
$$
 \lim_{t\downarrow0}t^{-4}\lambda_{\Lambda}(t)=
 \min_{\substack{v\in\mathbb C^3,\ |v|=1\\y:\Lambda\to\mathbb C^3}}
 \frac1{2|\Lambda|}\sum_{(x,j)\;\mathrm{internal\ forward\ bonds}}
       \big|y(x+\hat j)-y(x)+B_j(x)v\big|^2.                       \tag{2}
$$
On the cell retain all forward bonds, including wraparound with their original multiplicities. For the upper bound use $v+t^2y$ as the trial in the frame (1). Conversely normalize a minimizing field to mean square one. A constant trial gives $O_\Lambda(t^4)$ energy. Since the changed bonds differ from identity by $O(t^2)$, ordinary differences of the minimizer are $O_\Lambda(t^2)$ in squared-sum norm. The scalar graph Laplacian on the connected finite box has a positive first nonconstant eigenvalue. Its vector values thus differ from their mean $v(t)$ by $t^2$ times a bounded mean-zero $y(t)$. Along a converging subsequence $|v(t)|\to1$. Dividing the covariant energy by $t^4$ gives the lower bound in (2). This argument requires no uniform Taylor remainder in a growing box.

On the periodic cell $B$ is orthogonal to all gradients, since $B_j(x-\hat j)=-B_j(x)$ and $\sum_j B_j(x)=0$ by antisymmetry. Averaging the square in (1) cancels the cross terms for unequal $i$ at fixed $j$ by the two-site parity sum. Since $J_i v=2e_i\times v$ in the imaginary quaternion coordinate frame, $[J_i,J_j]=2\epsilon_{ijk}J_k$ (with $k$ the third axis and the indicated orientation) and $\sum_kJ_k^*J_k=8I$. Therefore for every complex unit color $v$,
$$
 \frac1{2|\Lambda|}\sum_{(x,j)\;\mathrm{periodic\ bonds}}
              |B_j(x)v|^2
 =\frac1{32}\sum_{i\ne j\;\mathrm{ordered\ spatial\ pairs}}
                  |[J_i,J_j]v|^2=2.
$$
It follows that the period-two Bloch eigenvalue in the preceding note satisfies $\lambda(t)/t^4\to2$.

An exact finite-cell formula is available. Put $c=\cos(2t)$ and $s=\sin(2t)$. Let $|q,a\rangle$ denote the unit-normalized spatial parity character $(-1)^{q\cdot x}$ with adjoint color $e_a$, where the three displayed bits in $q$ refer to axes $1,2,3$ in order. Rodrigues' formula gives the diagonal coefficient of $W_s$ on this state as $3-\sum_j(-1)^{q_j}[c+(1-c)\delta_{ja}]$. The off-diagonal coefficient to $|q\oplus e_j,b\rangle$ for distinct $j,a,b$ is $-s(-1)^{q_j}\epsilon_{jab}$, where $\oplus$ changes the indicated bit and the alternating symbol uses the oriented spatial basis. Thus the following three orthonormal vectors span an invariant space:
$$
 |000,1\rangle,\qquad
 (|010,3\rangle-|001,2\rangle)/\sqrt2,\qquad
 (|110,2\rangle+|101,3\rangle)/\sqrt2 .
$$
In that order their matrix is exactly
$$
 \begin{pmatrix}2(1-c)&\sqrt2\,s&0\\ \sqrt2\,s&2&s\\0&s&4\end{pmatrix}.
$$
The two cyclic permutations of the three spatial and color axes give orthogonal invariant spaces containing the other two constant colors. All remaining cell states have strictly positive energy at $t=0$, so the small eigenvalue of this matrix equals the least cell energy for all sufficiently small $t$. Its exact equation and constant term are
$$
 [2(1-c)-\lambda][(2-\lambda)(4-\lambda)-s^2]-2s^2(4-\lambda)=0,
 \qquad \det W_s\big|_{\rm displayed\ space}=2(3-c)(1-c)^2 .
$$
Since the other two eigenvalues tend to $2$ and $4$, this independently gives $\lambda(t)/t^4\to2$.

**The open-box limit.** On the infinite spatial lattice define antisymmetric plaquette coefficients $P_{ij}(x)=-z_i z_j[J_i,J_j]/8$. Their oriented edge boundary in direction $j$ is
$$
 \sum_{i\ne j\;\mathrm{spatial\ axes}}[P_{ij}(x)-P_{ij}(x-\hat i)]
                        =B_j(x).
$$
Restrict the plaquette field to the elementary squares wholly inside a rectangular box and take its edge boundary there. The resulting edge field $\widetilde B$ is orthogonal to all open-box gradients: pairing one oriented plaquette boundary with a gradient gives exactly zero by telescoping its four edges. Away from the layer of sites within one step of the box boundary $\widetilde B=B$, and their norms are uniformly bounded throughout. If all side lengths are between $l$ and $2l$, the squared edge norm of $(B-\widetilde B)v$ is at most $C|\Lambda|/l$ for a unit $v$. The full internal squared norm of $Bv$ is $4|\Lambda|+O(|\Lambda|/l)$ by the preceding period-two average, also at odd side lengths and arbitrary origin parity. Orthogonal projection of $Bv$ to gradients has norm at most that of $(B-\widetilde B)v$. Hence (2) has lower bound $2-C/l$ for all these rectangles.

Fix any $b_1<b_{\rm pole}$ that is required as the strict mesobox energy threshold. Choose $l$ sufficiently large that $2-C/l>2b_1/b_*$. There are only finitely many subrectangle shapes with integer side lengths between $l$ and $2l$ and finitely many origin parities. For all sufficiently small $t$, the minimum $t^{-4}\lambda_\Lambda(t)$ over these shapes and parities strictly exceeds $2b_1/b_*$ by a fixed margin. Every sufficiently large mesobox spatial section tiles by such rectangles: partition each spatial interval into lengths between $l$ and $2l$. Dropping all crossing squared bonds preserves a lower bound by this common subrectangle coefficient on every spin-color field. Nonnegative temporal bonds and shifted Dirac squares preserve it too.

**Prescribing the crossing.** The period-two eigenvalue $\lambda(t)$ is continuous, with $\lambda(0)=0$ and $\lambda(t)/t^4\to2$. For all large $N$ take a solution of $\lambda(t_N)=b_*/\beta$ between zero and $(b_*/\beta)^{1/4}$, which exists by the intermediate value theorem. It satisfies $\beta t_N^4\to b_*/2$. The open-box estimate now gives $W_{\rm box}>b_1/\beta$ in each mesobox for all sufficiently large $N$. Thus every fixed strict margin holds along the very same sequence, while the exact periodic root is $-b_*/\beta$ at each cutoff. The original antiperiodic thermal lower $\sin(\pi/N)$, fully extended periodic eigenvectors, vanishing clover and nonzero reference twist character follow as in the preceding calculation. In particular the choice $b_*=b_{\rm pole}$ does not supply a physical Ward residue even on a configuration realizing the one-loop coefficient exactly and satisfying every fixed lower-margin box test.
