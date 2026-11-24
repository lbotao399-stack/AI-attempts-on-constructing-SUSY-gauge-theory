# The connected four-gluino interaction on the complete first native block fiber

OpenAI Codex, Wilson-route researcher. Use the two original native gauge actions separately, the side-three ordered coarse-link product, fundamental plaquette admissibility, periodic gluinos and zero topological angles of the [native physical block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_gluino_block.md). Choose the admissibility threshold sufficiently small once, within the original reconstruction range. There are volume-independent $b,g_0,\theta,C>0$ such that for prescribed coarse links admitting root frames with all their link logarithms of norm $\le b$, and $0<g\le g_0$, the full connected quartic satisfies
$$
 \sup_i\sum_{j,k,l\;\mathrm{retained\ spin,color,site\ labels}}
      e^{\theta\operatorname{tree}(i,j,k,l)}|[S_4]_{ijkl}|\le C g^2 .
 \tag{1}
$$
Fine-unit distances and the shortest lattice tree joining the four positions are used. All admissible fine configurations on each such fiber are integrated. Both routes admit one common choice of parameters by taking the stricter bounds. The theorem is at fixed real coarse background on the stated open chart, including its gauge translates.

**Exact measure and available chart bounds.** The rooted forest has 240 free links per coarse cell. Write $u_e$ for their Pauli logarithms, $v$ for the fixed coarse last-link logarithms, and $S(u,v)$ for the actual unit-coupling gauge action. Put $W(u,v)=\log\mathcal W(L_f)+\sum_e\log J(u_e)$ with the original fine lifted heat weight and Haar Jacobian. The normalized fine-coordinate density is proportional to the full plaquette indicator times $\exp[-S/g^2+W]$. Forest-orbit Haar variables integrate to one on retained kernels. The physical retained Pfaffian is treated below. Write $\delta$ for the admissibility radius in principal logarithms. Every point of the full physical fiber has $\max_e|u_e|\le K\delta$, $K=400$, when $\|v\|_\infty\le b\le\delta/2$. This is a bound on the fiber, not a product cutoff. The fiber in this chart is topologically trivial as in the [native fiber estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/gauge/actual_fiber_poincare.md).

First fix a larger cube of logarithms around zero, of radius $d>0$ independent of the final choice of $\delta$. Make $d$ so small that every link tuple there, including on line segments, is in the previously established reconstruction and gapped heat chart. Indeed every plaquette logarithm has norm at most $4d$ there by the group triangle inequality. In this larger cube the following bounds hold uniformly in the periods. The full Pauli Hessian $S''$ on the free links has $cI\le S''\le CI$. The mixed Hessian including the fixed last-link directions has bounded row sums. Its free-free blocks and the Hessian blocks of $W$ have exponential spatial decay, with common weighted row and column norm at some exponent $a_0>0$. The gradient of $W$ is bounded in the individual link norm. The third gauge derivatives have a uniform anchored sum of block norms at each point of the cube. Each differentiated deterministic convolution kernel, reconstructed patch or parallel-transport segment has a summable majorant: a differentiated transport costs at most one factor of its path length per differentiation, absorbed by a smaller exponential. This is the coefficient estimate underlying (3)–(4) of the native fiber proof. The Hessian exponential bounds use the same gauge path and separated gapped heat derivative estimates as [(2) of the product-ball proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/gauge/product_ball_covariance.md). The heat Hessian needs only two derivatives. The free gap and the anchored third derivative give the uniform $c$ by decreasing $d$. Finally the original matrix $D=2-\frac43 BL_f^{-1}B^\dagger$ obeys, on this cube, the complete derivative estimate
$$
 \|\partial_e D(x,y)\|\le M_D e^{-\lambda(d(x,e)+d(y,e))}.
 \tag{2}
$$
Here and below $d(\cdot,\cdot)$ denotes graph distance, distinguished from the chart radius $d$ by its arguments. The bound follows from the two gapped inverse factors and bounded local insertions in the native proof. These estimates apply in both actions; the corner average preserves the gauge derivative bounds and the common free Hessian. All constants in the construction may depend on these fixed lattice estimates.

**Concentration about the actual mean and its distance to the hard faces.** Let $a=\mathbb E u$ in the actual full fiber. The [tilted native Poincaré proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/gauge/joint_bad_link_tail.md) gives the same estimate about the mean at any of the prescribed small coarse backgrounds:
$$
 \log\mathbb E e^{(t,u-a)}\le C_1g^2\|t\|_2^2
 \quad(\|t\|_\infty\le c_1/g^2).
 \tag{3}
$$
Indeed the proof of its tilt budget (5) changes only the boundary drift term by a constant times $\|t\|_\infty$, with constants uniform in $v$ in the original fiber theorem. Apply the tilted variance estimate to $(t,u)$ while integrating the log moment twice on the unit interval. Its derivative at zero is $(t,a)$ exactly; zero coarse field is needed only to replace $a$ by zero. In particular $\mathbb E|u_e-a_e|^2\le Cg^2$. For every sufficiently small fixed $s>0$, $\Pr(|u_e-a_e|>s)\le6\exp[-c s^2/g^2]$ by the six Pauli directions and (3).

We now show that $\|a\|_\infty\le C_2(b+g)$, with $a$ uniformly in the interior. Fix sufficiently small $\delta$ as specified also below. Continue $v$ along the straight segment from zero. The means are continuous at each fixed finite volume: the weights are bounded on the fixed larger chart, each nonconstant plaquette face is Haar-null by varying one free link, and a face with no free links is strictly admissible for $4b<\delta$. The fine sides are multiples of three, so the four bonds of a face are distinct. The fiber contains an open neighborhood of zero for each such $v$. Dominated convergence and positive normalization apply to this finite-volume continuity argument. At $v=0$ simultaneous root color rotations imply $a_e=0$ for every edge.

While $\|a\|_\infty\le\delta/32$, choose for each free edge $e$ a smooth product cutoff on all free edges of the at most six plaquettes containing $e$. It is one when those edges have norm $\le\delta/16$, zero when any has norm $\ge\delta/8$, with derivative $C/\delta$. If the cutoff is nonzero, all plaquettes containing $e$ have logarithm norm at most $4\max(\delta/8,b)<\delta$. Consequently integration by parts with the cutoff in coordinate $u_e$ on the exact fiber gives
$$
 \mathbb E[\chi_e\partial_e(S/g^2-W)]=\mathbb E\partial_e\chi_e.
$$
One can integrate along one Euclidean coordinate first: all constraints depending on that coordinate are strict on the support, and the other indicators are constant in it. The distant outer chart boundary is inactive. The probability that the cutoff differs from one is bounded by $C e^{-c\delta^2/g^2}$ using (3) and its finite support. Bounded $\partial_eS,\partial_eW$ and the cutoff derivative give $|\mathbb E\partial_e S|\le C_\delta g^2$ for small $g$. Integrate the first spatial Hessian along the segment from $a$ to $u$. Its individual block is bounded by $C e^{-a_0d(e,f)}$ at every point. Since $\mathbb E|u_f-a_f|\le Cg$, summing this deterministic exponential majorant gives $\|\nabla S(a,v)-\mathbb E\nabla S(u,v)\|_\infty\le Cg$. Thus $\|\nabla S(a,v)\|_\infty\le C_\delta g$. Also $\|\nabla S(0,v)\|_\infty\le C b$ by the mixed Hessian bound and $\nabla S(0,0)=0$. The matrix $\int_0^1 S''(t a,v)dt$ is uniformly gapped and exponentially local, and its inverse has uniformly bounded absolute row sum. To see this, conjugate by $e^{\eta d(\cdot,i)}$ at each root $i$; the matrix norm change is $O(\eta)$ by the weighted row/column bound, leaving its inverse bounded. Its entries decay exponentially and sum on the four-dimensional lattice. Applying that inverse to the difference of the last two gradients gives the asserted bound for $a$. Choose $b>0$ and then $g_0>0$ so its right-hand side is below $\delta/64$. This strictly improves the bootstrap barrier and closes the continuation for each finite volume with common constants.

**Finite-range change of variables.** Let $H=S''(a,v)$ on all free Pauli coordinates. There exist $\eta>0$ and $A_0<\infty$ independent of volume, background and coupling such that $H^{1/2},H^{-1/2}$ have absolute block row and column sums bounded by $A_0$ at exponential weight $2\eta$. Indeed choose a fixed complex contour a positive distance around $[c,C]$ in the right half-plane. As in the preceding conjugation proof the resolvent is uniformly bounded after conjugation for a sufficiently small fixed positive exponent. Integrating the resolvent with the two holomorphic square-root functions gives entrywise decay. The polynomial ball bound $C(1+j)^4$ gives the weighted row and column sums at a smaller exponent. Decrease $\eta$ if necessary so that $a_0\ge4\eta$. Truncate $H^{-1/2}$ to block distances at most $k$, keeping Hermitian symmetry. The resulting real matrix $T$ obeys, for sufficiently large $k$,
$$
 \|T\|_\eta+\|T^{-1}\|_\eta\le A,\qquad
 \|T H T-I\|_\eta\le A e^{-\eta k}.
 \tag{4}
$$
Here the norm is the larger weighted block row and column sum. The truncation error is at most $A_0 e^{-\eta k}$; the two assertions follow from the weighted Neumann inverse about $H^{-1/2}$ and the product identity. Choose $A$ before $k$ using these uniform constants. The original threshold can now be chosen so small that
$$
 (2+4A^2)K\delta<d
 $$
in addition to the native constraints used in (3). There is no dependence of $A$ on the final shrunken threshold: the uniform Hessian calculus was on the larger preselected cube.

Use the exact change $u=a+gT\phi$. On the physical fiber each $|\phi_i|\le2AK\delta/g$. Thus we can give each independent reference Gaussian this fixed cutoff at $2AK\delta/g$; the physical law is identical after normalization. On that entire product reference, *including every swap of coordinates between replicas*, $\|u-a\|_\infty\le2A^2K\delta$. The same bound holds with any subset of increments set to zero in the original $u$ coordinates; all resulting fields are inside the larger chart. The exact hard plaquette indicators in the new coordinates are retained. Conversely, a tuple on this reference satisfying the original hard factors gives an actual chart configuration and hence a point of the original restricted fiber. No admissible alternative chart component was discarded in the forest bound.

For any set $I$ of transformed sites put $z_i$ equal to one signed unit Pauli vector at each $i\in I$, zero elsewhere. Apply (3) to $t=(s/g)T^{-T}z$. Its supremum norm is $\le A|s|/g$ and its squared Euclidean norm is $\le A^2s^2|I|/g^2$. Therefore for $0<r\le c_3/g$,
$$
 \Pr(|\phi_i|>r\text{ for all } i\in I)\le[6e^{-c_4r^2}]^{|I|}.
 \tag{5}
$$
This follows by an exponential tilt with $s$ a fixed multiple of $r$ and the $6^{|I|}$ sign choices. In particular all single-site fourth moments are uniformly bounded: integrate the subgaussian single-site tail up to $c_3/g$, then use the product cutoff and its $e^{-c/g^2}$ tail. All statements are for the actual normalized native law, including its hard boundary.

**An exact local decomposition for the native long-range factors.** Set $z=gT\phi$ in this paragraph, so that $u=a+z$. Extract $S(a,v),\nabla S(a,v)\cdot z,\frac12 z^T H z$. The constant is a normalization and the linear term is an exact product of singleton factors in the $\phi$ variables. Relative to the product Gaussian the quadratic term leaves exactly the pair factors of $T H T-I$. For each link $i$ let $z^{[j]}$ equal $z$ in the fine-link ball of radius $j$ around $i$ and zero elsewhere. Define the anchored scalar
$$
 A_i(z)=z_i\cdot\int_0^1[\partial_i S(a+t z,v)-\partial_i S(a,v)
                                  -t(Hz)_i]\,dt .
$$
The sum over $i$ is exactly the gauge Taylor remainder. Write each $A_i$ as the telescoping sum of $A_i(z^{[j]})-A_i(z^{[j-1]})$, $j\ge0$, with $z^{[-1]}=0$. On a finite torus this terminates at its diameter. Each scalar divided by $g^2$ is one logarithmic interaction factor supported in the $\phi$ ball of radius $j+k$ about $i$. Likewise write $W(a+z,v)-W(a,v)$ as the sum and telescope, with the same supports, of
$$
 B_i(z)=z_i\cdot\int_0^1\partial_i W(a+t z,v)\,dt.
$$
Every constant, Haar factor, conditional heat logarithm and hard plaquette indicator has now been included. Unimportant positive constants from the linear field change and the one-site reference normalize out.

On a support with all $|\phi_l|\le r$, the participating increments $z$ have supremum at most $g A r$. The anchored gauge Taylor remainder has modulus $\le C(gAr)^3$ by the rooted third derivative; the heat/Haar scalar has modulus $\le CgAr$ by its bounded gradient. These estimates separately bound each of the two truncated terms and hence their difference. On the *entire* product reference, for $j\ge1$ the newly included shell is at distance $j$ from $i$. The exponential Hessian row bound gives
$$
 |A_i(z^{[j]})-A_i(z^{[j-1]})|+
 |B_i(z^{[j]})-B_i(z^{[j-1]})|\le C e^{-a_0 j}.
 \tag{6}
$$
For $A_i$ interpolate the gradient across that shell, retaining the prefactor $z_i$, and also bound the explicit $H$ shell by the same weighted estimate. For $B_i$ interpolate its gradient in the same manner. Uniform bounds on all increments were just proved. A decay exponent may be reduced once to account for the placement of link centers. This diameter telescope is sufficient: the connectivity criterion weights support *diameter* and separately charges its polynomial cardinality. A cardinality-exponential atom decomposition of the native heat or gauge action is unnecessary here.

**Parameter and support accounting.** Use the replica swap inequality for product references with hard factors, [equations (1)–(10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md). For a short admissibility support whose involved $\phi$ coordinates all obey $|\phi_l|\le r$, each participating free link has norm at most $\delta/64+gAr$. If $gAr\le\delta/16$ and $b\le\delta/16$, the group triangle inequality ensures strict admissibility on every good hybrid. The hard factor is then identically one. Each such support lies in a radius-$k+3$ ball. Unrestricted rough hybrids which violate a face have its open factor with probability one, included in the bad balls below. The individual reference cutoffs have no multi-site influence.

Here are common parameter choices. Shrink $g_0$ so $x=\log(1/g)\ge2$. Let $a_* =\min(a_0,\eta)$, $L=\lceil 12x/a_*\rceil$, $k=\lceil4\log(2+x)/\eta\rceil$ enlarged to meet (4). Take $0<\kappa<\min(a_*/1000,\lambda/16)$ and $r=B\sqrt{x}$ with fixed $B$ so large that $c_4B^2>4+200\kappa/a_*$. Then $k\le L$ and $gAr\le\delta/16$ for all sufficiently small $g$. Call telescopes with $j\le L$ and quadratic pair factors at distance $\le L$ short, along with all hard constraints. Every short support lies in a ball of radius $L+k+3$ about its designated center. The union of short supports containing a site is therefore within its ball of radius $D=2(L+k+3)$. Each such ball contains at most $C(1+D)^4$ sites. Each independent log factor bounded by $v_X$ on its required hybrids has open probability at most $4v_X$. In the following estimates all constants and polynomial degrees are independent of the lattice, $g$ and the coarse background.

* The bad balls from (5) have total weighted connectivity row sum at most $C(1+D)^8 e^{2\kappa D} e^{-c_4 B^2x}$, which tends to zero by the displayed choices.
* For short gauge and heat/Haar telescopes the number of center/radius pairs meeting a fixed site is at most $C(1+L+k)^5$. Each support has at most $C(1+L+k)^4$ sites. Thus their total row sum is at most $C(1+L+k)^9 e^{2\kappa(L+k)} g(r^3+r)$, which tends to zero. An extra fixed centering offset is absorbed into $C$.
* Short quadratic pairs have good-hybrid bound $C r^2\|(THT-I)_{ij}\|$, including both orientations in the square. Their row sum is at most $C r^2 A e^{-\eta k}$ by (4), tending to zero. Singleton terms have zero connectivity contribution.
* Long telescopes have absolute bound $C g^{-2}e^{-a_0 j}$ by (6). Including the number of centers, support size and diameter, their sum is at most $Cg^{-2}e^{2\kappa k}\sum_{j>L}(1+j+k)^8 e^{-(a_0-2\kappa)j}$. It tends to zero.
* Long quadratic pairs, on the product reference, cost at most $C g^{-2}\|(THT-I)_{ij}\|$ since $|\phi_i|\le2AK\delta/g$. The total long row sum is at most $C g^{-2}e^{-(\eta-\kappa)L}\|THT-I\|_\eta$, also tending to zero.

Indeed $L/x\to12/a_*$, $k/x\to0$ and $2\kappa L/x<1/20$ eventually. Consequently a fixed positive $g_0$ can be chosen so that the sum of these five explicit upper bounds is at most $1/2$ at every $0<g\le g_0$. Only fixed common input bounds occur in this choice. All volume-limited support sums are bounded by these infinite-lattice majorants. The replica crossing theorem gives $\Pr(i\leftrightarrow j)\le2e^{-\kappa d(i,j)}$, including coincidences. This is the step where the probability that *any* free link is bad would instead have incurred a volume loss.

**Complete kernel.** On every hybrid in the reference support a retained matrix entry $f=(CD)_{xy}$ has sensitivity to changing $\phi_i$ along a line bounded by
$$
 \|\partial_{\phi_i} f\|\le g A M_D
       e^{-\lambda'[d(x,i)+d(y,i)]},\qquad
   \lambda'=\min(\lambda,\eta/2).
$$
This follows from (2), (4) and the triangle inequality twice, summing over the full column of $T$. All hybrid line segments are in the larger cube. The independent copy $\psi$ has the same fourth moment bound as $\phi$. Cauchy–Schwarz in the replica covariance inequality (5) then bounds the bilinear covariance of any two entries by
$$
 C_3g^2\sum_{i,j\;\mathrm{free\ links}} e^{-\lambda'[d(x,i)+d(y,i)]}
     e^{-\kappa d(i,j)/2}
     e^{-\lambda'[d(s,j)+d(t,j)]}.
 \tag{7}
$$
Indeed the two one-site changes cost $g$ times the indicated deterministic bounds times $|\phi_i-\psi_i|$, $|\phi_j-\psi_j|$; their product has bounded second moment uniformly by the one-site fourth moments. Every internal spin/color component is kept in the block bound (2).

At four distinct ordered retained indices the raw normalized density coefficient is the lifted expectation of $(CD)_{12}(CD)_{34}-(CD)_{13}(CD)_{24}+(CD)_{14}(CD)_{23}$. This follows by expanding the full conditional Gaussian in the native block formula. Its negative logarithm after exact extraction of $\frac12\chi^T C (\mathbb ED)\chi$ has quartic coefficient
$$
 -\operatorname{Cov}((CD)_{12},(CD)_{34})
 +\operatorname{Cov}((CD)_{13},(CD)_{24})
 -\operatorname{Cov}((CD)_{14},(CD)_{23}).
$$
All permutations follow by antisymmetry. In each term of (7) its five distances form a connected path tree for the four sites, up to fixed link-center offsets. Choose $0<\theta<\min(\lambda',\kappa/2)$, for instance half that minimum. Subtracting $\theta$ from each rate pays the four-site tree weight; each of the five decorated-site sums is bounded by the infinite-lattice exponential sum at the residual rate. The three pairings and $12^3$ remaining finite spin/color coordinates supply fixed multiplicities. This proves (1) for the whole conditional law at finite coupling. The distinct raw density coefficient includes disconnected products at large separation, which are retained by the exact quadratic extraction.

The normalized scalar in this argument is the lifted fine heat factor $\mathcal W(L_f)$ on the complete fine admissible fiber, including the full original Haar and gauge weights. The subsequent physical Berezin integration multiplies it by $\operatorname{Pf}(CD)/\operatorname{Pf}(2C)$, as in the original block identity. The extra factor stays inside any claimed source-free physical integral; no covariance of that differently weighted physical law was used in (7). For any ordered family of original fine $L^2$ test rows $F$, writing $G=L_f^{-1}$, the very same lifted integral retains the original bordered skew matrix
$$
 \begin{pmatrix}
 CD & (2/\sqrt3) C B G C^{-1} F^T \\
 -(2/\sqrt3)F G B^\dagger & F G C^{-1} F^T
 \end{pmatrix}.
$$
Thus mixed rows and the fine contact block remain in every corresponding Pfaffian coefficient, with the original Berezin ordering, also at retained zeros. Gauge-dependent rows are inserted inside the fine integral as in the native block. Bound (1) is on the four retained labels and includes every position and spin/color component. A norm rooted only at the first *position* follows by summing its twelve coordinates in (1). This first-block theorem does not replace the global coarse-ensemble or all-scale source estimates in C12–C17.
