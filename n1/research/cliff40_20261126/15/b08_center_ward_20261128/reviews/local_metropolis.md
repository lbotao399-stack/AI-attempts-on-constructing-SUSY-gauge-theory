# Exact local Metropolis decisions for the absolute Majorana density

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149.

**One bond.** At an invertible starting field write $K=CD$ for the original skew Wilson–Majorana matrix and $\Delta K=C(D'-D)$ for the proposed single-link change. The two hopping blocks contain the complementary rank-two spin projectors and the difference of two real colour rotations, or its transpose. The colour difference has rank at most two: a relative rotation in three dimensions fixes an axis. Each hopping block therefore has rank at most four and norm at most two. They map between distinct endpoint sites in opposite directions, giving $\operatorname{rank}\Delta K\le8$, $\|\Delta K\|\le2$. Twelve endpoint spin-colour slots suffice on each side. A spatial spin projector is brought to diagonal form by a unitary spin basis change. At the temporal seam both changed hopping blocks acquire the boundary minus sign. All stated bounds survive.

**Inverse.** Assume $\operatorname{Re}D\ge hI$, $h>0$, at the starting field. In the original mass cap $\|D\|\le M=8+1/2592$. Write $r=(M-h)/(M+h)$ for $h<M$. For the [degree-$J$ Chebyshev residual](../physical_period/local_sea.md) the exact uniform scalar bound on $[h^2,M^2]$ is $\eta_J=2r^J/(1+r^{2J})$. The corresponding inverse polynomial $G_J$ for $D$ satisfies

$$
\|D^{-1}-G_J\|\le\eta_J/h,\qquad
\max(\|K^{-1}\|,\|G_JC^\dagger\|)\le (1+\eta_J)/h .
$$

The charge matrix $C$ is unitary. The approximate skew covariance is $G_J C^\dagger=p(K^\dagger K)K^\dagger$, where $p$ is the inverse polynomial of degree $J-1$. Its transpose is its negative by polynomial intertwining across $K^\dagger$. It propagates at most $2J-1$ lattice steps. If $h=M$, $D^{-1}=D^\dagger/M^2$ suffices.

**Quartic ratio.** For a skew Takagi factorization of the update, write $\Delta K=U\Sigma U^T$, with $U^\dagger U=I$ and $\Sigma$ a direct sum of at most four nonzero blocks $\sigma_i\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $0<\sigma_i\le2$. For any skew covariance $G$ put $A=U^T G U$. The square root of $\det(I+t\Sigma A)$ that equals one at $t=0$ is the polynomial

$$
\frac{\operatorname{Pf}(\Sigma^{-1}+t A)}{\operatorname{Pf}(\Sigma^{-1})}
=\sum_{S\subseteq\{1,\dots,\operatorname{rank}(\Sigma)/2\}}
(-t)^{|S|}\!\left(\prod_{i\in S}\sigma_i\right)\operatorname{Pf}(A_{I_S,I_S}),
$$

where $I_S$ consists of both coordinates of the selected blocks. Expanding the Pfaffian in paired rows gives the equality, including the empty term one. For $G=K^{-1}$, Sylvester's determinant identity and the constant coefficient identify this polynomial with $\operatorname{Pf}(K+t\Delta K)/\operatorname{Pf}K$. It holds through singular replacements by polynomiality. Equivalently, the first five Taylor coefficients of the compressed exponential of half the trace logarithm give the same polynomial. A positive square root just at $t=1$ would lose its orientation.

For any $2k$-coordinate compression, the Pfaffian variation is bounded by $kL^{k-1}\|\Delta G\|$ between covariances of norms at most $L$. To see the derivative bound, at a nonsingular compressed skew matrix multiply its inverse by its Pfaffian and use its paired singular values. The resulting matrix has norm at most $L^{k-1}$. The Pfaffian derivative is half its trace contraction with the variation; continuity extends it through singular matrices. Apply this to each term at $t=1$ and use $\sum_{k=1}^4\binom4k k2^k L^{k-1}=8(1+2L)^3$. With $L=(1+\eta_J)/h$, the resulting absolute error of the one-bond ratio is at most

$$
8(1+2L)^3\frac{\eta_J}{h}
\le 16(1+4/h)^3\frac{r^J}{h}.
$$

This also verifies the more conservative Cauchy estimate in the coordinating proof. On the circle of radius $1/R$ with $R=\max(1,12/h)$ the interpolated perturbation has norm at most $1/2$, the inverse norm is at most two and the determinant square-root modulus is at most $(3/2)^6$. Differentiation along the matrix segment costs at most $12(3/2)^6/R$ times the compressed perturbation. Cauchy's coefficient estimate, the four nonconstant coefficients, and the compression error $\le4r^J/h$ give $192(3/2)^6 R^3r^J/h$. I also checked the paired-minor signs on a rational $10\times10$ skew matrix with an eight-dimensional update by an independent recursive Pfaffian expansion. Both calculations gave $(8t^4-366t^3+1491t^2-3816t+4023)/4023$.

**Transition and cost.** Propose a new link from the original one-link Wilson conditional distribution at its fixed exterior. The proposal cancels the pure-Wilson factor in detailed balance. The target acceptance probability is $\min(1,|\operatorname{Pf}(K+\Delta K)/\operatorname{Pf}K|)$. Absolute value and clipping are 1-Lipschitz. Hold one fresh uniform variable fixed through all refinements. If a deterministic stage has error bound $E_J$, the uncertain subinterval of $[0,1]$ has length at most $\min(1,2E_J)$. Conditional on the proposal and starting field, before revealing this uniform, the probability of reaching the next stage is bounded by that length. Conditioning on survival to the current stage would change the uniform law. Since $E_J\to0$, the resulting decision agrees almost surely with the exact decision.

Computing the twelve required columns from scratch to degree $J$ costs $O(J(1+J)^4)$ arithmetic operations by finite propagation, using only link and spinor data on that neighbourhood. A sparse active-site buffer or a local box avoids clearing a volume-sized array at each stage. Reusing the previous stages is optional: summing this cost times $\min(1,2E_{J-1})$ already converges for fixed $h$. The Wilson heat-bath proposal also has bounded expected work uniformly in its staple strength $z$. At $z<1$ the Haar trial has acceptance at least $e^{-2}$; at $z\ge1$ the gamma trial in the Wilson link sampler is accepted with probability at least $\Pr\{Y\le1\}/\sqrt2$ for $Y$ of shape $3/2$ and unit scale. This complexity uses exact real arithmetic and exact random draws. A complete ordered sweep on the $4V$ bonds consequently costs $O_h(V)$ in expectation when the same $h$ is available throughout.

Each one-bond transition preserves the absolute sea law, so ordered composition is stationary. At fixed positive mass the global choice $h=m$ applies. On a certified spatial field, all temporal replacements share its lower bound, including at admissible negative mass. An accepted spatial replacement at negative mass can change that bound. A full chain outside the certified class requires its own handling there. Simultaneous independent decisions using the same stale resolvent do not follow from sequential detailed balance. Mixing time, the cost of an independent equilibrium field and signed expectation at a globally sign-changing mass are separate questions.

**Relation to prior work.** The [one-bond result](bond_sampling.md) bounds the number of proposals for an exact conditional draw once its polynomial coefficients are available. The [local sea result](../physical_period/local_sea.md) supplies the finite-range covariance and a truncated global sea density. Here adaptive comparison supplies an exact stationary transition with bounded expected local arithmetic at fixed $h$. Applying the recovered normalized October gauge kernel after a stationary fine-field draw gives the corresponding pushed law. Coarse marks must be evaluated conditionally at that same fine field. The sweep estimate alone gives no mixing bound, signed Ward integral or supersymmetric reconstruction.

## All four bond directions at stationary negative mass

Use the spatial box test and the shrinking negative mass interval of the [conditional temporal marginal theorem](../physical_period/temporal_marginal.md). Its density parameter is $D=18\beta+24$ (a scalar in this section), $\beta/\log N$ has a finite strictly positive limit, and $V=N^4$. Given any fixed $p\ge12$, choose the box parameters for that exponent, including $z=B D^{-1/6}$ and the corresponding mass-window constant $C>B/8$. At all sufficiently large periods, throughout

$$
-\frac{\sqrt{32/27}}{48D}+C D^{-7/6}\le m\le0,
$$

an all-good spatial field gives a common accretivity lower bound $h\ge cD^{-7/6}$. Under the absolute Pfaffian distribution conditional on any temporal links, the bad probability is at most $N^{-p}$. Integration over the actual temporal marginal gives the same bound under the joint absolute measure.

**Spatial moves and box maintenance.** Keep the sum of the site tests in each disjoint box, its bad indicator and a count of bad boxes. A temporal move changes no test. A changed spatial link in direction $\mu$ from $x$ enters four spatial plaquettes. Their forward base sites are $x$ and $x-\hat\nu$ for the two spatial directions $\nu\ne\mu$. At most three distinct site tests and the boxes containing their tested roots need updating after acceptance. Untested upper-face contributions stay zero. Rejection retains all stored sums and flags. An all-good incoming field certifies the decision for *any* proposed link. Its post-update classification determines the method for the next bond. A bad start uses direct skew elimination to evaluate both oriented Pfaffians in $O(V^3)$ real arithmetic operations. The absolute vacuum distribution assigns zero mass to singular starting fields. A proposal with zero Pfaffian has acceptance probability zero.

Exact site-test maintenance costs $O(V)$ initially and $O(1)$ per change if a fixed-size eigenvalue extraction counts as a primitive. The same sweep bound holds with rational operations and comparisons on exact input reals. With $a=\sqrt{32/27}$, the original site test is $Y_x=\min(a,Ds_x^2)$, where $s_x^2$ is the smallest eigenvalue of the $3\times3$ squared-chord Gram matrix of the three forward spatial plaquettes. Enclose $Y_x$ by bisection on $[0,a]$. Test each midpoint by nonnegativity of all seven principal minors of $D$ times that Gram matrix minus the midpoint times the identity. In $O(\log(2+a/z))$ tests one obtains a lower value with error at most $z/2$. Use that value in the cached sums. A box passing the unchanged threshold then passes the original test. If a box fails, its true volume mean is at most $2a/3-5z/2$. Its interior mean is at most $2a/3-2z$ for sufficiently large $N$ since the omitted fraction is at most $3/L=o(z)$, with $L$ the minimum box side. Thus the same concentration proof gives the required exceptional probability. The cost of building and updating these lower values is absorbed by the sweep estimate.

**Refinement and stationary expectation.** At successive degrees $1,2,4,\ldots$ reuse the same acceptance uniform. For $0<h\le1$ the local ratio error obeys $E_J\le2000h^{-4}\exp(-2hJ/M)$, since $16(1+4/h)^3/h\le2000h^{-4}$ and $\log(1/r)\ge2h/M$. Let $J_*$ be the first dyadic degree for which $(2hJ_*)/M\ge\log(8000h^{-4})$. The work through $J_*$ is $O(J_*^5)$ by summing the dyadic fifth powers. The probability of reaching the stage following $2^kJ_*$ is at most
$$
4000h^{-4}\exp(-2^{k+1}hJ_*/M)\le 2^{-2^k}.
$$
The remaining expected work is bounded by a constant times $J_*^5\sum_{k\ge0}2^{5(k+1)}2^{-2^k}$. This proves $O([h^{-1}\log(2+1/h)]^5)$ per good starting transition even if every stage is recomputed.

Start from the stationary absolute sea, or consider a sweep in that stationary law. Each deterministic single-bond substep preserves it, since both decision methods implement the same absolute-target acceptance threshold. At each substep the probability of using dense elimination is therefore at most $N^{-p}$, without independence of the substeps. Summing over the $4V$ ordered bonds gives an expected dense cost $O(V^4 N^{-p})=O(V)$ for $p\ge12$. The entire sweep consequently costs
$$
O\!\left(V(\log N)^{35/6}(\log\log N)^5\right)
$$
in the displayed shrinking mass window. In the smaller window $-b/\beta\le m\le0$ of the same theorem, $h\ge c_b/\beta$ and the bad probability decays as $e^{-c_b'\beta^2}$, so the exponent $35/6$ improves to $5$.

A signed Pfaffian-ratio interval must be retained when recording orientations. If the accept decision is certified, the lower bound on its modulus exceeds the same uniform, which is positive almost surely. Hence that signed interval excludes zero and supplies the sign of the accepted ratio. For a complex disk enclosing a real ratio, intersect it with the real axis first. Rejection preserves the old sign. The initial stationary sign is positive on the good set and can be determined by one dense Pfaffian on the bad set, at expected cost $O(V^3 N^{-p})$. This controls stationary sweep cost and sign bookkeeping throughout the specified shrinking window. Obtaining the initial equilibrium field, the mixing time, and a fixed negative endpoint as $N\to\infty$ remain separate.
