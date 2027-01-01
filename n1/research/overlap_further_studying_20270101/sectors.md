# From separated windows to signed sector coefficients

Use the selected four-antiperiodic adjoint overlap regulator of [the lattice revision in the product note](filtered.md). References below are in O. The finite inputs are theta_response_dec29/vacuum.md §1, overlap_np_index_four_minimal_kernel_dec26.md §8 and overlap_np_charged_saturation_continuum_target_dec26.md §§1,5. Use the common bare mass and sign selecting $k>0$. We separate an exact finite identity from two estimates needed for the limit.

## 1. A probability law including all coincident marks

Write $L$ for the physical side and $V=L^4$. Let $d=2k$ and $R_k=[m^d]Z_k(m)$ for the **signed** sector. On its minimal kernel stratum use the probability proportional to the original measure times the leading positive Pfaffian coefficient. Denote this expectation by $\mathbb E_k$. The zero-mode space $K$ has quaternionic dimension $d$. For $B$ a set of sites put $A_B=P_K1_B|_K$ and write $A_x$ for a singleton. These compressions are positive with sum $I$. Traces below are real quaternionic traces, equivalently half the complex trace.

For ordered marks define the probability $\Pi_k$ by
\[
 \int \prod_{i=1}^d f_i(x_i)\,d\Pi_k =
 \frac1{d!}\mathbb E_k [t_1\cdots t_d]\det_{\mathbb H}
       \left(\sum_{i=1}^d t_i A_{f_i}\right).
\]
The mixed coefficient is positive or zero by rank-one expansion, also for repeated sites. The all-ones test gives one. By polarization this specifies a symmetric measure. Under the exact pure-source selection and calibration $z$ of the cited notes, the unnormalized saturated $d$-point measure divided by the massless partition function is
\[
                  G_k=d!\, z^d (R_k/R_0)\Pi_k .
\]
In particular extra kernels and lower-degree subtraction terms do not saturate. This identity uses the literal polarized marks, with their diagonal convention fixed by the kernel Pfaffian. No freedom to add local continuum contacts is used. Equality to the physical separated hierarchy is needed only on disjoint supports.

## 2. The exact collision criterion uses just one cube

For $B$ a physical cube define $e_2(A_B)=((\operatorname{tr} A_B)^2-\operatorname{tr}(A_B^2))/2$. Then
\[
  \mathbb E_{\Pi_k}\binom{\#\{i:x_i\in B\}}2=\mathbb E_k e_2(A_B). \tag{1}
\]
Indeed the generating function of that count with variable $1+t$ is $\mathbb E_k\det_{\mathbb H}(I+tA_B)$ by setting all profiles equal. Diagonalize $A_B$ and extract the coefficient of $t^2$. The eigenvalue products in $e_2$ involve **different** modes. A single sharply localized mode of unit weight can contribute zero, even when a trace-square estimate is large.

Take $B$ to be a half-open cube of side $\delta L$, $0<\delta<1/2$, translated by a uniform continuous four-torus shift. Let $J_k(\delta)=\delta^{-4}\mathbb E_{k,\mathrm{shift}}e_2(A_B)$ and $p_k(\delta)$ the probability that some pair lies within periodic sup distance $\delta L$. Then, with strict distance inequalities,
\[
    \frac{J_k(\delta)}{\binom d2}\ \le\ p_k(\delta),
    \qquad p_k(\delta/2)\ \le\ 16 J_k(\delta).              \tag{2}
\]
In fact $J_k$ is the expectation of the sum over unordered pairs of
$\prod_{\alpha=1}^4(1-\operatorname{dist}_\alpha(x_i,x_j)/(\delta L))_+$, by the volume of allowed shifts. Each weight is at most one, vanishes outside the cube of relative differences and is at least $1/16$ inside half that cube. This proof holds with sub-lattice shifts of the test box, even if $\delta L$ is not an integer multiple of the spacing. The cutoff limit is taken first.

Hence vanishing relative collision mass is **equivalent** to
\[
       \lim_{\delta\downarrow0}\limsup_{L\to\infty}\limsup_{a\to0}
                        J_k(\delta)=0.                    \tag{C}
\]
This only requires one compressed kernel and the reduced ensemble, without measuring a $2k$-point density. It tests relative collisions, including genuine diagonal contacts. For example a uniform bound on $V a^{-4}\mathbb E_k\sum_x(\operatorname{tr}A_x)^2$ suffices by Cauchy–Schwarz in the cube, but is stronger.

## 3. A signed dilation estimate

Choose a nonnegative smooth probability density $\Phi_{k,\delta}$ on $d$ copies of the centered unit box, compactly supported in its interior, excluding all pair distances below $\delta$ in the unit torus. Use a finite sum of products of smooth bumps with disjoint supports within each product. It can be chosen bounded by $1+O_k(\delta)$ and constant $1+O_k(\delta)$ outside the $O(\delta)$-thick pair and box-boundary strips. For instance take a smooth mesh partition of unity of diameter below $\delta/8$, discard boxes meeting the boundary strip and tuples whose closed cells approach within $\delta$, then normalize. The removed Lebesgue volume is $O_k(\delta)$. Translation invariance of each mark marginal gives boundary-strip mass $O_k(\delta+a/L)$.

For $t\le L$ define
\[
 W_k(t)=\int t^{-4d}\Phi_{k,\delta}(x_1/t,\ldots,x_d/t)\,dG_k .
\]
The points are in a centered coordinate box. At a fixed physical $t>0$, separated convergence and the common chiral moments give $W_k(t)\to\xi^k$ in the ordered limits. Here positivity and $\xi>0$ are assumed in the pure-mark orientation. At $t=L$,
\[
 W_k(L)=\frac{(2k)!z^{2k}}{V^{2k}}\frac{R_k}{R_0}\,a_k,\qquad
 a_k=\int\Phi_{k,\delta}(x/L)\,d\Pi_k .
\]
By (2), $|a_k-1|\le C_k(\delta+a/L+p_k(C_k\delta))$. Under (C) the endpoint factors approach one in the ordered limits followed by $\delta\downarrow0$.

The following additional estimate suffices. Require positive windows on the path of integration and, with $R$ fixed or taken large after the volume limit,
\[
 \lim_{\delta\downarrow0}\limsup_{R\to\infty}\limsup_{L\to\infty}
 \limsup_{a\to0}
 \left|\int_R^L\!\left(\frac{\dot W_k(t)}{W_k(t)}
                  -k\frac{\dot W_1(t)}{W_1(t)}\right)\frac{dt}{t}\right|=0 ,
 \qquad \dot W=t\,\partial_t W .                         \tag{D}
\]
Use the corresponding two-point profile for $W_1$. Every derivative is computed by replacing $\Phi$ by $-(4d+\sum_i y_i\cdot\nabla_i)\Phi$. No derivative of the measure or product at coincident points occurs. This is a signed estimate. A common multiplicative drift $W_j(t)\propto b(t)^j$ cancels exactly. A concrete stronger supplier for each fixed $\delta$ is a bound on the integrand by $C_\delta(t^{-\gamma}+L^{-\gamma})$ with $\gamma>0$, uniformly after the cutoff limit on each compact $[R,L]$. The integral then costs at most $C_\delta(R^{-\gamma}/\gamma+L^{-\gamma}\log(L/R))$. Equivalently one may bound the signed logarithmic changes on dyadic intervals including the last incomplete one.

**Conditional result.** If (C) holds for $1,k$ and (D) holds for $k$, then
\[
 \lim_{L\to\infty}\lim_{a\to0}
       \frac{R_k R_0^{k-1}}{R_1^k}=\frac{2^k}{(2k)!},
\]
where without existence at individual sides the assertion means vanishing ordered limsup of the absolute error. Indeed the fundamental theorem of calculus identifies the integral in (D) with the change of $\log(W_k/W_1^k)$. At fixed $R$ its starting value tends to zero. At the endpoint the exact ratio equals
\[
       \frac{(2k)!}{2^k}\frac{R_k R_0^{k-1}}{R_1^k}
                              \frac{a_k}{a_1^k}.
\]
Take the stated limits. This gives $1/6,1/90,1/2520$ for $k=2,3,4$, and $\mathcal R\to1/3$. Neither the normalization $z$ nor an absolute lower bound on its large-volume running enters the ratio.

(C) and (D) remain unproved for the selected measure. The latter is an exact way to locate the missing large-volume information. It cannot be inferred from constancy for every fixed separated window. These statements concern the highest harmonic at each fixed order. Analyticity or uniform tail bounds would still be needed to sum the mass series or identify a probability law at nonzero mass.
