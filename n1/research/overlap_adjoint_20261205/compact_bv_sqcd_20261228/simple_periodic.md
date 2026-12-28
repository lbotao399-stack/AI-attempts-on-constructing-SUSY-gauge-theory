# Periodic spin and a lower bound without magnetic flux

We compare two spin structures of massless pure super Yang–Mills for **every fixed simply connected compact simple group**. In particular the comparison applies in types $G_2,F_4,E_8$. The small-box proof uses three weak, noncommuting links in a principal three-dimensional subalgebra. The periodic vacuum coefficient itself vanishes at the identity. Introducing a flat color twist with no invariant adjoint vector, as in [Zero sections 1–3](../overlap_vacuum_energy_zero_dec26.md), would require an additional group-dependent existence proof.

## 1. Conditional statement

Use the physical links and massless adjoint fermion of [Start](simple_start.md) and all the hypotheses of [Flow](simple_flow.md), [Vacuum](simple_vacuum.md), [Local columns](simple_columns.md) and [Positive functional](simple_positive.md). Use the revision in Start for all parent papers, including Zero. We use the same results on connected sums, indicators and holomorphic norms as there. Choose the **second** spacing prescription of Vacuum, so $x^{1/8}\le n_0\le3x^{1/8}$. The first ratio $L_*=3^k$ is fixed before $x$. Write
$$
 n_s=n_0\,3^i M_{0,s},\qquad V_s=n_s^4,\qquad
 D_{\chi,i,N}=e^{-u_0}{\cal Z}_\chi,\qquad \delta=R_x z .
$$
Here $A$ has four antiperiodic signs and $P$ four periodic signs. Both have trivial center background. **All** numbers, including the total subtraction $u_0$, are fitted using $A$. For all the histories with extra initial steps in Vacuum section 2 the following hold uniformly.

* Both $D_{\chi,i,N}$ satisfy Vacuum (2)–(3) on their common disk and interval, with common enlarged constants. They are strictly positive at real arguments. The estimates are uniform in depth and period. After holomorphic subselection neither function vanishes identically at any fixed period.
* For limits along such a common depth subsequence
$$
                   0\le D_{P,i}\le D_{A,i}
             \quad\text{on the real interval}.                       \tag{1}
$$
The ratio $r_i=D_{P,i}/D_{A,i}$ extends analytically across the real zeros of $D_{A,i}$, with values in $[0,1]$. The normalized logarithms $-3^{-4i}\log r_i$ have uniformly bounded exponential moment on the test interval, with a possibly small positive exponent.
* At fixed $i$ and $D_{A,i}>0$ the periodic expressions with the **single** denominator $\mathcal Z_A$ satisfy the fixed-box compactness estimates for products of Local columns. A constant is evaluated as that constant times $r_i$. Section 2 gives a sufficient condition for the scalar errors of an identity to cancel in this comparison.

The conclusion about $P$ is a bound on a periodic integral. The physical reflection-positive limit uses $A$ throughout.

## 2. Winding estimates with variable steps

Every regular formula has a lift to the covering lattice with the sign in each spin walk. On a nonwrapping support the change of spin trivialization on the lift removes these signs. This applies to open paths in the covariantized bands, at insertions, at changes of index and at repairs. The link tests, spectral gaps and real tag law are unchanged. For example all projected ranks on the good collar differ from the plus rank by a multiple of $2h^\vee$ in both systems by Start section 2, using continuous flat unitary twists for the index. The centered projection thus works in both. All bands, stationary comparison inverses and their open endpoints have the estimates **at** $p=0$ of [Bands sections 1–3](../overlap_schedule_bands_dec26.md). The graph over the plus space at $p=0$ is never used in that integration.

We detail the uniformity needed to apply Zero Lemma 1 on a changing schedule. Write $b_s=\lceil(\log x_s)^2\rceil$, $\nu_s=n_s/b_s$. For all $t\ge s$, after delay,
$$
 \nu_t\ge c\,\nu_s M_{s,t}^{19/20},\qquad
 \nu_s\ge c\,3^i x^{1/8}M_{0,s}^{19/20}/b_0 .                       \tag{2}
$$
Indeed $x_t=x_s+B_g\log M_{s,t}$ and $\partial_v\log(\log v)^2=2/(v\log v)$. Only one rounding cost is needed for the entire interval. Reserve a fixed excess exponent in the cover norm of a wrapping output. A connected read set that cannot use its lifted chart has at least $c\nu_s$ cover balls. A winding coefficient of a localized one-particle or stationary kernel costs $C'_j e^{-c'_j n_s}$ times its usual polynomial factors. By the delay bounds of Flow section 4 this is smaller than $e^{-c\nu_s}$ with fixed $c>0$ and a reserve to absorb any specified fixed power. The sign comparison is made on the **whole** connected support before cancellation by local Taylor readings. The scalar or Taylor reading of a wrapping term is charged to that term. This is important even for a final row with just one site.

Insert the arrays of $A$ with the spin signs of $P$ in the new step and then change the arrays, as in Zero (3). In the first difference the estimates on all terms away from a common chart have the preceding gain. In the second difference mark one changed input. Its principal linear part can be estimated before the short zero improvement, at the cost of the $L_{s+1}^4$ preimages, bounded open ends and finite polarization constants. Remaining occurrences use the rooted estimate with a second hit in Flow section 4. On a flag use the failed-test gain there with the same real indicators. The proof uses Cauchy's estimate on the input arrays with the tests fixed. A small input **without** a short zero can be left in the expansion, since the readings subtracted in $P$ are exactly the numbers of $A$. There is no inversion of a new wave test or of the periodic partition function. For the heat comparison of Positive functional use also the rough first residual and two same-type mass slots with the bound in its (3). The principal transmission before improvement only needs the preimage bound, also on a pair.

In absolute units bound the propagation of a difference through the step to $s$ by
$$
                         C_s^*=(1+x_{s+1})^{C} .                      \tag{3}
$$
Here and below $C$ may depend on a fixed finite label list. This deliberately crude estimate pays the neighboring ratios, their fixed powers for each **marked** jet, inverse test and slot radii and the losses $C'_j(1+b_{s+1})^{C'_j}$ of Flow before delay. Arbitrarily many **unmarked** slots still use the weighted row, column and flag estimates, including the weight ramp, before (3) is taken. For finite orders on the coarser side of a label's start one can use their individual bounds. In a product expand by the partition of its labels at the changed occurrence. A fixed-label renormalized input and products of inputs on complementary sublists cost at most $(x_{s+1}M_{0,s+1})^C$ at level $s+1$ by Local columns. Normalize each sublist by a common such power **per label**, for tests of bounded physical seminorm. The factor for an unchanged sublist is then paid once when that sublist leaves the distinguished chain. There are at most the number of labels such divisions on any one chain. Equivalently expand the triangular product recurrence, distinguishing one branch at each join. The bound still has one factor (3) per step and an overall polynomial at the largest level visited.

With $c$ reduced, the resulting error estimate follows from
$$
 \sum_{t\ge s}
    \left(\prod_{a=s}^{t-1} C_a^*\right)
           (x_t M_{0,t})^C e^{-2c\nu_t}
                       \le e^{-c\nu_s}.                               \tag{4}
$$
Indeed $t\le\log_3 M_{0,t}$, so the logarithm of the loss is at most $C'(1+\log M_{0,t})(1+\log x+\log(1+\log M_{0,t}))$. Absorb it using (2), then sum the remaining geometric tail in $\nu_t$. All margins can be imposed also at the initial index. This closes downwards in a strict enlargement of the unmarked input balls, from $w_s/1000$ to $w_s/500$, since $e^{-c\nu_s}=o(w_s)$ uniformly. It works also for the heat allowance $W_s$ of Positive functional. Extract the short constants in the respective ensembles, leaving the other differences in the arrays. The scalar difference per root obeys (4). Thus the extra total scalar has modulus at most $\sum_s V_s e^{-c\nu_s}\le V_0$. Use Vacuum (5) at zero to get the complex upper bound, with $M$ enlarged. The same proof at any fixed level gives the bounds on the whole exterior space. In particular the fixed-period compactness argument of Positive functional goes through with the lower bound for $D_A$ at $D_{A,i}>0$. For a test crossing a cut use its own spin trivialization.

A useful variant concerns a neutral sum $Y^{(q)}$ with one anchor, including connected subtractions with the prescribed sublist order. Suppose $k_s^{(q)}$ bounds the arrays and extracted scalar per root for this insertion in $A$, including products of the proper sublist arrays whenever they occur. Use bounds **before** dropping wrapping supports, with a reserved exponent there. An ordinary number can be subtracted exactly before defining $k$. Suppose
$$
       k_s^{(q)}\le C (x_s M_{0,s})^C,\qquad
       k_s^{(q)}\longrightarrow0\quad\text{at each fixed }s .          \tag{5}
$$
In the transport of a marked difference keep the one factor $k_t^{(q)}$ at its origin. For an unchanged array multiplying a difference of the unmarked background at $t$ use (4) there. For a changed proper sublist keep its other factors at the corresponding split, or apply the same argument to their tensor product. This last use requires estimates on the **product with independent input levels**, or a product bound propagating to the coarser level by (3). It suffices at a split to retain polynomial estimates on undistinguished factors if the distinguished sublist itself tends to zero at each fixed level. Summing over all coarser levels as in (4) bounds the difference of the total scalars by
$$
                    C\sum_{s\ge0} V_s e^{-c\nu_s} k_s^{(q)}             \tag{6}
$$
with a smaller $c$ and the corresponding larger $k$ in the sublist case. By dominated convergence at fixed period it tends to zero. The difference of terminal arrays tends to zero too. Consequently this error disappears in $w_P-r_i\omega_A$ even if the *common* total scalar is large. Pointwise cancellation of an integrated mean would not imply (5).

## 3. Lifting the constant spinors

Here is a purely finite-dimensional ingredient. Normalize $T_1,T_2,T_3$ in the compact Lie algebra so
$$
         [T_i,T_j]=\sum_k\varepsilon_{ijk}T_k,\qquad
          \mathfrak g^{T_1,T_2,T_3}=0 .
$$
For existence take simple Chevalley generators $e_b,f_b,h_b$, with $e_b^\dagger=f_b$ in compact convention. Express $H=2\rho^\vee=\sum_b c_b h_b$. Each $c_b>0$ since $H$ is the sum of positive coroots. With $E=\sum_b\sqrt{c_b}\,e_b$ and $F=E^\dagger$, the relations $[H,E]=2E$, $[H,F]=-2F$, $[E,F]=H$ give the required compact triple by taking $-i$ times the usual Hermitian generators $(E+F)/2,(E-F)/(2i),H/2$. The centralizer is in the Cartan by regularity of $H$. Commuting with $E$ forces every simple root to vanish on it. Thus $J_i=i\,{\rm ad}(T_i)$ act in a sum of nontrivial spins $j$, all integral since $\alpha(H)/2$ is the height of a root. For the three Pauli matrices,
$$
                   \sum_{i=1}^3 \sigma_i\otimes J_i                   \tag{7}
$$
has eigenvalues $j$ and $-(j+1)$ on the two summands in spin $1/2$ times spin $j$, by subtracting the two Casimirs from that of the tensor product. Its inverse has norm at most one. This computation needs no theorem about the list of principal exponents.

Take a periodic terminal box of side $n$, first with arbitrary even $n$ sufficiently large. Let $\epsilon=n^{-2}$, and prescribe constant links
$$
       U_i^*=\exp(\epsilon T_i)\quad (1\le i\le3),\qquad U_4^*=1 .
$$
Write $H(U)$ now for the terminal band projection, $H_f=H(1)$ and $C(U)=(1-H(U))G_0(U)H(U)$ for the stationary displacement of [Stationary section 1](../overlap_occupied_stationary_dec24.md). On the common collar the paired wedge uses $\Psi_{H(U)}$. Take links within chord $r$ of the prescribed ones with $r\le\epsilon^2$. Plaquette chords are $O(\epsilon^2+r)$. From the path bounds of [Curvature sections 2–4](../overlap_occupied_curvature_dec24.md), Bands and the degree-one and degree-two **transported curvature** rows of [Varying stationary](../overlap_schedule_stationary_dec26.md),
$$
 \begin{split}
 D&=(1+C(U))H(U)|_{\operatorname{ran} H_f},\\
 D^\#&=\left(H_f+\epsilon\,\dot H_f\right)|_{\operatorname{ran} H_f},
       \qquad
 \dot H_f=\left.\frac d{dv}H((\exp(vT_i))_{i=1}^4)\right|_{v=0},
       \quad T_4=0,\\
 \|D-D^\#\|&\le C_*\epsilon^2 .
 \end{split}                                                         \tag{8}
$$
Indeed the projection has two bounded path derivatives in absolute row and column sums, and the stationary graph itself costs $O(\epsilon^2+r)$ in these sums. The constants are uniform in all steps above the terminal one by recovery at the first index. In particular no factor $n^4$ occurs in this estimate.

Both parts of $D^\#$ commute with translations. To compute the first derivative, turn on just one constant link direction at a time. Each such path of fields is flat. The unitary shifts commute, so a transported Fourier coefficient is the free coefficient evaluated with the corresponding momentum shift on each color eigenvector. This holds for all winding paths too. The retraction to a projection is the identity on an exact free symbol at shifted momentum. Thus the derivative is the free momentum derivative multiplied by the Hermitian color generator, with a common sign from the shift convention. By [Original bands (4)](../overlap_occupied_bands_dec24.md) and Bands (1)–(5),
$$
            H_f(0)=P_-,\qquad
            \partial_\mu H_f(0)=i\Gamma\gamma_\mu/2
$$
on **every** smooth comparison history, including the bare band. Here the total-width normalization is $1/M_{0,N}$. In a Weyl basis the three spatial chiral blocks, up to common unitary factors on the two spin spaces, are the Pauli matrices. It follows that $A^\#=P_+D^\#$ has least singular value at least $\epsilon/2$ at momentum zero by (7). At other momenta it is bounded below by $c|p|-C\epsilon\ge c|p|/2$ using $|p|\ge2\pi/n$ and the graph estimate of Vacuum. Hence $A=P_+D$ is invertible with least singular value $\ge c'\epsilon$ by (8).

Two details about this argument are useful for the relative estimate. Write $B=P_-D$ and likewise for $B^\#$. Put $X=BA^{-1}$ and $X^\#=B^\#(A^\#)^{-1}$. For each coordinate unit site vector $e$ of the proper chirality,
$$
 \|(A^\#)^{-1}e\|^2,\ \|X^\# e\|^2,\ \|(X^\#)^\dagger e\|^2
       \le C n^{-4}\left(\epsilon^{-2}+\sum_{p\ne0}|p|^{-2}\right)
       \le C'.                                                       \tag{9}
$$
The first term is exactly balanced by the volume. For the second sum use dyadic shells. The same bound holds for $A^{-1}e$ by factoring out $A^\#$ on the left. With $\Delta A=A-A^\#$ and $\Delta B=B-B^\#$ use
$$
                X-X^\#=(\Delta B-X^\#\Delta A)A^{-1}.
$$
On a site column the right side costs $O(\epsilon)$, by $\|X^\#\|=O(\epsilon^{-1})$ and the site bound for $A^{-1}$. On a site column of the adjoint use the site bound for $(X^\#)^\dagger$ and $\|A^{-1}\|=O(\epsilon^{-1})$. Thus (9) persists, with an additive $o(1)$ in the site norms, even for nonconstant perturbations. To include slots projected by $H$ and $1-H$ use their absolute column sums. This determines a finite initial slot weight **before** fixing $x$. The larger stationary constants in (8) only delay how large $n$ must be.

Secondly the displaced paired vacuum coefficient obeys
$$
        A_C=\langle\Omega_+,\ \bigwedge(1+C(U))\Psi_{H(U)}\rangle
                   \ge (c'\epsilon)^{2d n^4},\qquad d=\dim G .        \tag{10}
$$
In fact $H(U)$ on the free range is a contraction onto its range by the norm gap $O(\epsilon)$ and the equal ranks. In a paired basis the determinant of this contraction is real positive and at most one. The determinant of $A$ is this number times $A_C$. Both determinants are quaternionic in the complex representation by the reality of Stationary section 2. The determinant of $A$ is at least the right side by its least singular value. This proves (10) with the phase fixed, with no assertion that the massless graph at the trivial field exists.

## 4. Periodic boxes

For $0\le i<k$, use $n=n_0 3^i$, $r=x^{-1}$. Then $r\le\epsilon^2$ for sufficiently large $x$, uniformly for these finitely many $i$. The plaquette chords are $O(x^{-1/2})=o(t_0)$, where $t_0=x^{-1/2} S_x$. All small-field tests at the terminal level pass, including any fixed enlargement of their neighborhoods. In particular the terminal repair is inactive. The field has links of size $O(x^{-1/4})$ in the displayed gauge. It is the **plaquette** test of the gauge-invariant indicator that is needed here.

Include the entire stationary displacement in the reference wedge. With the graph in (9) extended by zero on minus, set $T=\bigwedge(1+X)$. Then
$$
             T\Omega_+=\bigwedge(1+C(U))\Psi_{H(U)}/A_C,\qquad
             \langle\Omega_+|T=\langle\Omega_+| .
$$
By [Small (4)](../overlap_division_small_dec24.md), conjugation by $T$ changes each creation column by $1-X$ and each removal column by $1+X^\dagger$. Hence the weighted sum of the remaining regular exponential, omitting its constant one, costs at most
$$
             \exp(V_0 w_0/500)-1\le1/2,\qquad
             V_0\le C_{L_*}x^{1/2},\quad w_0\le S_x/x .
$$
This holds relative to (10). Expanding the stationary displacement by an absolute cost $V_0\epsilon^2$ instead would give no such small bound. The scalar outside the wedge after compensation has real exponential bounded below by $e^{-M' V_0}$, using (4) for the difference of the scalar subtractions and Vacuum (5) for the action. The Haar mass in each translated chord ball is at least $c_0 x^{-d}$. The actual marginal on any other terminal event is nonnegative by the positive real link kernels and the bare paired overlap. The same is true with unobserved tags averaged. Integrating the chart gives
$$
 D_{P,i,N}\ge\tfrac12 (c_0 x^{-d})^{4V_0}e^{-M' V_0}
                    (c'\epsilon)^{2d V_0}\ge e^{-A_0 V_0}             \tag{11}
$$
on the real interval. For arbitrary sides and depths strict finite positivity alone follows also by using (7)–(10) on the **bare** lattice with zero displacement, and an open neighborhood inside the positive support. This last argument is not used as a uniform lower bound.

Compare $(p,i,N)$ with $(p+1,i-k,N+1)$ for $i\ge k$, with $p$ the number of extra initial steps. The two parameters $t,y$ in Vacuum (7)–(9) produce precisely the same bare coefficient by the fits in **$A$**. This also identifies the two bare periodic integrals, which use that same coefficient on the same fine torus. The normalizing constants in both are those already compared in $A$. Thus (9) of Vacuum holds for $D_P$ at those parameters. Its three-lines and zero-factor arguments starting from (11) prove the first claim of section 1.

## 5. Comparing the two vacuum coefficients

For $\widetilde{\mathcal Z}$ use the heat and real mass comparison of Positive functional section 3 with all trial numbers fixed in $A$. First change the spin at the exit of one axis from antiperiodic to periodic. In the layer proof of its section 2 the two interior half integrals are unchanged. Each exit channel has an extra factor $-1$. With the other three signs arbitrary and fixed, the squared interior norms with coefficient one in the antiperiodic case are multiplied in the periodic case by $(-1)^{\#\text{ exit channels}}$. The other three seams still belong to matched rows. The absolute value is bounded by the unsigned sum for each layer approximation. Take the layer limit and use each of the four axes in turn to obtain
$$
                     |\widetilde{\mathcal Z}_P|
                           \le\widetilde{\mathcal Z}_A .
$$

To remove the comparison, let $u_0,\widetilde u_0$ be the two total subtractions in $A$. The two compensated integrals there differ by $o(1)$ at fixed $i$ directly by the array estimates of Positive functional section 3 at level zero, before division. For $P$ we need
$$
       e^{-u_0}\mathcal Z_P-e^{-\widetilde u_0}
                         \widetilde{\mathcal Z}_P\to0.                 \tag{12}
$$
We give the level choice explicitly, adapting Zero (7a)–(7d). Put $s_*=\lceil 2\log_3 N\rceil$, for large $N$ less than $N$. By (2) the winding difference there is $O(e^{-c N^{19/10}})$. At that level the two arrays in $A$ differ by at most $4\cdot2^{-(N-s_*)}$ in the units of the trial balls. The two arrays in $P$ therefore differ by $O(2^{-N/2})$. At $s<s_*$ their exact real rules are the same, with changed arguments, including any remaining pair and wave. The indicator partitions are common. The estimate (3) applies to differences of the inputs and also to the trial numbers, by Cauchy on the lines in the enlarged domains of the fixed-point argument. These numbers differ by at most $C 2^{-(N-s)}$ in trial units. Here $x_s\le C_x(1+s_*)^2$ by $x_{s+1}-x_s=B_g\log L_{s+1}$ and the delay on $L_{s+1}$. Consequently
$$
 \left(\prod_{s<s_*} C_s^*\right)V_{s_*}
             \le V_0 \exp\{C_x(1+s_*)^2\}=V_0\,2^{o(N)} .
$$
Thus the differences below $s_*$ are $O(2^{-N/4})$, also for the extractions per root at these steps.

Call the changes in extracted totals from $A$ to $P$ in the two integrals $d$ and $\widetilde d$. Their absolute values are at most $C V_0$ by (4). Their difference above and at $s_*$ is bounded by $C\sum_{s\ge s_*} V_s e^{-c\nu_s}=o(1)$. Below $s_*$ it is $O(s_* V_{s_*}2^{-N/4})=o(1)$ by the preceding estimate, grouping together the two physical versus heat differences at fixed spin. The terminal densities with their own constants removed are bounded by $e^{C_x V_0}$ and differ by at most $O(2^{-N/4}) e^{C'_x V_0}$ by the absolutely convergent expansions at level zero. Multiply them by $e^d,e^{\widetilde d}$ to get (12). This proof needs neither a lower bound for a finite heat supertrace nor a mass fit in $P$.

The layer inequality and (12) give (1) since $e^{-\widetilde u_0}$ is positive on the real interval. Montel subselection and Vacuum (2)–(3) apply to both analytic functions. At an isolated zero of the denominator a pole of the ratio is impossible by the bound on neighboring real points. Finally off a finite set
$$
     0\le-3^{-4i}\log r_i
           \le n_0^4\left(M-V_0^{-1}\log D_{P,i}\right).
$$
The asserted exponential moment follows by Fatou from Vacuum (3), with exponent $\lambda/n_0^4$. A possible isolated zero of the ratio is immaterial to this estimate. Excluding those zeros and controlling the **derivative** of this ratio require further information.

## 6. Finite checks

[Periodic checks](check_periodic.py) resolve the principal spins by root height in all five exceptional types and samples of the four classical families. They test (7) on the spin matrices, the zero and nonzero momentum singular values of the bare Wilson band in the noncommuting chart and the unit-site estimates under a nonconstant perturbation. These are independent checks of the finite estimates. They do not test the connected-sum hypotheses of section 1.
