# Fixed bare clover directions on a common fitted history

This is an extension of the fixed-word criterion in 103, Audit §3. The criterion is a finite identity. The estimates on its two current directions below **add** the hypotheses and joint selections of Common, Matching, Conservation, Parts, Matrix, Modulus and Trace. See [SOURCES.tsv](SOURCES.tsv). All identities use the original order of fields and the same raw centered stencils.

## 1. Which variable is fixed?

Let $a=a_N=a_0 L^{-N}$ in the original fixed-ratio scheme. The dimensionless clover is the one-eighth sum of $U_\square-U_\square^{-1}$ over its four oriented leaves. The coefficient $-2\operatorname{tr}(T_j F)$ uses $T_j=-\mathrm i\sigma_j/2$. It supplies no mesh power. In increasing-plane order the physical current insertion is
$$
 \mathfrak B_f(u)=\frac{\sqrt a}{g_0}\sum_o f(ao)
                \sum_{p,\alpha}u_{p\alpha}\, F_p(o)\cdot X_\alpha(o),\qquad
 g_0=\frac{2}{\sqrt{\beta_N-2\kappa_{\rm collar}}}.
$$
Here $X$ is the centered slot in the microscopic source prescription. When ordinary and equation rows are present, retain the same-link incident corrections in Insertions (2), the equation contact and the ordered source signs. The ordinary width-one test has power $a^{5/2}$. Replacing it by $\sqrt a$ costs $a^{-2}$ at a current position. The contact in CloverCurrent (1) has $a^2\sqrt a\,a^{3/2}=a^4$ and the current first. Its estimate is about that contact in its own regime.

Let $g_*=2/\sqrt{x_*}$, $\gamma_N=g_0/g_*$, $b=L^{7/2}$, and $r_s=t_s/t_{s+1}$. Define on the odd block
$$
 bM_s=r_s I+E_s,\qquad R_s=r_s^{-1}bM_s,\qquad
 P_N=R_0R_1\cdots R_{N-1},\qquad
 C_{N,0}=M_{N-1}^{-1}\cdots M_0^{-1}.
$$
All factors can depend on the entire regulator. For a fixed reference orientation $v$ the microscopic orientation is
$$
 U_N(v)=\gamma_N P_N^{-1}v
       =\gamma_N(t_0/t_N)b^{-N}C_{N,0}v .
$$
Indeed, with $B_1=a_0^{-7/2}h t_0/g_*$,
$$
 \frac{\sqrt a\, h t_N}{g_0}U_N(v)=a^4 C_{N,0} B_1 v .              \tag{1}
$$
The $h t_N$ on the left converts to the raw normalized stencil. The bands of Trajectory and the fixed collar shift give $\gamma_N\asymp\beta_N^{-1/2}\asymp(1+N)^{-1/2}$ at fixed starting data. They do not determine a unit asymptotic coefficient in front of $N^{-1/2}$.

For a fixed **bare** orientation $u$, solving $U_N(v_N)=u$ gives the unique answer
$$
 v_N(u)=\gamma_N^{-1}P_Nu.                                           \tag{2}
$$
The inverse factors occur in the opposite order in (1). Even at two levels interchanging their order is unjustified. Boundedness of (2) is equivalent to realizability by bounded reference orientations within this linear construction. A fixed smooth profile and a fixed reference orientation do not imply a fixed bare orientation. Bounded moving reference vectors suffice for [the scalar estimate](TAIL.md), by applying the multilinear prescription at **each** cutoff. All diagonal and scalar counterterms must follow that substitution.

## 2. How much can be inferred from the fitted wave alone?

On an intermediate centered ket the degree-$n$ wave multiplier is $e^{nz_s/2}$. The plus bra keeps only the empty auxiliary word. Thus a test already formed at the physical end has the same fully integrated value under the inserted normalized auxiliary step. The open one-slot multiplier is $e^{z_s/2}$, and the fitted kernels themselves enter the interacting $M_s$. There is no additional wave multiplier to attach to (1). Factoring
$$
 A_s=e^{-z_s/2}R_s
$$
is an algebraic operation on that full matrix. $A_s$ need not equal a matrix constructed at zero wave. The fixed, field-independent unmarked fit solves Wave (6) with the character of APTarget. No gauge or marked differentiation of this fitted number occurs.

For real $z_s$ suppose $\|A_s-I\|\le1-e^{-\delta_s}$, $\delta_s\ge0$. The reverse triangle inequality gives
$$
 \gamma_N\|v_N(u)\|\ge
 \exp\!\left(\sum_{s<N}(z_s/2-\delta_s)\right)\|u\|.
$$
Thus $\|v_N(u)\|\le K$ for $u\ne0$ requires
$$
 \sum_{s<N}(\delta_s-z_s/2)\ge
       \log(1/\gamma_N)+\log(\|u\|/K).                               \tag{3}
$$
This is the direction of 103's necessary inequality. A summable residual with a uniform margin and bounded wave sums would actually preclude the match. The one-step $\|E_s\|\le C/L$ and the subpower wave-product bounds of Trajectory 359–377 alone cannot decide (2). The positive sequences and the perturbations $R_s=(1\pm c/L)I$ test inequalities only. The latter give $(1\pm c/L)^{-N}$ for the normalized inverse, before multiplication by $\gamma_N$. Neither construction solves the unmarked fit or produces its actual columns. A growing upper bound for $\sum|z_s|$ is insufficient to prove divergence. DeletionWave (1) has a fitted pole identity on the increasing schedule. It does not identify its steps with the original fixed-ratio steps or determine the full clover matrix by a scalar.

## 3. Transferring the actual singleton

For the rest of the argument use the common physical bare inputs of Common (1). Scheme 1 is the original fixed-ratio minimal prescription, scheme 2 the increasing schedule with corrected Products. Their depths $N_1=N$, $N_2$ need not agree. The spacings $a^1_{N_1}=a^2_{N_2}=a$ and fitted top inverse couplings coincide, including the same collar shift for $g_0$. Common (2) permits the second reference coupling to vary within its band. No second physical fit is made. Assume the hypotheses of the cited adjoint estimates including their November inputs, the almost-every-coupling and zero-energy selections of Modulus, and the common refinements for both chiralities, matching tests and current vectors. Throughout, take the cutoff limit at each selected period first, then the period limit. A two-sided estimate below means all sufficiently large **selected** periods and all sufficiently large retained depths at each such period, with a possibly period-dependent onset.

In the common unweighted stencil basis use per-volume reference readings $V_i$ and write
$$
 C^i=(h^i_{N_i}t^i_{N_i})^{-1}
                (M^i_{N_i-1})^{-1}\cdots(M^i_0)^{-1},\qquad
 U=(C^2)^{-1}C^1.
$$
Matching (1)–(2) and Line (3) give exactly
$$
 a^4 C^i V_i(u)=\frac{\sqrt a}{g_0}u,\qquad
 V_1(u)=B_1v_N(u),\qquad V_2(u)=U V_1(u).                            \tag{4}
$$
There is no odd singleton scalar, lower reading or unread part of this raw stencil. In particular (4) is an identity before bare integration. Conservation (2) gives the inverse conversion by multiplying the volume factors along the steps. A root reading in scheme 2 must still be multiplied by $(a_0^2)^{-4}$ to be a per-volume reading, where the superscript $2$ indexes the scheme.

Sections 2 and 3 of Matching choose a **single fixed** sufficiently short smooth positive-time profile and its reflection, with disjoint supports, common to both schemes. For its reference Gram matrices $G^i$, let $H^i=(G^i+(G^i)^\dagger)/2$. By the free test, the selected limits and finite-dimensional convergence in Matching (3)–(6),
$$
 cI\le H^i\le CI,\qquad H^1=U^\dagger H^2 U.
$$
Consequently $\sqrt{c/C}\,\|V_1\|\le\|V_2\|\le\sqrt{C/c}\,\|V_1\|$. This step uses a bound in every direction, so it applies to moving vectors. It requires no positivity assertion for the whole finite-cutoff functional. Equality of the microscopic singleton does not identify the two prescriptions for coincident products or auxiliary histories.

## 4. Resolving the two current directions

Take plus output and charge $-1$ first, using separate coefficients for the reflected case. With $\gamma(F)=\tfrac12\sum_{\rho,\sigma}F_{\rho\sigma}\gamma_\rho\gamma_\sigma$, put
$$
 S_\mu=\gamma(F)\cdot\gamma_\mu X,\qquad
 T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X,\qquad
 T'_\mu=T_\mu+\tfrac12 S_\mu=\tfrac12\gamma_\mu\gamma(F)\cdot X.
$$
The first is precisely the $Y$-plane choice $\gamma^{\rho\sigma}\gamma_\mu$ in CloverCurrent 26–33. The Clifford relations give $\sum_\mu\gamma_\mu S_\mu=0$ and $\pi_\flat T'=T'$ for $(\pi_\flat J)_\mu=\gamma_\mu\sum_\nu\gamma_\nu J_\nu/4$. Write $\pi_\sharp=I-\pi_\flat$. By Supercurrent 402–409 and Parts (9)–(11) the proper signed permutations separate the two representations and the current multiplicity matrices are diagonal in $S,T'$. This excludes arbitrary rotations of the two directions. Below we measure the two-current coefficient vector, equivalently the tensor of vector-spinor components in any fixed norm on this space. The result also applies to a fixed component for which the indicated basis stencils are nonzero, by the same scalar action on each component and their distinct two-form halves. No classification of every raw spin-plane word is needed.

Suppress the index $N_2$ on the second scheme's data, writing $\hat h=h^2_{N_2}$, $\hat t=t^2_{N_2}$. In Parts' units set
$$
 A[f]=\frac{a}{\hat h\hat t}\sum_o f(ao) A(o),\qquad
 J_N=\frac{\hat u_1 S[f]+\hat u_2 T[f]}{a\Lambda_N},\qquad
 Z_N=\frac{k_1}{a\Lambda_N}>0.
$$
This $Z_N$ is a current coefficient, distinct from the scalar subtraction, the removed pair reading and the integrated vacuum. Put
$$
 D_N=\frac{g_0\sqrt a\, Z_N}{\hat h\hat t},\qquad
 r_\sharp=\frac{\hat u_1-\hat u_2/2}{k_1},\qquad
 r_\flat=\frac{\hat u_2}{k_1}.
$$
Modulus (1)–(3), Breaking (9) and Trace (2) give respectively
$$
 \lim_d\lim_N 4D_N^2=\frac{a_{\rm trans}}{|\kappa_{\rm Pair}|^2}>0,
 \qquad r_\sharp\longrightarrow1,\qquad |r_\flat|^{-1}\asymp\beta_N .   \tag{5}
$$
Here $a_{\rm trans}$ is the older translation coefficient and $\kappa_{\rm Pair}$ the older-current conversion. Neither denotes a mesh or collar slope. Only the two-sided part of Trace is needed, so the extra hypothesis for its numerical coefficient in Trace (1) is unnecessary for that step.

For an unweighted stencil $A$, $\mathfrak B_f(A)=Z_N A[f]/D_N$. Taking the spin projections in Matrix (1) now gives the finite identities
$$
 \mathfrak B_f(S)=\frac{\pi_\sharp J_N}{D_N r_\sharp},\qquad
 \mathfrak B_f(T')=\frac{\pi_\flat J_N}{D_N r_\flat}.                 \tag{6}
$$
Use these equalities only where their denominators are nonzero. The reference root vector $u_N$ of $J_N$ is a unit vector up to the fixed frame convention. Both projected norms are bounded above and away from zero. Indeed Parts 237–251 and Matrix 204–213 give common convergence with both projections nonzero in the final limit. Given a lower bound smaller than half each limiting norm, first take the selected period large enough, then the retained depth large enough at that period. Equivariance and the root conversion in Conservation 645–661 yield
$$
 V_2(S)=(a_0^2)^{-4}\frac{\pi_\sharp u_N}{D_N r_\sharp},\qquad
 V_2(T')=(a_0^2)^{-4}\frac{\pi_\flat u_N}{D_N r_\flat}.              \tag{7}
$$
Use the phase of $J_N$ in $u_N$ throughout. A common phase has no effect on the norms.

For $u=A S+B T=(A-B/2)S+B T'$ the two projections in (7) belong to complementary fixed subspaces. The triangle inequality gives the upper bound. Applying the two bounded projections separately gives the lower bound, since the maximum of two nonnegative numbers is at least half their sum. Equations (2), (4), (5) and (7) prove
$$
 \boxed{\begin{aligned}
 \|v_N(A S+B T)\|&\asymp |A-B/2|+\beta_N|B|,\\
 \|P_N(A S+B T)\|&\asymp \beta_N^{-1/2}|A-B/2|+\beta_N^{1/2}|B|.
 \end{aligned}}                                                     \tag{8}
$$
The constants are uniform in the two coefficients, which may also vary with the cutoff. For the other direction of the conversion use diagonality on $S,T'$ in scheme 1. The two diagonal moduli of the map $v_N$ are comparable to $1,\beta_N$. Its inverse $U_N$ therefore sends a fixed reference $S$ to a bare vector of order one and a fixed reference $T'$ to one of order $\beta_N^{-1}$. In particular the originally prescribed $S$ direction has a bounded and nonvanishing reference vector, while $T'$ requires one of order $\beta_N$. For bounded $A$ the match stays bounded exactly when $B=O(1/\beta_N)$. The vanishing admixture in the conserved combination can therefore have a finite effect. Under the stated hypotheses a fixed bare $S$ can use (1) of [the tail proof](TAIL.md) with its own matched contact prescription. The input $Z_N S[f]$ in the second scheme tends to $J^\sharp$, which Parts distinguishes from the conserved $J$. No conservation conclusion for $S$ follows.

On the common refinement where Matching 347–366 gives $U\to U_\infty$ and Matrix gives $u_N\to u_\infty$ in the chosen frame, even the reference vector for the original bare current has a limit. Equations (4)–(7) give
$$
 \lim_d\lim_N v_N(S)
 =\frac{2|\kappa_{\rm Pair}|}{B_1(a_0^2)^4\sqrt{a_{\rm trans}}}\,
                  U_\infty^{-1}\pi_\sharp u_\infty \ne 0 .
$$
Here $U_\infty^{-1}$ acts on the stencil index of each component. This limit uses the positive square root for $D_N$ and the fixed phase convention of Matrix. It need not be independent of the refinement. A limit for $v_N(T')/\beta_N$ by the same formula would also require the complex limit of $\beta_N r_\flat$ in Trace (1). Estimate (8) needs only Trace (2).

### Two checks on the interpretation of (8)

* On the **fixed** reflected test of §3 the real part of the two-point evaluation of $\mathfrak B_f(u)$ with its reflected partner equals $V_1(u)^\dagger H^1 V_1(u)$. For the tensor take the sum of these diagonal component tests. It is comparable to $(|A-B/2|+\beta_N|B|)^2$. In particular the $S$ test stays between two positive constants and the $T'$ test has order $\beta_N^2$. These are also connected readings since odd singletons vanish. Disjoint supports remove the coincident counterterms. Rescaling the fixed smooth profile to a unit $C^4$ ball changes only a fixed constant. This is one separated physical test and makes no assertion of divergence for every test. Its two-point growth concerns the rest of the functional, since a subtracted scalar tail controls only the difference in (6) of the tail proof.
* The relative amplification in (8) forces $\operatorname{cond}(P_N)\ge c\beta_N$ by testing two fixed unit directions. The common scalar wave drops out of the condition number. Under the margin assumption of §2, $\|A_s\|\le2-e^{-\delta_s}\le e^{\delta_s}$ and $\|A_s^{-1}\|\le e^{\delta_s}$. Submultiplicativity gives
$$
 \sum_{s<N}\delta_s\ge\tfrac12\log\beta_N-O(1).                     \tag{9}
$$
  This lower bound concerns the relative transport left over after removing a scalar wave. It cannot be deduced from a one-step $O(1/L)$ upper bound, and says nothing by itself about the sign or summability of the individual $z_s$.

The extension uses conditional primary results for one joint subsequence. It neither constructs those physical inputs nor compares independently selected fits. For an arbitrary prescribed direction outside the identified current sector, (2) still supplies the criterion. For coincident products apply each scheme's own multilinear completion before passing to a limit. Matching 368–383 explicitly limits what the singleton comparison licenses for mixed experiments.
