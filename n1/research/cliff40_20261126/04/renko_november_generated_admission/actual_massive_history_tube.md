# A positive-bare-mass history bound for the actual generated quadratic and a sparse complex tube

Issue #138 / C15, Wilson–Majorana, PR #274 at `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`. Issue assignee Renko6626. Local mathematical contribution by OpenAI Codex. At any finite number of exact October steps begun from the original bare Wilson–Majorana law at mass $m>0$, the source-free generated quadratic at every real retained gauge field satisfies
$$
 \operatorname{Re} D_{\rm out}(V)\succeq
 \left[(1-L^{-1})/2+(mL)^{-1}\right]^{-1} I .
 \tag{1}
$$
Here $L$ is the product of the executed gauge scale ratios. Intermediate gauge fields are integrated, including all their induced Grassmann interactions. The original conditional scalar body has a zero-free sparse tube over **all** real retained fields, including at $m=0$. The admissible width is set by the final noise strength and the total imaginary deformation. These estimates apply, in particular, to positive masses within the declared bare window. Critical-mass tuning and a dense determining-support bound remain open.

## Inputs and order of integration

* Repository pin `cfdabc5d342474f46eaf425c24367afaa7c2d2e3`, `n1/research/october_recovery_20261125/ROUTE.md` §§0–1 specifies a gauge step of ratio $b_k=3^{j_k}$ with $j_k$ consecutive fermion substeps at that stage's incoming gauge field. The physically rescaled kernel is fixed in `72cd7b4a952082f23555239bfa7ea9eef3b4bca4:n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md` (1), (5), (8)–(10).
* At `dcca26f87e9dd50114da3be53f0aa06591ec14cc:n1/research/cliff40_20261126/01/composed_kernel_and_gap.md`, (1), (4)–(8), (11)–(13) give the one-stage physical matrix contact, oriented prefactor, translation and both source contacts. The path-dependent estimate (16)–(18) there uses one actual underlying field. Across different gauge stages we rederive **only the Gaussian composition** and use Wilson accretivity directly.
* `f01793f6d1f7635210d5a1b0de8629b5596e675c:n1/research/october_route_20261125/w1_body_soul/README.md`, R.0, S.9 and C.1–C.3 give charge reality, oriented Pfaffian positivity under accretivity and exact finite Gaussian convolution. For the physical Ward normalization, clover, thermal shift and oriented measure see `82be13a88f2fc0b8f30fa39f2201da0fc538b63f:n1/research/stage30_20261124/wilson/ward/current_and_ward.md` (1)–(5).
* October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` 36–79, 123–155 and `YM/Branch/Covariant.lean` 56–67 supply the actual tag likelihoods, predictions, noise normalizers and endpoint action. November `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/QCD/Flume/Bow.lean` 19–33, `Garden/Shrine.lean` 13–20 and `Rudder/Grove.lean` 44–58 (last two relative to `proof/YM/QCD/`) require a ranked floor, actual offers and a summable raw path-span price. The estimates below give a recipient quadratic bound and sparse analyticity; none of those donor structures is inferred.

Fix a nonempty finite sequence of steps in the route's calendar, at compatible finite periods with the original antiperiodic thermal gluino. Use the **untruncated raw push** from the bare action, all physical tags, Haar measures and positive kernel parameters. Index the elementary fermion substeps in fine-to-coarse order $i=1,\ldots,n=\sum_k j_k$, $L=3^n$. In the full history integral, temporarily hold every gauge field and tag fixed, leaving the final target $V$ as an argument. A substep within one gauge stage uses its prescribed expanded incoming links. A later gauge stage uses the separate intervening compact gauge variable. The product of original tagged gauge weights stays in the integral. All factors are measurable with finite integrable coefficients on the finite compact history; exterior integrals are finite coefficient extractions. Hence Fubini permits integrating intermediate fermions first. No interpolation among approximating effective actions enters this change of order.

Write $A_i=Q_i/\sqrt3$ for the actual signed-seam, real spin-trivial map on this fixed history. Its centered cell rows are contractions, since each path transport is orthogonal and the squared normalized weights contract by Cauchy–Schwarz on disjoint cells. For $d_{C}\lambda=d\lambda/\mathrm{Pf}(C)$ the single-step kernel has scalar $3^{-6V_i}$, mean $A_i\lambda$ and contact $I/3$, with $V_i$ the number of output sites. With $q_0=I,c_0=0$, set
$$
 q_i=A_iq_{i-1},\qquad c_i=I/3+A_i c_{i-1}A_i^T,\qquad q=q_n,\quad c=c_n .
$$
Indeed the complete left-source transform of a kernel of mean $s$ and contact $c'$ is $\exp(\eta^Ts-\eta^Tc'C^{-1}\eta/2)$. Composing with the next transform substitutes $A_i^T\eta$ and adds its own negative contact. Each $A_i$ intertwines the spin charge, so this gives precisely the displayed recursion. Equality of all transform coefficients determines the entire intermediate Berezin convolution, including its scalar. Thus with $\lambda$ the original field and $\chi$ the **unintegrated** terminal field the kernel at that history is
$$
  \det(c)^{1/2}\exp[-(\chi-q\lambda)^TC_c c^{-1}(\chi-q\lambda)/2].
$$
The scalar is $\mathrm{Pf}(C_c)/\mathrm{Pf}(C_c c^{-1})=\det(c)^{1/2}>0$ on the full spin-color-site space by congruence with $c^{-1/2}$. The recursion and $\|Q_i\|\le1$ give $\|q\|\le L^{-1/2}$ and $I/3\preceq c\preceq(1-L^{-1})I/2$. This argument uses each actual matrix at its own field.

## Signed scalar and quadratic

Put $D=D_W(m;U_0)$ on the original lattice and $M=D+q^T c^{-1}q$. For unitary seam-decorated translations $T_\mu$,
$$
 \operatorname{Re}\langle x,Dx\rangle=m\|x\|^2+\tfrac12\sum_\mu\|(1-T_\mu)x\|^2.
$$
For $m>0$ both $D$ and $M$ are accretive with this mass lower bound. $C_fM$ is skew and $M$ has the original charge reality, since the added matrix is real symmetric and spin-trivial. Along $(1-s)I+sM$ the oriented Pfaffian ratio is real, its square is the nonzero determinant and it starts at $1$. The empty-source scalar multiplier from the two Gaussian integrations is therefore
$$
 f=\det(c)^{1/2}\mathrm{Pf}(C_fM)/\mathrm{Pf}(C_f)>0.
$$
This establishes positivity of the actual oriented ratio. Denote by $D_0(V)$ its integral times the original positive bare gauge density and all tagged gauge kernels. $D_0(V)>0$ for every real $V$: each noise is strictly positive and the likelihoods at every fixed incoming field sum to one. Leave the determinant, the full signed Pfaffian and all gauge normalizers in this measure.

At a fixed history, the normalized retained output is $\exp(-\chi^TC_cG\chi/2)$, where
$$
 G=c^{-1}-c^{-1}qM^{-1}q^Tc^{-1}.
$$
For original linear source rows $F$ and left tags $\eta$, its exponent also contains $+\eta^TFM^{-1}q^Tc^{-1}\chi-\eta^TFM^{-1}C_f^{-1}F^T\eta/2$. Any source polynomial in original or intermediate fields can instead be inserted in the **raw** history integral before the corresponding Berezin integrations. This prescription retains the original nonlinear and commuting source coefficients, their contacts, saturation and any actual terminal dependence. The empty-source scalar used here always sets every physical source and $\chi$ equal to zero.

The exact source-free retained polynomial is the expectation of the displayed exponential under the history weight divided by $D_0(V)$. Its body is one and it has no linear term. Thus the $\chi^2$ coefficient of its negative logarithm has precision $D_{\rm out}(V)=\mathbb E_VG$, even though its higher connected coefficients can be non-Gaussian.

For any complex $\chi$-test vector $y$, put $x=M^{-1}q^Tc^{-1}y$. Then $Dx=q^Tc^{-1}(y-qx)$ and $Gy=c^{-1}(y-qx)$. Splitting $y=(y-qx)+qx$ gives the exact identity
$$
 \operatorname{Re}\langle y,Gy\rangle
 =\|c^{-1/2}(y-qx)\|^2+\operatorname{Re}\langle x,Dx\rangle .
$$
If $s=\|c^{-1/2}(y-qx)\|$, then $\|y\|\le\|c\|^{1/2}s+\|q\|\|x\|$. Cauchy–Schwarz bounds its square by $(\|c\|+\|q\|^2/m)(s^2+m\|x\|^2)$. Averaging this deterministic inequality with the actual positive history law proves (1). It also gives the finite massive norm bound $\|G\|\le3+9/(mL)$ directly from the formula for $G$. The same bound applies to the real average. These constants permit independent fields at every gauge stage and contain no lattice volume.

## A zero-free tube around every real retained field

For a terminal complex fundamental link $Z_b\in SL(2,\mathbb C)$, use its polar decomposition $Z_b=\exp(r_b\,n_b\cdot\sigma)V_b$ with $r_b=\log\|Z_b\|\ge0$, $n_b$ a real unit vector if $r_b>0$, Pauli matrices $\sigma$, and $V_b\in SU(2)$. The polar factors describe the domain and bounds. The holomorphic functions themselves come from the original trace exponential. Let $t=\beta_{\rm last}\,\mathrm{penalty}_{\rm last}$ for the **last gauge** step, and set
$$
 \theta=t\sum_b\sinh r_b,\qquad \ell=t\sum_b(\cosh r_b-1).
$$
Previous tags, including the final prediction $P_b(U,k)$, depend only on real integrated fields. For $V_bP_b^{-1}=a_0 I+i\,a\cdot\sigma$, $a_0,a$ are real and $a_0^2+|a|^2=1$. The final log noise, apart from its unchanged real constants, is $t\sum_b \mathrm{tr}(Z_bP_b^{-1})/2$. Each summand divided by $t$ is $a_0\cosh r_b+i(n_b\cdot a)\sinh r_b$. Its total imaginary part has absolute value at most $\theta$; its real part differs from the real-base exponent by at most $\ell$.

Absorb the real part of the complex noise into the positive empty-source history weight. If $\theta<\pi/2$, the phase of every term lies in $[-\theta,\theta]$. Taking real parts of the integral proves
$$
 |D_0(Z)|\ \ge\ e^{-\ell}\cos(\theta)\, D_0(V)>0,\qquad
 \|\nu_Z\|_{\rm TV}\le\sec\theta .
 \tag{2}
$$
For the second inequality use the *same* real-part tilted measure in the numerator of the total variation and the denominator lower estimate. Compact domination on complex compact subsets and the finite tag sum give holomorphic raw coefficients; the hard branches are evaluated only on real history fields. All original normalized source coefficients therefore glue as quotients of the same raw functions where (2) holds. Explicit terminal source insertions use their own actual holomorphic germ. For a canonically normalized logarithm, extraction in the even exterior algebra is finite; commuting sources give coefficientwise logarithms at the original expansion point. Convergence on a prescribed full commuting-source radius needs its own source estimate.

For $m>0$, $\|D_{\rm out}(Z)\|\le(3+9/(mL))\sec\theta$. If at most $k\ge1$ links leave the compact real form, a common width is $r_b<\operatorname{arsinh}(\theta_0/(tk))$ for $0<\theta_0<\pi/2$. All remaining real links may be arbitrary. In finite volume the full condition $\theta<\pi/2$ is open, also for simultaneous unequal deformations on every link. Equation (2) gives no fixed per-link width for arbitrarily many independent complex link moves. It does not price the native read sets of the normalized coefficients.

At $m=0$, $f$ defined by the Pfaffian polynomial and positive $\det(c)^{1/2}$ is nonnegative by continuity from positive masses. At $U_0=I$ the Hermitian Wilson part on an original thermal period $N_t$ is bounded below by $1-\cos(\pi/N_t)>0$ because of the antiperiodic temporal shift. On an open neighborhood of this bare field it stays positive. Adding $q^Tc^{-1}q\succeq0$ preserves this strict bound there for every intervening history. This neighborhood has positive Haar measure and the original noisy tags have positive total weight for every fixed real $V$. Thus $D_0(V)>0$, and (2) still applies. Sourceful numerators on singular histories are their original Berezin polynomials without division by $f$. The estimates involving $m^{-1}$ are restricted to $m>0$.

For the empty source, integrating $\chi$ at fixed gauge history gives $\mathrm{Pf}(C_fD)/\mathrm{Pf}(C_f)$, since the fermion kernels normalize to one. Integration over the last real $V$, and successively over the intervening gauge fields, then returns the original signed partition. The same Fubini identity holds for insertions depending only on the original bare fields. An insertion involving intermediate or terminal variables remains in its joint history expectation or must be pushed back through the actual kernels with all induced contacts. The lower bound (2) compares conditional bodies to their own real values. No scale-uniform lower bound for the final physical partition or coefficient norm is asserted.

## Actual coarse-cell endpoint rows and columns at positive mass

Group the original fine Hilbert space into its final centered cells. Distinct cells have disjoint fine sites. Each $Q_i$ only uses fields in its own centered cell; composition preserves the unique final parent of each original field. The computation of the *entries* can use earlier gauge fields, without altering which fine field indices they multiply. By induction each $c_i$ is diagonal in sites, since $Q_i$ has disjoint row supports and $c_{i-1}$ is site-block-diagonal. Hence $q$ intertwines final-cell weights, $c^{\pm1}$ commutes with them, and $q^Tc^{-1}q$ stays inside each final fine-cell block.

Let $d$ be maximum-coordinate periodic distance on final sites. With $y$ fixed multiply each fine vector in cell $z$, or coarse vector at $z$, by $W_\alpha(z)=\exp(\alpha d(z,y))$. Write $\alpha=\log(1+m/16)>0$. A nearest-neighbor fine hop changes final parent distance by at most one, including a seam crossing. Each of the eight Wilson hopping terms has norm at most one (unitary transport including its seam sign times a spin projection). Thus
$$
 \|W_\alpha M W_\alpha^{-1}-M\|\le8(e^\alpha-1)=m/2,\qquad
 \|W_\alpha M^{-1}W_\alpha^{-1}\|\le 2/m
$$
by the convergent resolvent series and $\|M^{-1}\|\le1/m$. The similarity transform here is on a finite space. Its final bound contains no norm of the period-dependent weight itself. The conjugated $q$ between fine/coarse spaces equals $q$. In cell-to-cell operator norm this gives, before the gauge integration,
$$
\begin{aligned}
 e^{\alpha d(z,y)}\|G_{zy}\| &\le 3+18/(mL),\\
 e^{\alpha d(z,y)}\|(M^{-1}q^Tc^{-1})_{zy}\| &\le 6/(m\sqrt L),\\
 e^{\alpha d(z,y)}\|(M^{-1}C_f^{-1})_{zy}\| &\le 2/m .
\end{aligned}
\tag{3}
$$
Here $C_f$ is unitary and site-local. Fix either the row or the column and sum the cell-block norms with weight $e^{\alpha d/2}$. Each right-hand side is multiplied by at most $J_\alpha=\sum_{r\ge0}(2r+1)^4 e^{-\alpha r/2}$. The shell census works on each compatible torus. The actual $D_{\rm out}$, original canonical mixed leg and original signed canonical contact in the generated degree-two logarithm are the corresponding same-law expectations, with the original signs and $1/2$ retained in the action. Their row and column bounds thus persist at every real target, and are multiplied by at most $\sec\theta$ on (2).

For general linear original rows $F$, use both weighted row and column norms of their actual anchored cell blocks, including their physical source radii. For rows explicitly depending on a complex terminal field, take the supremum on the claimed terminal tube as well. If their maximum is at most $B_F$ on all histories, the mixed bound is multiplied by $B_F$, and the signed contact bound by $B_F^2$. This follows by triangle inequalities for matrix products, $d(x,z)\le d(x,y)+d(y,z)$, and transposition of the original row. The budget must include full declared supports and actual source multiplicities for a physical row price. Equation (3) itself is in cell-block operator norm. Converting its fine blocks to entrywise source sums can cost the fine-cell dimension $12L^4$ per block axis; a general source dictionary requires its own census. The gauge integration can still make an endpoint coefficient respond to distant target links. (3) supplies no bound on the cost of those determining reads.

## Reproduction scope

The analytic statements above are manual finite-dimensional proofs. A rational arithmetic check of the nonnormal Schur energy identity is reproducible from the repository root with Python and SymPy:

```sh
python3 -I -B - <<'PY'
from sympy import Matrix, Rational as R, eye
count = 0
for m in (R(1,100), R(1,3)):
    for u in (-2, 0, 3):
        D = m*eye(3) + Matrix([[1,u,1],[-u,0,2],[-1,-2,3]])
        q = Matrix([[R(1,9),R(1,6),0],[0,R(1,9),-R(1,7)]])
        c = Matrix([[R(2,5),R(1,30)],[R(1,30),R(2,5)]])
        ci = c.inv()
        M = D + q.T*ci*q
        X = M.inv()*q.T*ci
        G = ci-ci*q*X
        R0 = eye(2)-q*X
        assert (G+G.T)/2 == R0.T*ci*R0 + X.T*(D+D.T)*X/2
        assert M*X == q.T*ci and G == ci*R0
        count += 1
print("exact nonnormal Schur energy checks:", count)
PY
```

The six checks exercise the matrix algebra. The companion `CurvedPlaquetteFrame.lean` contains `massive_schur_slack`, `massive_schur_equality`, `massive_schur_lower` and `massive_contact_history` for the scalar square completion and contact recurrence. The history integral, analytic argument and weighted endpoint estimate above are written proofs.
