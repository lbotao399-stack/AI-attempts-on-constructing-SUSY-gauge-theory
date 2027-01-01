# Reconstructing the reduced differential from separated current insertions

Use the fixed adjoint overlap selection, four antiperiodic spin axes, trivial center background, full saturations, original denominator, zero vacuum energy, and all field and limit assumptions of [First §1](../overlap_adjoint_20261205/reduced_differential_20261228/First.md) and [Symmetry, Theorems 1–3](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md). Use their reflected charge $q=Q_-$ and work on the quotient by vanishing separated tests. The argument is at fixed finite filtration, with the continuum limit at fixed period followed by the selected period limit. A flat-space flux identity is never imposed on a finite antiperiodic lattice.

The input to the calculation below is a table of ordinary and current-inserted Schwinger functions, including its field dictionary. The result is a finite rational expression for **all** reduced matrix elements on a cut, with their subtractions. This avoids a separate matching prescription at a collision in the calculation of the differential on separated fields. Identifying a prescribed composite or multiplying fields on a diagonal still requires that prescription.

## 1. Ordinary and flux matrices

Use the finite cut $\beta=w+n\le 3L/2$, which is closed under $q$ and finite by First §2. Choose an adapted basis of centered fields $O_i$, with the unit adjoined. Include the actual normalized field maps if using an interior level. For each row choose a smooth test $g_a$ and a separated word $W_a$ outside its support, allowing linear combinations. Write $f_a=1$ near the support of $g_a$ with support disjoint from $W_a$. The ordering in the following formulas fixes the odd sign. Define
\[
 B_{ai}=\omega(O_i(g_a)W_a),\qquad
 J_{ai}=\sum_\mu\omega(\mathcal J_{\mu,-}(\partial_\mu f_a)O_i(g_a)W_a).
\]
Use the unit convention $1(g)=\int g$. The row with $W_a=1$ is permitted. If the fields are represented in different spin components, take the corresponding linear combinations of entries of these matrices. Symmetry (1)–(2) and the vacuum identity give
\[
                     J=BQ .                                      \tag{1}
\]
The current is the normalized physical current and the coefficients of $q O_i$ are the columns of $Q$. There is no identity contribution on the centered space in the zero-energy vacuum. The unit column of $J$ is zero. At an interior level include the overall phase and $M^{-1/2}$ of First §2 in $J$ when computing that normalized charge.

The row functionals span the dual by the definition of the quotient, since linear annihilation of every such test means the field is null. A finite nonsingular square choice of $B$ therefore exists. One can choose it from a countable dense test set on separated supports by continuity and nonvanishing of the determinant. Equation (1) gives $Q=B^{-1}J$. This extraction works for every fixed cut. Under changing rows the answer is the same. Enlarging the cut gives the same map on the old fields by uniqueness. No reflection-positive norm pairing on composite fields or choice of a dual field is required.

At the selected cutoff and period approximants evaluate the **same** two matrices with the same representatives. Fix a nonsingular limiting square minor before inversion. If the two errors in operator norm are bounded by $\epsilon_B,\epsilon_J$, then for $\|B^{-1}\|\epsilon_B<1$ the error in the reconstructed map is bounded by
\[
    \frac{\|B^{-1}\|}{1-\|B^{-1}\|\epsilon_B}
                 \big(\epsilon_J+\epsilon_B\|Q\|\big).
\]
This follows by multiplying the difference by the approximating ordinary matrix. Thus entrywise convergence suffices at a fixed cut and normalization level. This assertion supplies no uniform estimate on $\|B^{-1}\|$ as either grows.

## 2. Exact cancellation and the sign of the second correction

In the following use $D$ for the diagonal part of $Q$ in the filtration. Choose the graded splitting of each finite diagonal complex as
\[
                   C\oplus B_0\oplus H,\qquad
             B_0=DC,\quad D:C\overset{\sim}{\longrightarrow}B_0 ,
\]
where $H$ represents its cohomology. Here $B_0$ is a space, unrelated to the ordinary matrix $B$. Use the basis $DC$ for $B_0$ so that $D_{B_0 C}=1$. Choose complements in the given weight, charge and opposite rotation types. They may be computed from (1) by independent columns and nullspaces. The following argument works on the full fields or, after the free cancellation of First, on the remaining jet complex.

Put $A=Q_{B_0 C}$. This is triangular with unit diagonal blocks. Replace the basis $DC$ by $QC$. The span of $C,QC$ is a direct sum of pairs by $Q^2=0$. The quotient by these pairs is represented in the $H$ coordinates with the exact differential
\[
          K=Q_{HH}-Q_{HC} A^{-1} Q_{B_0H}.                       \tag{2}
\]
Indeed the projection of a vector $v$ is $v_H-Q_{HC}A^{-1}v_{B_0}$. The section $i(x)=x-C A^{-1}Q_{B_0H}x$, with $C$ denoting the basis inclusion here, is a chain section. The $B_0$ component of $Qi(x)$ is zero, and a vector with zero $B_0$ component whose image has zero $B_0$ component lies in $i(H)$. Thus $Qi=iK$, $K^2=0$. The section and the replacement of the pair basis change the identity only in strictly lower filtration. This proves a filtered chain isomorphism, including the contractible pairs.

After cancelling the free pairs, the selection rule of [physical.md (4)](../overlap_quantum_supercharge_rigidity_20261229/physical.md) permits only drops $(\Delta N,\Delta r)=(-4s,1-4s)$. Denote by $V_s$ the part at drop $4s>0$, so $Q=D+\sum V_s$. Writing $B_0$ as $b'$ in block subscripts,
\[
\begin{aligned}
 K_1&=(V_1)_{HH},\\
 K_2&=(V_2)_{HH}-(V_1)_{HC}(V_1)_{b'H},\\
 K_m&=(V_m)_{HH}+
  \sum_{p=2}^m (-1)^{p-1}
  \sum_{s_1+\cdots+s_p=m,\ s_i>0}
  (V_{s_1})_{HC}
  (V_{s_2})_{b'C}\cdots (V_{s_{p-1}})_{b'C}(V_{s_p})_{b'H}.
\end{aligned}
\]
All sums terminate on each fixed input. In particular a single flux entry read before cancellation is generally insufficient at the second drop. The label $s$ here is a grade drop. Its identification with an integral over a literal charge-$s$ topological sector is separate.

For one entry $K_{yx}$ a convenient version of (2) uses the determinant with upper left block $A$, last column $(Q_{B_0 x},Q_{yx})^t$ and bottom row $(Q_{yC},Q_{yx})$. Divide by $\det A$. The signs follow by eliminating the last column. Each entry of this smaller determinant is itself obtained from (1) or its basis transforms. This yields an expression in separated observables in a prescribed set of complements.

## 3. Normal form through $N=16$

Here use [physical.md Theorem 7 and Corollary 8](../overlap_quantum_supercharge_rigidity_20261229/physical.md). First make the free cancellation, then conjugate each remaining diagonal by the linear comparison to the perturbative complex at the common nonzero loop parameter. The choices are allowed to depend on the cut. Choose the representatives in the diagonal complex and transfer them by this same conjugation. In particular use the $P,X$ of [the charge note](quantum-q.md) in the stored convention, with the corresponding loop and overall charge scales. The functional $\lambda$ fixes the projection to $P$. Choose $C$ in its kernel in that block by subtracting multiples of $P$ from its generators. This does not change $DC$. Choose the target projection in the same manner with the functional of §2 there.

For the cohomology support through this cut, (2) can only have three entries
\[
        P\mapsto kX,\qquad U\mapsto a C_4,\qquad V\mapsto b Z .
\]
To check completeness, include the unit and the nine lines of the table in physical.md §3. A source with $r=2$ has no possible image. From $r=4$ a first image would need $r=1$. From $r=5$ only $s=1$ is possible. From $r=7$ one must also check $s=2$, whose target would be $(8,0)$ and is absent. Thus there are no further terms on $H$ in this cut. Each entry is independent of the choice of lower triangular lifts fixing the graded cohomology basis, since it is at the first drop. Rescaling that basis changes the corresponding coefficient in the usual way.

Transport back by the diagonal splitting only, retaining the new lower triangular coordinates of §2. This gives $D+kX\lambda+a C_4\lambda_U+b Z\lambda_V$ on the jets, with the unit and diagonal pair blocks understood. The other two functionals are any coordinate projections annihilating diagonal boundaries and the chosen complements. At $L=10$ the first summand and the $k$ term already give the complete reduced normal form. The actual values still require (1) and (2) or an equivalent physical evaluation. The argument does not assert that the lower triangular change preserves the marked product, translations, the elementary jets, or contact subtractions. Transform those data along with the charge if they are used.

## 4. What is required at higher cuts

Equation (2) works without an a priori fan identification of the diagonal. On larger cuts one still needs the actual ordinary and flux data, the diagonal cohomology and a comparison if a particular perturbative basis is requested. A comparison available separately on each finite cut does not by itself give one compatible conjugation on their union. The underlying operator in (1) is compatible before choosing these conjugations. The regression in [the matrix test](test_reduction.py) checks a nonzero second drop generated by cancellation, the sign in (2), the nilpotence and the invariance under a change of separating rows. It is a finite algebra test.
