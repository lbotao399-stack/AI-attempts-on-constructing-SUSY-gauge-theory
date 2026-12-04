# Exact large-period limit of the six thermal moment matrices

Keep the two marked currents and their common signed vacuum from the [November transfer](three_readings_negative_ward_signal.md). Use the [finite-period moment cone](ward_matrix_moments.md) at $t=N/3$, $n=N-2t\ge2$, $D=n+2$. List its matrices in the order $(S_0,S_1,S_2;S_D,S_{D-1},S_{D-2})$. Work on its closed section $\operatorname{tr}(S_0+S_D)=1$. Homogeneity supplies the factor $\operatorname{tr}(S_0+S_D)$ for other endpoint traces. Distances use the largest absolute real ordered entry.

Compare this section with the triples of moments of orders $0,1,2$ of **two independent positive matrix measures on $[0,1]$**, with the same total endpoint trace. The directed distance is the supremum over the first set of the distance to the second. Let $r\in(0,1)$ solve $n-(n+2)r^2-2r^{n+2}=0$. The two directed distances are
$$
\begin{aligned}
 \text{finite period to independent measures}
   &=\frac{r^n}{n+2},\\
 \text{independent measures to finite period}
   &=1-\frac{n}{n+2}\left(\frac{2}{n}\right)^{2/(n+2)}.
\end{aligned}
$$
The second is the Hausdorff distance, since the first is at most $1/(n+2)$ and the second is at least $2/(n+2)$. Both tend to zero. In particular, the Hausdorff distance is bounded above by $[2+2\log(n/2)]/(n+2)$ by $1-e^{-v}\le v$ for $v\ge0$.

For either limiting triple, temporarily write its entries as $S_0,S_1,S_2$ in the indicated order. The limit has the finite matrix test
$$
 \begin{pmatrix}S_0&S_1\\S_1&S_2\end{pmatrix}\succeq0,\qquad S_1-S_2\succeq0
$$
on each spin. The [positive-contraction dilation](../ward_mass/WARD_HEAVY_FOLDED_MIDPOINT_CONE.md) proves sufficiency, also when $S_0$ is singular.

## From the common thermal measure

Each unit atom is a positive rank-one matrix of trace one times the scalar entries
$$
 \frac{(1,q,q^2; q^{n+2},q^{n+1},q^n)}{1+q^{n+2}}.
$$
The endpoints $q=0,\infty$ are taken by continuity. The closed section is their convex hull. The comparison section is the convex hull of the atoms $(1,x,x^2;0,0,0)$ and their spin exchanges, $0\le x\le1$, with the same matrix directions. A trace-one positive matrix has every entry of magnitude at most one. A uniform entrywise approximation on atoms therefore extends to both matrix hulls.

For $0\le q\le1$ the reverse triple increases. Its first and last entries differ by
$$
 \frac{q^n(1-q^2)}{1+q^{n+2}}.
$$
Put the reverse mass at $x=1$ with weight equal to the mean of these two entries. Subtract half their difference from the forward weight at $x=q$. The latter stays nonnegative because $q^n(1-q^2)\le1$. The endpoint trace is preserved. Every entry changes by at most half the displayed difference. For $q>1$ exchange the two spins and use $1/q$. Conversely, in every independent model the last reverse electric diagonal is at most its first. On the pure electric atom the two extremes thus require an error of at least half their difference.

The derivative of the displayed difference has the sign of $n-(n+2)q^2-2q^{n+2}$ on $(0,1)$, so its maximum is at $r$. At that root $(n+2)(1-r^2)=2(1+r^{n+2})$. This proves the first distance. Before taking entrywise errors the same scalar calculation gives the sharp physical inequalities in positive semidefinite order
$$
 S_2-S_0\preceq\frac{2r^n}{n+2}(S_0+S_D),\qquad
 S_n-S_D\preceq\frac{2r^n}{n+2}(S_0+S_D).
$$
Each scalar inequality holds at the common atom before integration. These bounds therefore apply to the interacting thermal matrices whenever the original marked transfer representation holds.

## From the independent measures

Put $u=(2/n)^{1/(n+2)}\le1$. The function $q^2/(1+q^{n+2})$ increases up to $u$ and decreases thereafter, since its derivative has the sign of $2-nq^{n+2}$. Its maximum is $nu^2/(n+2)$. Every finite-period electric entry of $S_2$ is at most this number. The independent pure electric forward atom at $x=1$ has that entry equal to one. This proves the second lower bound.

For a forward atom at $x$, take the thermal atom in the same matrix direction at $q=\min(x,u)$. If $x\le u$, the forward errors are bounded by $u^{n+2}/(1+u^{n+2})=2/(n+2)$. If $x\ge u$, the largest forward error is bounded by $1-u^2/(1+u^{n+2})$. The largest reverse entry is $q^n/(1+q^{n+2})$, increasing for $0\le q\le1$. At $u$ it is at most the same upper bound because
$$
 1+u^{n+2}-u^2-u^n=(1-u^2)(1-u^n)\ge0.
$$
Spin exchange treats every reverse atom. This attains the second upper bound and proves the formula.

Writing $q=ux$ in the forward maximum reduces its inequality to $2x^{n+2}-(n+2)x^2+n\ge0$. Writing $q=rx$ at the reverse maximum gives $nx^{n+2}-(n+2)x^n+2\ge0$. [Lean proofs of the two inequalities and their applications at the stationary nodes](WardMomentExtrema.lean) replayed with Lean 4.19.0 and [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). All four declarations use only the standard axioms printed by Lean. The convex-hull and sharp-distance arguments are the analytic proofs above.

## Error at the physical time-derivative scale

The root equation gives $r^2=n/(n+2+2r^n)$ and hence
$$
 \log(r^n)=-\frac n2\log\!\left(1+\frac{2(1+r^n)}n\right),\qquad
 0\le\log(r^n)+1+r^n\le\frac{(1+r^n)^2}{n}\le\frac4n .
$$
Here $x-x^2/2\le\log(1+x)\le x$ for $x\ge0$. Let $c$ be the unique positive solution of $\log c+1+c=0$. The derivative of $\log x+1+x$ is at least two on $(0,1]$, so $0\le r^n-c\le2/n$. Multiplying the first distance by $n$ therefore gives the nonzero limit $c$.

For the second distance put $v=2\log(n/2)/(n+2)$. Multiplication by $n$ gives exactly
$$
 \frac{2n}{n+2}+\frac{n^2}{n+2}(1-e^{-v}).
$$
Since $0\le v-1+e^{-v}\le v^2/2$ and $n v^2\to0$, subtracting $2\log n$ gives the limit $2-2\log 2$. Thus multiplying the second distance by $n/\log n$ gives limit two. At $N=3n$ the corresponding limits with factors $N$ and $N/\log N$ are $3c$ and $6$. An error vanishing on these six entries can survive at the physical derivative scale. The [fixed-center derivative test](ward_centered_matrix_slopes.md) retains their common measure at every cutoff.

Human operator Li Botao. OpenAI Codex derivation and separate internal mathematical review by the transfer reviewer. The interacting numerator on the common mass and coupling trajectory remains open.
