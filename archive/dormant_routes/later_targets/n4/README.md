# Four-dimensional twisted supersymmetric Yang–Mills

Claude's deformation gives absolutely convergent unnormalized integrals and an exact scalar Ward identity at finite cutoff. The periodic partition function vanishes for every positive deformation parameter. A constant shift of the gauge fermion proves the cancellation, including for every polynomial closed under the scalar supercharge. [Regulator](exact_q_regulator.md) · [Partition function](partition_function.md)

Use the undeformed Marcus-twisted $A_4^*$ action with finite-spacing gauge group $U(N)$. Its interacting continuum target is the $SU(N)$ sector. The trace part belongs to the finite-spacing construction. At the two ends of a link the gauge transformations are independent, so taking the traceless part of each link does not commute with lattice gauge transformations. [Catterall et al., §§II–III](https://arxiv.org/html/1405.0644#S2)

## Oriented fields

The five step labels $i=1,\ldots,5$ are external lattice directions. In integer site coordinates the first four steps $e_i$ are the unit displacements and $e_5=(-1,-1,-1,-1)$, giving $e_1+e_2+e_3+e_4+e_5=0$. A matrix on a path from $x$ to $y$ transforms by left multiplication with the gauge transformation at $x$ and right multiplication with its inverse at $y$.

The complex link $\mathcal U_i(n)$ and its fermion $\psi_i(n)$ run from $n$ to $n+e_i$. The independent barred link $\overline{\mathcal U}_i(n)$ runs backwards. The antisymmetric fermion $\chi_{ij}(n)$ runs from $n+e_i+e_j$ to $n$. The fermion $\eta$ and the auxiliary boson $d$ live at sites. The odd scalar supercharge $\mathcal Q$ acts by

$$
\mathcal Q\mathcal U_i=\psi_i,\qquad \mathcal Q\psi_i=0,\qquad
\mathcal Q\overline{\mathcal U}_i=0,\qquad
\mathcal Q\eta=d,\qquad \mathcal Qd=0,
$$

$$
\mathcal Q\chi_{ij}(n)=-\overline{\mathcal F}_{ij}(n)
=\overline{\mathcal U}_j(n+e_i)\overline{\mathcal U}_i(n)
-\overline{\mathcal U}_i(n+e_j)\overline{\mathcal U}_j(n).
$$

The last expression defines the barred field strength. Each term contains only barred links, so $\mathcal Q^2\chi_{ij}=0$. Directly applying the other transformations gives $\mathcal Q^2=0$ off shell on all $5+5+5+10+1+1=27$ field types and orientations. [Catterall–Giedt, Eq. (3)](https://arxiv.org/html/1408.7067#S1)

## The backward derivative and the closed action

For a backward two-form $f_{ij}$ with the orientation of $\chi_{ij}$, the covariant difference in a third direction $k$ is

$$
\overline{\mathcal D}^{(-)}_k f_{ij}(n+e_k)
=f_{ij}(n+e_k)\overline{\mathcal U}_k(n)
-\overline{\mathcal U}_k(n+e_i+e_j)f_{ij}(n).
$$

Both paths start at $n+e_i+e_j+e_k$ and end at $n$. Equation (3.14) of Catterall and Eq. (2) of Catterall–Giedt give these link positions. The two-form line following the one-form differences in arXiv:1405.0644v2 interchanges the barred-link base sites. Its first product ends the two-form at $n+e_k$ but starts the next link at $n+e_i+e_j+e_k$. The formula above joins both factors at $n+e_k$. [Catterall, Eq. (3.14)](https://arxiv.org/abs/0712.2532) · [Catterall–Giedt, Eq. (2)](https://arxiv.org/html/1408.7067#S1) · [Printed two-form line](https://arxiv.org/html/1405.0644#S2.SS1)

For each distinct direction triple the lattice Bianchi identity is

$$
\overline{\mathcal D}^{(-)}_k\overline{\mathcal F}_{ij}(n+e_k)
+\overline{\mathcal D}^{(-)}_i\overline{\mathcal F}_{jk}(n+e_i)
+\overline{\mathcal D}^{(-)}_j\overline{\mathcal F}_{ki}(n+e_j)=0 .
$$

For example, the ordered word $\overline{\mathcal U}_i(n+e_j+e_k)\overline{\mathcal U}_j(n+e_k)\overline{\mathcal U}_k(n)$ enters the first term with coefficient $+1$ and the second with $-1$. Permuting the directions gives all six words. This proves the identity for arbitrary noncommuting link matrices.

The undeformed action consists of a $\mathcal Q$-exact term and the term $S_{\mathrm{cl}}$ in Eq. (12) of the 2014 action. For $S_{\mathrm{cl}}$ the check expands both products in the covariant difference for every permutation of the five directions. Each trace closes by the relation among the five steps. Varying either fermion with its graded sign gives $120\cdot2\cdot2\cdot2=960$ terms. Every resulting word has one fermion. Cyclically rotating it past bosonic links and translating its base site preserve the periodic trace sum. All coefficients cancel with integer arithmetic. This verifies $\mathcal Q S_{\mathrm{cl}}=0$ for arbitrary periodic sizes and $N$ at the level of the action. [Action, §§II.1–II.2](https://arxiv.org/html/1405.0644#S2.SS1) · [Exact replay](ward.py)

## Soft scalar potential

In Eq. (17) of the 2014 action, $\mu$ is the dimensionless deformation parameter and $\lambda_{\mathrm{lat}}$ is the lattice ’t Hooft coupling. Applying the same transformations yields its explicit contribution to the Ward identity,

$$
\mathcal Q S_{\mathrm{soft}}=
\frac{\mu^2}{\lambda_{\mathrm{lat}}}
\sum_{\substack{n\ \text{periodic lattice sites}\\i=1,\ldots,5\ \text{link directions}}}
\left(\frac1N\operatorname{Tr}[\overline{\mathcal U}_i(n)\mathcal U_i(n)]-1\right)
\operatorname{Tr}[\overline{\mathcal U}_i(n)\psi_i(n)] .
$$

It vanishes identically at $\mu=0$. A quantum Ward expectation also requires a prescription for the noncompact scalar flat directions and fermion zero modes. [Catterall et al., Eq. (17)](https://arxiv.org/html/1405.0644#S2.SS1)
