# The absolute order of the current column in mesh units

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless four-AP selection of
[Pure chiral mass](pure-chiral.md) and the phases and jet
coordinates of [Two scales (1)](two-scales.md). Let $M=a_j^{-1}$,
$\ell=\log M$ and $g=\ell^{-1/2}$ on the growing schedule.
The letter $g$ is just a measure of size, with no choice of a
finite coupling conversion. We prove
\[
                |\alpha_j|\ell\longrightarrow A>0,\qquad
                |\gamma_j|\ell\longrightarrow 2A .                 \tag{1}
\]
Here $\gamma_j$ is the curvature entry in that same convention.
In particular the second cancellation scale admits a two-sided
estimate with no unknown subpower in $M$. We also give an
exact product reading of $\alpha_j/s_j$ to power accuracy in $M$.

## 1. Calibrating the moving mass

Write $S^\pm$ for the fixed physical masses of Pure chiral mass (5)
and $e_\pm$ for the two free jets in the corresponding stencil
units. By its §3, in the fields of [Filtered charge](filtered-charge.md)
we have a **common** positive scale $b_j$ such that
\[
             K_j^{-1}S^\pm=M^{-1} b_j(e_\pm+o(1)).
\]
Any fixed common normalization of the free jets can be included
in $b_j$. The factor $M^{-1}$ is appropriate to the unnormalized
mesh profile. All unit components vanish by the axial character.
Use the fixed-history mass $m=c(S^++S^-)$ of Pure chiral mass (6).
Choose the two disjoint shapes from
[Current descent (1)](current-descent.md), calling their free
pairing on $e_++e_-$ the number $G_0$. It is strictly positive,
as the two cross contractions have the positive parity-even
coefficient and each equal-chirality contraction vanishes away
from the diagonal. In these profiles the physical pairing at
$r=M^{-1}$ is simultaneously
\[
        M^{-2} b_0\ell^{-2}(1+o(1)),\qquad
        M^{-2} b_j^2 c^2 (G_0+o(1)).
\]
The second expression follows from [Thin frame (2)](thin-frame.md)
since the symmetry correction tends to one. Thus
$b_j\ell\to B=\sqrt{b_0/G_0}/c>0$. Only a fixed pair of shapes
was used. The proof takes the two physical limits before
increasing the interior level.
## 2. Conversion on the current

Write $J^{\rm ph}_i=\bar J_{i++}$, and $J_i$ for the mesh jet.
By the multiplicity argument of Two scales §1 and
[Physical brackets (4)](physical-brackets.md),
\[
    K_j^{-1}J^{\rm ph}_i=M^{-1/2} z_j i_j J_i,\qquad
                    |z_j|\to Z_*>0 .
\]
Indeed the norm of the scaled current converges to its free
normalization fixed by the mixed anticommutator, and its projection
to this component of the free current is nonzero. This uses the
conserved doublet, including its trace. It does not fix the
scale by the size of the trace itself.

Put $d_* = 2a\bar r_*\epsilon_{-+}/3$ for the physical coefficient
in Current descent (7), with $\varphi=S^+$. Write $\pi_j,i_j$ for
the free cancellation. The projection of the normalized translation
$M^{-1}K_j^{-1}p_i K_j$ on $e_++o(1)$ tends to $p_i S$ in
free coordinates, taking $e_+=S$ in our jet units. To see that
the limit is nonzero, $p_i S$ is a nonzero invariant polynomial
in the surviving free letters. Acting on the current identity
by the mesh charge of Filtered charge (2) and projecting gives
\[
            z_j\alpha_j p_i S=
                u_j d_* b_j(p_i S+o(1)),\qquad |u_j|=1 .
\]
In particular $A=|d_*|B/Z_*$. There is no inverse small
current column in this computation. The second assertion in (1)
uses the ratio in Two scales (8) in its stated letter units.
Exchanging the two Weyl factors gives the same argument on
the reflected charge.

## 3. How much of the product has to differ from its free limit

Use $x=c_1$, $Z_1=c_1\cdot c_{11}$ and
$R_1=c_1\cdot[c_1,c_1]$ (the $X_v$ of Two scales).
On a fixed cut through $N=6$ take the three product
assignments of Two scales (6) on $J_1,R_1$. Let $P_j$ be the
unvaried product and $P'_j$ the product with the first
assignment raised. Then
\[
     T_j P_j(J_1,R_1)=
            \alpha_j P'_j(p_1 S,R_1)+O(M^{-9/10}).                \tag{2}
\]
This is a relation before passage to cohomology. Its right
side has a nonzero limiting vector after division by
$\alpha_j$. Indeed the limiting product is $(p_1 S)R_1$.
Its term $(c_{11}\cdot c_2)R_1$ is nonzero, while the
other term repeats a component of $x$. For the same reason
$J_1 R_1=0$ in the ordinary algebra. These are the tests in
[First §4](../overlap_adjoint_20261205/reduced_differential_20261228/First.md).

For any fixed coordinate $f$ nonzero on $(p_1 S)R_1$, one has
\[
   \frac{\alpha_j}{s_j}
    =\frac{f((T_j/s_j)P_j(J_1,R_1))}
            {f(P'_j(p_1 S,R_1))}+O(M^{-4/5}),\qquad
   \|P_j(J_1,R_1)\|\ \ge\ c_1'\frac{g^2}{|s_j|}.                  \tag{3}
\]
Use (1), $|\alpha_j|=o(|s_j|)$ and the boundedness in
Two scales (7). The top projection also works, since on
that quotient variation can only come from the top.
Thus even **one** estimate $\|P_j(J_1,R_1)\|\le g^{1-o(1)}$
would give $|s_j|\ge g^{1+o(1)}$. Such an upper bound
on the product does not follow from (3). The relation is
useful because it avoids any lower-bound computation on
a trilinear charge coefficient.
