# A one-$b$ representative with zero tree and triangle variations separately

Use the rational polynomial and loop conventions of [Quantum-BPS-Ring §§9–13](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md). Write $Q_{\rm pert}=\sum_{j\ge0}\hbar^j Q_j$. The specified secondary representative at $(N,r)=(10,5)$ is
\[
              Y=\hbar M_1+\hbar^2 M_0 .
\]
The suffix counts even letters. A direct computation on the second term alone would require the [second background response](normal.md) of five pure ghost jets.

**Proposition.** There is an invariant polynomial $A$ with one $b$ and four ghosts, of bidegree $(5,5)$, such that
\[
 Q_1 A=M_0,\quad
 P=M_1-Q_0 A,\quad Q_0P=Q_1P=0,\qquad
 Y-Q_{\rm pert}(\hbar A)=\hbar P.                         \tag{1}
\]
The maximum number of derivatives on $b$ in $A$ and $P$ is one. In particular the change is regular over the power series ring. No division of the cohomology class by a loop parameter is involved.

## 1. A right inverse for the triangle on the entire pure sector

The result follows from a stronger surjectivity statement. Use the source matrix basis $E,H,F$ with $[H,E]=2E$, $[H,F]=-2F$, $[E,F]=H$, $\operatorname{tr}(EF)=1$, $\operatorname{tr}(H^2)=2$. Start with the five ordered slots
\[
 b_0([c_1,c_2])\,\operatorname{tr}(c_3c_4).
\]
The subscripts label independent slots. In the bracket take the structure constants on the two ghost slots with coefficients in the displayed order. For a digit pair $ij$ apply
$\partial_{1,i}\partial_{2,j}-\partial_{2,i}\partial_{1,j}$.
Read an eight-digit string as four pairs and set the positions equal after differentiation. Write $G_e$ for the result. Every odd slot occurs, so there is no undifferentiated ghost. Slot zero occurs at most once. These contractions are colour and opposite-spin scalars.

For the 22 strings in [partner.json](partner.json), the columns $Q_1G_e$ are independent over the rationals. All have five positive ghost jets, no even letter and bidegree $(5,5)$. The dimension of the full scalar space here is 22. For example, form
\[
 \prod_{1\le i+j\le10,\ i,j\ge0}\ \prod_{z=-1}^{1}
             (1+t x^i y^j u^z).
\]
At degree five in $t$ take colour weight zero minus one and then bidegree $(5,5)$ minus $(6,4)$. This is the exterior character calculation in [upper.py](upper.py). It gives the dimension before taking any tree quotient. Hence the 22 graphs give an inverse on the pure scalar target by expansion in these columns.

[partner.py](partner.py) constructs the graph polynomials, checks both rotations and absence of zero jets in the charge, recomputes the triangle using the pinned polynomial engine, and checks rank by rational elimination. With $a_e$ the signed rational numbers in the file, take $A=\sum_e a_eG_e$. The program checks $Q_1 A=M_0$ as equality of all monomial coefficients. The input checks give $Q_0M_1=0$ and $Q_1M_1=-Q_0M_0$, with 651 nonzero terms in each of the latter two variations. Since the triangle anticommutes with the tree differential, (1) follows. All higher fans need at least two $b$ letters. The program also tests the two variations of $P$ directly. The primitive $A$ has 1384 terms and $P$ has 851.

In increasing lexicographic order of the odd jet indices the coefficient of
\[
            b_H c^H_{01} c^H_{02} c^H_{10} c^H_{11} c^H_{20}
\]
is $-60$ in both $M_1$ and $P$. Here $b_H$ is the undifferentiated dual Cartan component. Every tree image restricts to zero on this axis. Thus $P$ has a nonzero tree class, with its normalization unchanged. The simultaneous vanishing in (1) is stronger than vanishing modulo tree images.

### A derivative on the even letter is necessary

Within one-$b$ scalar representatives of this bidegree the derivative bound is optimal for simultaneous closure. To see this, put no derivative on $b$ and take all five ghost jets positive. The multiplicity of colour singlets at residual bidegrees $(4,4)$ and $(5,3)$ is respectively 73 and 61, by the same exterior character multiplied by $u^{-1}+1+u$ for $b$. The scalar dimension is therefore 12.

Use six slots with the seed
\[
             b_0(c_1)\operatorname{tr}(c_2c_3)
                             \operatorname{tr}(c_4c_5).
\]
Apply the four edge contractions as before, using the twelve strings in the function `minimal` of [partner.py](partner.py). The sum of the two variations on these columns has rank twelve over the rationals. Their target even counts differ, so this is the rank of the joint map $(Q_0,Q_1)$. Consequently its kernel on this entire space is zero. The proof applies before dividing out any total derivatives, as required for a local field.

## 2. What changes in the smooth normal calculation

Consider smooth covariant jets with the [symmetrization of the physical source](normal.md). Use the elementary rules
\[
       Q_{\rm sm} A_i^{\rm conn}=c_i,\qquad
       Q_{\rm sm}c_i=0,\qquad Q_{\rm sm} b=0
\]
up to a common gauge variation. The last rule requires the BV completion of the elementary $b$ slot. These rules specify the smooth calculation. They exclude anomalous coincident variations and are not assumed to describe the action on renormalized composites.

A varied connection jet then inserts a ghost jet. For a ghost of total jet degree $N$ the coefficient of a split of degree $k$ is $(N-k)/N$ times the two binomials as in [normal.md](normal.md). Since the bracket on the odd coefficients is symmetric, averaging the two complementary splits replaces the fraction by $1/2$. The dual even jet has the full binomial coefficient. Thus the smooth variation on the invariant polynomial is the tree differential. The script independently substitutes these jets into the full connection tensor, including the exterior reordering signs, and checks this equality on $M_1,M_0,P$. In particular
\[
             Q_{\rm sm}P=0
\]
pointwise, on every such smooth background. The normal connection $Q_{\rm sm}A^{\rm conn}-Q_L A^{\rm conn}$ need not give zero on its own.

Let $\Phi_{\rm sm}$ evaluate on a smooth family and define the normal variation by the difference from the collective derivative, including all elementary slots. Then
\[
       (\Phi_{\rm sm} Q_{\rm sm}-Q_L\Phi_{\rm sm})P
                          =-Q_L\Phi_{\rm sm}(P).              \tag{2}
\]
For an even weight $W$, collective density $d\mu$ and regulated cycle $\Gamma$ the integrated right hand side with weight $W$ equals
\[
 -\operatorname{Flux}_{\partial\Gamma}(W\Phi_{\rm sm}(P))
 +\int_\Gamma d\mu\,
    \big(Q_L W+(\operatorname{div}_{\mu}Q_L) W\big)\Phi_{\rm sm}(P),
\]
with divergence defined by the outward-flux formula for $Q_L$ on an insertion. Any external potential derivatives in $Q_L$ must be retained too, either in that integration by parts or as explicit derivatives if those variables are fixed. With fixed external parameters the displayed formula uses the part of the vector field tangent to the integrated variables. All size and spatial faces enter. This identity removes the separate pure-ghost second response for the new source. It does not set the integral of the normal connection alone to zero or discard derivatives of the remaining fields.

## 3. Which comparison is needed

On perturbative cohomology (1) is an equality in the original normalization. For a filtered differential with this perturbative page, a change by $Q_{\rm pert}(\hbar A)$ leaves the first lowering class unchanged. Indeed writing $D_1$ for the first lower component, $D_1Q_{\rm pert}=-Q_{\rm pert}D_1$ converts the change to a boundary. This argument holds after any specified chain identification of that page. It does not identify the naive smooth polynomial with a normalized physical insertion.

A physical evaluation using (2) must supply the renormalized lift of $\hbar P$, including its composite variation. If an exact charge acts on a matched primitive, replacing the insertion by the original minus that exact variation preserves its image by square zero. Replacing just the polynomial without the induced lower terms need not preserve an unprojected contact coefficient. The comparison of the two source prescriptions, the action and measure response, and the common subtraction defining $\nu_{\rm prod}-\nu_Q$ remain physical inputs. In particular (1) and (2) do not imply that this invariant vanishes.
