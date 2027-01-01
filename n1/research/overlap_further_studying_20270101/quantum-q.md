# A chain representative for the first instanton arrow with all perturbative terms retained

Li Botao (operator), OpenAI Codex, 1 January 2027. This note uses the original adjoint overlap workstream [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) for the application in §4. Sections 1–3 are algebraic. The differential there is a representative of a prescribed first lowering class. Its amplitude and its compatibility with the full physical products require further input.

## 1. Conventions and result

Work on the SU(2) relative jet algebra of [physical.md](../overlap_quantum_supercharge_rigidity_20261229/physical.md), including the unit. Use the trace matrix basis and upper $c$, lower $b$ of [partner.md](partner.md). The letter E means $e_{12}$, F means $e_{21}$, and H means $\operatorname{diag}(1,-1)$. Use ordinary jets. Set
\[
 d=\sum_{j\ge0}h^j q_j,\qquad
 X=X_2+h X_1+h^2 X_0,\qquad
 Y=h M_1+h^2 M_0=hP+d(h A).
\]
Here $q_j$ uses the stored [Quantum-BPS-Ring convention](https://github.com/lbotao399-stack/Quantum-BPS-Ring/tree/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift), $h$ is a formal variable, and $X$ is the C2 triple in the first partner file `C2_complete_exact.json`. For [the product detector](detector.md), the other file `full_hidden_product_exact.pkl` uses $2X$ as its C2 and $C_0/2$ as its C0. The conversion is checked coefficientwise in [the replay](test_quantum_q.py). The pinned source gives $X_2=-\frac14\kappa^{AB} b_A b_B C_0$ with $C_0=2\kappa_{AB} c^A_{10} c^B_{01}$. In these units $q_0P=q_1P=0$ and $dX=0$.

**Proposition.** There is a functional $\lambda=\lambda_0+h\lambda_1$ supported at $(N,r)=(10,5)$, using three monomial coefficients after scalar projection, such that
\[
 \lambda d=0,\qquad \lambda P=1,\qquad \lambda Y=h.
\]
Consequently, for an independent parameter $k$ with the dimensions of the first lowering coefficient, on the entire algebra of invariant words the linear operator
\[
                Q(k)=d+kE,\qquad E(F)=X\lambda(F)                \tag{1}
\]
satisfies $Q(k)^2=0$ identically. It takes $P$ to $kX$, $Y$ to $hkX$, and $X$ to zero. Its change on the perturbative page is exactly one rank-one arrow if $k\ne0$ over the coefficient field. In extended gradings $E$ changes $(N,r)$ by $(-4,-3)$, so it lowers $2n=N-r$ by one. The square-zero result includes all cross terms between the loop and lowering terms. No map on the other possible pairs is inferred from setting them to zero in (1).

For the functional, first take the $(5,5)$ bidegree and five ghosts, then project to the scalar of the dotted rotations. Use the following ordered monomials, with the subscript on an even letter denoting the dual colour, and with unmarked even jets at order zero.
\[
\begin{aligned}
 a&=b_H c^H_{01}c^H_{02}c^H_{10}c^H_{11}c^H_{20},\\
 m&=b_E b_F c^E_{01}c^E_{10}c^F_{01}c^F_{11}c^H_{10},\\
 p&=b_E^2 c^E_{01}c^E_{02}c^E_{10}c^F_{10}c^H_{10}.
\end{aligned}
\]
On this projection the answer is
\[
        \lambda(F)=-\frac{[a]F}{60}
                    +\frac{h}{10}\big([p]F-[m]F\big).            \tag{2}
\]
The projector is $\sum_{j=0}^5 (-1)^j F_-^j F_+^j/(j!(j+1)!)$ on equal weights, with $F_+$ changing index two to one. The highest possible spin is five. The usual raising and lowering coefficients give the identity on scalars and zero on all positive spins. In particular the row is rotation invariant even on a nonscalar input.

## 2. The entire incoming calculation

Only scalar sources at $(N,r)=(10,4)$ enter. The dimensions at even counts $b=0,1,2,3$ are $10,36,9,0$. Larger counts violate $N\ge 2b+r$. The count in [test_quantum_q.py](test_quantum_q.py) convolves the exterior character of positive odd jets with the symmetric character of even jets and takes successive colour and rotation weight differences, as in [above-four.md](above-four.md). At $b=0$ no output is tested. At $b=1$ only the tree contribution to $a$ is tested, and common-axis restriction kills every tree image.

At $b=2$ the nine basis elements are encoded by the strings in the script. Slots 0,1 are even and 2 through 5 are odd. Initial digit 0 uses the seed $\kappa^{-1}(b_0,b_1)\kappa(c_2,c_3)\kappa(c_4,c_5)$. Digit 1 uses $b_0(c_2)b_1(c_3)\kappa(c_4,c_5)$. Use the remaining three pairs of digits as the determinant derivatives of [partner.md](partner.md). Direct rational elimination checks independence. In the displayed code order the rows are
\[
\begin{aligned}
  [a]q_1&=(0,0,0,0,-96,48,96,-48,96),\\
  6([m]-[p])q_0&=(0,0,0,0,96,-48,-96,48,-96).
\end{aligned}
\]
Their sum vanishes. The term $q_2$ has no even output and cannot contribute. This proves $\lambda d=0$ in every degree, including on boundaries with mixed even counts. The first row alone would give a false answer. On the source $P$ formula (2) uses just $[a]P=-60$. The pure ghost correction has zero pairing, giving $\lambda Y=h$.

For the target take twice the coefficient of $b_H^2 c^H_{01} c^H_{10}$ after scalar projection at $(3,3)$. It is one on $X$, annihilates the tree images by Cartan restriction and cannot see any higher image since $N=6,r=1$ allows at most two even letters. Thus $X$ is nonexact. Finally $dE=Ed=0$ by the two cycle equations and $E^2=0$ by support. This proves the proposition, using $d^2=0$ for the perturbative fan family.

The difference between a change of the source and a change of normalization matters. If an independent matching gives $[Q_{\rm lower}Y]=-\xi[X]$ in these precise units, (1) represents that action with $hk=-\xi$. At fixed nonzero $h$ this determines $k$. Over a formal power series ring a regular correction on $P$ demands divisibility by $h$ of this image on $Y$. A negative loop power, a different normalization of $\xi$, or failure of the matching must be addressed if divisibility fails. Merely choosing $k$ does not perform the matching.

## 3. Computing the perturbative part

The inputs are [fans §§1–2](../overlap_bf_quadratic_jets_20261229/fans.md), [the rigidity formula](../overlap_quantum_supercharge_rigidity_20261229/action.md), and the marked-kernel work of [Li, Liu and Chang](https://arxiv.org/abs/2611.24160). The [code](quantum_q.py) evaluates every allowed order, including order zero. With the path and endpoint signs of fans (1), the code's function `fan` uses the bilinear form $\operatorname{tr}(XY)$ and the stored component letters. At an input the inserted matrix is $t_A$ for $b_A$ and $t^A$ for $c^A$. Start at the left output with the opposite rule. Apply the adjoint matrices in path order and pair with the right endpoint by the trace. This is precisely the invariant chain contraction because $\operatorname{tr}([A,D]R)=\operatorname{tr}(A[D,R])$. Sum over all path orders with multiplicities, split the derivatives by the positive integral recursion, and apply the $j$th power of the endpoint wedge. On each active subset there is at most one ghost, moved past the earlier ghosts with its exterior sign. These are all terms because a cubic pure BF vertex has a single even field. For a word with $b$ even letters there are no terms at $j>b$.

The stored normalization used here is $q_j=(-2)^j\operatorname{fan}_j$, including the tree normalization. Equivalently the fan parameter is $-2h$ in this component convention. The correction uses only $j\le2$ on the charge inputs that matter. The test compares those images to the separate Wick engine on the nine source columns, checks both corrected cocycles and reruns 15 active-word comparisons through $j=4$. The arbitrary-order specification uses the fan formula. Finite comparisons alone do not establish arbitrary-order equivalence of independent implementations. This conversion does not assign a physical bare or running coupling.

The command line reads JSON pairs of rational coefficient and word. A letter is a triple of label, first and second jet count. The allowed labels are be12, be21, bh1, ce12, ce21, ch1. The program rejects undifferentiated ghosts and nonsinglets. Each output block gives exponents of $k$ and $h$ and the resulting polynomial. With the optional first arrow disabled it gives just $d$. The associated [target data](x.json) are the three C2 polynomials converted from the pinned archive and checked against it. The two kernel modules needed from the same repository are listed in the replay instructions.

## 4. From the physical filtration to this representative

Assume [physical.md Theorems 7 and 9](../overlap_quantum_supercharge_rigidity_20261229/physical.md) including the analytic comparison at the selected normalization level. Use a fixed nonzero specialization of the perturbative variable compatible with that theorem, and transport the three displayed elements by the chosen grading-preserving linear identifications. Absorb the overall charge scale in the time unit of the differential. Alternatively scale every perturbative differential by the same nonzero number, which leaves its cycles and boundaries unchanged.

At grades $N\le10$ the only possible lowering map on associated graded cohomology is $P\to X$. At these grades (1), with $k$ the physical matrix element in the transported bases, is a filtered chain normal form after the free pairs have been removed. This is stronger than specifying a differential only on cohomology. The same assertion at $N\le16$ requires adding the other two arrows $U\to C_4$ and $V\to Z$ with independent chain representatives. The coefficients are subject to any additional product or condensate identities. The argument is given in [the reduction note](reduction.md).

The placement of the representative is basis dependent. The separated physical comparison does not identify the bare formula $P$ with the full renormalized insertion, nor does it imply that (1) is a derivation of a chosen quantum product. The nonperturbative operators on higher grades, the three physical amplitudes and the common composite prescription remain to be determined.
