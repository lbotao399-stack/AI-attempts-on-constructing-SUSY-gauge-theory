# What does the Lean target require?

[Target definition](../formal/overlay/Paper/Target.lean#L250-L260) · [Fifteen tests](../formal/overlay/Paper/TargetTests.lean) · [Proof status](STATUS.md) · [Steps in the article](SOURCE-MAP.md)

`Paper.SuperYangMills` is a proposition. Its [receipt](../formal/receipt.json)
checks the definition and the tests. Existence is open.

One smooth cutoff $c$ must work along one sequence of gluino periods
$N_n$, spacings $a_n>0$, inverse couplings $\beta_n$ and field
renormalization matrices $Z_n$,

$$
 a_n\longrightarrow0,\qquad N_n a_n\longrightarrow\infty,\qquad
 \beta_n\longrightarrow\infty .
$$

For every ordered list of fields and every admissible test, the
lattice correlation must converge to the **average** of the Euclidean
correlation over a probability measure on sectors. The Wightman,
interaction and supersymmetry conditions hold **in almost every
sector**. Averaging these conditions would change the statement.

All names below have prefix `Paper.`. The last column opens the
defining line. [The statement audit](../formal/receipt.py#L46-L61)
checks the list against the 60 definitions used by the proposition.

## Lattice

The gauge lattice has $2N$ sites per axis and spacing $a/2$.
The gluino lattice has $N$ per axis and spacing $a$. Spatial directions
have labels $0,1,2$ and time has label $3$.

| Lean | Physics | Source |
|---|---|---|
| `SU2` | Gauge group of unitary two-by-two matrices of determinant one. | [Step01 11](../formal/overlay/Paper/Step01.lean#L11) |
| `pauli` | The Pauli matrices, numbered $0,1,2$ in Lean. | [Step01 13](../formal/overlay/Paper/Step01.lean#L13) |
| `adjoint` | In this basis $(\operatorname{Ad}g)^i{}_j=\frac12\operatorname{tr}(\sigma_i g\sigma_j g^\dagger)$. | [Step01 15](../formal/overlay/Paper/Step01.lean#L15) |
| `Lattice` | Sites of the periodic grid $(\mathbb Z/N\mathbb Z)^4$. | [Step02 13](../formal/overlay/Paper/Step02.lean#L13) |
| `unitStep` | One step $\hat\mu$ in direction $\mu$. | [Step02 15](../formal/overlay/Paper/Step02.lean#L15) |
| `GaugeField` | A group element $U_\mu(x)$ on every positively oriented link. | [Step02 17](../formal/overlay/Paper/Step02.lean#L17) |
| `plaquette` | The ordered product $U_{\mu\nu}(x)$ around the elementary square, starting in direction $\mu$. | [Step02 19](../formal/overlay/Paper/Step02.lean#L19) |
| `fineSite` | A matter site $x$ sits at the fine site $2x+\mathbf 1$, with one added in each coordinate. | [Functional 10](../formal/overlay/Paper/Functional.lean#L10) |
| `fermionLinks` | For $y=2x+\mathbf 1$ the link used by the gluino is $U_\mu(y)U_\mu(y+\hat\mu)$. | [Functional 12](../formal/overlay/Paper/Functional.lean#L12) |
| `haar` | Probability Haar measure on SU(2). | [Haar 34](../formal/overlay/Paper/Haar.lean#L34) |
| `gaugeMeasure` | The product of these measures over all links. | [Haar 40](../formal/overlay/Paper/Haar.lean#L40) |
| `IsCutoff` | A smooth function of the real trace with $c\ge0$, $c(1)>0$ and $c(g)=0$ for $\lVert g-1\rVert>1/1000$. | [Target 31](../formal/overlay/Paper/Target.lean#L31) |
| `wilsonWeight` | One factor $e^{(\beta/2)\operatorname{Re}\operatorname{tr}U_p}c(U_p)$ per unoriented fine plaquette $p$, with $\beta=4/g^2$. | [Target 37](../formal/overlay/Paper/Target.lean#L37) |
| `gamma` | Hermitian Euclidean Dirac matrices $\gamma_\mu$. | [Step02 26](../formal/overlay/Paper/Step02.lean#L26) |
| `gammaFive` | Chirality matrix $\gamma_5=\operatorname{diag}(1,1,-1,-1)$. | [Step02 30](../formal/overlay/Paper/Step02.lean#L30) |
| `chargeConj` | Antisymmetric spin matrix $C$ with positive pairs $(0,1)$ and $(3,2)$. | [Symmetry 10](../formal/overlay/Paper/Symmetry.lean#L10) |
| `Component` | One slot of the gluino, specified by site, spin and adjoint color. | [Step02 32](../formal/overlay/Paper/Step02.lean#L32) |
| `FieldOp` | A matrix on the $12N^4$ gluino components. | [Step02 34](../formal/overlay/Paper/Step02.lean#L34) |
| `onSpin` | Apply a spin matrix at every site and color. | [Step02 36](../formal/overlay/Paper/Step02.lean#L36) |
| `hopping` | Covariant forward shift in the adjoint representation, with a minus sign across the chosen cut. | [Step02 40](../formal/overlay/Paper/Step02.lean#L40) |
| `wilson` | Wilson operator at mass $-1$. | [Step02 45](../formal/overlay/Paper/Step02.lean#L45) |
| `hermitianWilson` | The preceding Wilson matrix multiplied on the left by $\gamma_5$, giving the Hermitian kernel $H$. | [Step02 49](../formal/overlay/Paper/Step02.lean#L49) |
| `overlap` | The massless operator $D=(1+\gamma_5\operatorname{sign}H)/2$. [The gap is for $H$](regulator.md). | [Step02 52](../formal/overlay/Paper/Step02.lean#L52) |
| `Grassmann` | Exterior algebra on the complex vector space of gluino components. | [Target 18](../formal/overlay/Paper/Target.lean#L18) |
| `gluino` | The exterior generator $\lambda$ for one component. | [Target 20](../formal/overlay/Paper/Target.lean#L20) |
| `berezin` | The coefficient of the top monomial in the order fixed by the finite enumeration. | [Target 22](../formal/overlay/Paper/Target.lean#L22) |
| `gaussian` | The finite expansion of $\exp(\lambda^T M\lambda/2)$ for the supplied matrix $M$. | [Target 26](../formal/overlay/Paper/Target.lean#L26) |
| `latticeIntegral` | Integrate the insertion with the Wilson weight and **positive** exponent $\lambda^T CD\lambda/2$. The cut in each direction is at $\lfloor N/2\rfloor$. | [Target 42](../formal/overlay/Paper/Target.lean#L42) |
| `expectation` | Divide the full lattice integral by the full integral of $1$. [Pointwise division fails](flat-modes.md). | [Target 46](../formal/overlay/Paper/Target.lean#L46) |

## Local fields

| Lean | Physics | Source |
|---|---|---|
| `Field` | Two bilinears and the spinor components of the field strength times the gluino. The two field-strength direction labels are ordered. | [Target 51](../formal/overlay/Paper/Target.lean#L51) |
| `Field.fermionic` | The strength times the gluino is odd. The bilinears are even. The matrix $Z_n$ preserves this parity. | [Target 56](../formal/overlay/Paper/Target.lean#L56) |
| `fieldStrength` | At the fine site $y=2x+\mathbf 1$, use $\operatorname{tr}(\sigma_i U_{\rho\sigma}(y))/(2\mathrm i)$ for color coordinate $i$. | [Target 60](../formal/overlay/Paper/Target.lean#L60) |
| `latticeField` | The bilinears are $\lambda^T C(1\pm\gamma_5)\lambda/2-6$. The odd field contracts the color of the plaquette reading with the gluino. [Why subtract six?](sources.md#which-bilinear-is-odd) | [Target 65](../formal/overlay/Paper/Target.lean#L65) |
| `Space` | Four real coordinates with the Euclidean norm. | [Target 71](../formal/overlay/Paper/Target.lean#L71) |
| `position` | Multiply the centered integer representative of each site coordinate by $a$. | [Target 73](../formal/overlay/Paper/Target.lean#L73) |
| `latticeCorrelation` | For $k$ insertions sum over their sites with weight $a^{4k}$ and the joint test function. Apply $Z$ to each field and multiply in the given order. | [Target 75](../formal/overlay/Paper/Target.lean#L75) |
| `timeFactor` | Each time index of a field strength contributes $-\mathrm i$ on continuation to Euclidean time. A bilinear contributes $1$. | [Target 178](../formal/overlay/Paper/Target.lean#L178) |

## Minkowski space and quantum theory

| Lean | Physics | Source |
|---|---|---|
| `metric` | The diagonal entries are $(-1,-1,-1,+1)$ in coordinate order $0,1,2,3$. | [Target 83](../formal/overlay/Paper/Target.lean#L83) |
| `lorentzForm` | For real four-vectors $x,y$, the form is $x^3y^3-x^0y^0-x^1y^1-x^2y^2$. | [Target 85](../formal/overlay/Paper/Target.lean#L85) |
| `sigma` | Three Pauli matrices and $\sigma^3=1$. | [Target 87](../formal/overlay/Paper/Target.lean#L87) |
| `diracGamma` | The Minkowski matrices are $\mathrm i\gamma_i$ for $i=0,1,2$ and $\gamma_3$ for time. | [Target 89](../formal/overlay/Paper/Target.lean#L89) |
| `lorentz` | For $A\in SL(2,\mathbb C)$ the action is $\widehat{\Lambda x}=A\widehat x A^\dagger$, where $\widehat x=x^3 1-x^0\sigma^0-x^1\sigma^1-x^2\sigma^2$. | [Target 91](../formal/overlay/Paper/Target.lean#L91) |
| `spinor` | $A$ acts on the upper pair of components and $(A^\dagger)^{-1}$ on the lower pair. | [Target 94](../formal/overlay/Paper/Target.lean#L94) |
| `covariance` | A bilinear is scalar. The odd field carries two covariant tensor slots and the inverse spinor action in the field transformation. | [Target 97](../formal/overlay/Paper/Target.lean#L97) |
| `conjugation` | Adjoint exchanges the two bilinears. The odd field satisfies the Majorana relation specified by $-C\gamma_3$ with the spin labels reversed. | [Target 102](../formal/overlay/Paper/Target.lean#L102) |
| `QuantumTheory` | Hilbert space, vacuum, common field domain, smeared fields, Poincaré action and analytic continuations. | [Target 110](../formal/overlay/Paper/Target.lean#L110) |
| `QuantumTheory.momentum` | Translation generator $P_\mu=-\mathrm i\,\partial_t U(t\hat\mu,1)$ at $t=0$, with lower index. | [Target 129](../formal/overlay/Paper/Target.lean#L129) |
| `QuantumTheory.word` | The ordered product acts on a vector with the last field acting first. | [Target 132](../formal/overlay/Paper/Target.lean#L132) |
| `tube` | For each earlier and later point, the imaginary part of the earlier minus the later point is strictly in the backward cone. | [Target 135](../formal/overlay/Paper/Target.lean#L135) |
| `shifted` | Point $j$ among $k$ points has time shifted by $-\mathrm i\varepsilon(k-j)$, numbering from zero. | [Target 138](../formal/overlay/Paper/Target.lean#L138) |
| `IsWightman` | A cyclic unit vacuum unique up to scalar multiples, covariance, spectrum, tempered fields, adjoints, graded locality, antisymmetry and the analytic boundary values. | [Target 142](../formal/overlay/Paper/Target.lean#L142) |
| `euclidean` | Time $\tau$ goes to $-\mathrm i\tau$. The three spatial coordinates stay real. | [Target 176](../formal/overlay/Paper/Target.lean#L176) |
| `QuantumTheory.schwinger` | Integrate the continued function at Euclidean points with the product of the time factors and the joint test. | [Target 182](../formal/overlay/Paper/Target.lean#L182) |

## Interaction and supersymmetry

| Lean | Physics | Source |
|---|---|---|
| `QuantumTheory.twoPoint` | The connected correlation of the lower and upper chiral bilinears, in that order. | [Target 188](../formal/overlay/Paper/Target.lean#L188) |
| `Interacting` | This two-point function is nonzero and has no nonzero pure-power scaling limit on all test pairs. A four-point function of odd fields must violate Wick factorization. [Both tests](interaction.md) | [Target 194](../formal/overlay/Paper/Target.lean#L194) |
| `QuantumTheory.supercurrent` | The two spin structures are $\gamma^\rho\gamma^\sigma\gamma^\mu$ and $\gamma^\mu\gamma^\rho\gamma^\sigma$, with coefficients $z$ and $y$ respectively, contracted against the odd field. | [Target 204](../formal/overlay/Paper/Target.lean#L204) |
| `IsChargeSequence` | A real compact time profile of integral one times a compact spatial profile equal to one near zero, dilated by $R+1$. | [Target 208](../formal/overlay/Paper/Target.lean#L208) |
| `Supersymmetry` | Two complex charges and their adjoints, the algebra as quadratic forms, vacuum annihilation, covariance, current conservation, the [charge limit](charges.md) and the bilinear transformation with nonzero coefficient $w$. | [Target 212](../formal/overlay/Paper/Target.lean#L212) |
| `TimeOrdered` | The joint test has compact support strictly inside decreasing Euclidean times. No condition on coincident times follows. | [Target 245](../formal/overlay/Paper/Target.lean#L245) |
| `SuperYangMills` | One common lattice sequence and sector measure satisfying the conditions above for all word lengths. | [Target 250](../formal/overlay/Paper/Target.lean#L250) |
