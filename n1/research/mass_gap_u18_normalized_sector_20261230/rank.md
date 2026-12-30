# Labels on smooth free solutions

Use the [original fields](../lattice_gap_statement_20261229/LatticeGap/Fields.lean) and [free model](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/FreeModel.lean). Weight is twice dimension. The constant word is excluded from both spaces. The gluino and curvature weights are 3 and 4. Each derivative adds 2.

## Lowest word length

[`scaleField`](ScaleJets.lean) multiplies $A$ and every Grassmann coefficient of $\psi$ by the same real $t$. This preserves `Smooth.Free`. On the scaled field the curvature and the derivative on a triplet $v$ are

$$
t(\partial_i A_j-\partial_j A_i+t A_i\times A_j),
\qquad
\partial_i v+t A_i\times v.
$$

Thus a word of length $k$ has a factor $t^k$. What remains is the [ordered polynomial](JetPolynomial.lean) in $t$ evaluated by `stripped`. Its value at zero uses ordinary derivatives of $dA$ and $\psi$ by [`stripped_zero`](LinearRead.lean). If every component below length $k$ is absent and the full polynomial vanishes on all free solutions, [`leading_jet`](LeadingJet.lean) divides out the common $t^k$ at nonzero real $t$ and takes the constant coefficient. This gives zero for the plain reading at length $k$. Higher commutator terms still enter the original evaluation.

## Separation by solutions

In [`momentum`](Polarization.lean) the independent spinors are $u,v$. The four axes in order give

$$
p=\bigl(
\mathrm i(-u_0v_0+u_1v_1),\
u_0v_0+u_1v_1,\
\mathrm i(u_0v_1+u_1v_0),\
u_0v_1-u_1v_0
\bigr).
$$

The two curvatures are the wedges of the two columns obtained by varying $v$, or by varying $u$, through the coordinate basis. The two spinors are $(u_0,u_1,0,0)$ and $(0,0,v_0,v_1)$. The dot products on either plane vanish. The literal `gammaSpin` rows annihilate the corresponding spinors after multiplication by $p$.

For each required derivative order $n$, [`wave`](WavePower.lean) is the finite Taylor polynomial in `plane p x`, the bilinear Euclidean pairing of $p$ with the real point $x$. The [radial primitive](WavePrimitive.lean) divides its homogeneous term of degree $j$ by $j+2$. If $F$ is either constant wedge and $f$ this primitive, the potential of [`Polarized.potential`](RadialWave.lean) has components

$$
A_j(x)=
\left(\sum_{\substack{i\in\{0,1,2,3\}\\\text{Euclidean axes}}}x^i F_{ij}\right) f(x).
$$

Its curl is exactly $F$ times `wave`, with zero divergence. At the origin each listed derivative through order $n$ multiplies the coefficient by the corresponding component of $p$. [Real and imaginary projections](MaxwellWave.lean) are genuine real radial Maxwell solutions. [`WeylWave`](WeylWave.lean) supplies the complex gluino solutions.

For a fixed raw polynomial only finitely many factors occur. [`JetRows`](JetRows.lean) and [`SuperInterpolation`](SuperInterpolation.lean) reconstruct their two spin polynomials from finitely many evaluations. The commuting part uses [central substitution](CentralPolynomial.lean). The odd part uses the exterior-algebra homomorphism in [`SuperValues`](SuperValues.lean), preserving the order of the generators. Hence [`symbol_null` and `first_symbol`](SymbolNull.lean) give zero symbol at the first possible length.

## Covering the invariant space

[`PolarBases`](PolarBases.lean) inverts the six two-form components. For instance, on the two-polynomial pair `axisPair` the difference of the $01$ and $23$ entries multiplied by $\mathrm i/4$ is $(\mu_0\mu_1,0)$. Their sum multiplied by $\mathrm i/4$ is $(0,\bar\mu_0\bar\mu_1)$. The barred variables are independent. Multiplication by any $\mu_i\bar\mu_j$ is a combination of two axis derivatives by [`momentum_inverse`](PolarImage.lean). Removing one variable from each side proves [`kind_monomial`](NameJets.lean) by induction. [`lift_word`](WordLift.lean) preserves the exact weight, length and multiplication order.

[`triple_trace`](ColourVolume.lean) fixes the determinant $+1$ of the adjoint colour action. [`turn_symbol`](ColourAction.lean) uses its transpose on the spinor coefficients. [`average_block`](ColourMean.lean) integrates in the finite-dimensional space at fixed length and bounded weight. [`invariant_lift`](InvariantLift.lean) averages each length, preserving the sum of the symbols of an invariant polynomial.

Finally [`lengths n`](GradedRead.lean) is the product of the symbol images of the invariant raw length spaces for $0\le k\le n$. Choose a linear section on each image. If the sum of the chosen lifts is free-null, `first_symbol` and induction force each successive component to vanish. Thus [`rawLabel_injective` and `low_covered`](FreeRank.lean) give

$$
\begin{aligned}
\dim_{\mathbb C}(\texttt{Low}\,n)
&\le\dim_{\mathbb C}(\texttt{lengths}\,n)\\
&\le\dim_{\mathbb C}(\texttt{Label.dim}\,n)
-\dim_{\mathbb C}(\texttt{freeNull}\cap\texttt{Label.dim}\,n).
\end{aligned}
$$

No sector or interacting input occurs in this inequality.
