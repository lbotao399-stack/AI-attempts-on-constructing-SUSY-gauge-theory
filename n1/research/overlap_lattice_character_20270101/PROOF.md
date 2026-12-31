# From one charge sector to a common lattice character

Write $Q$ for `lQuarter`. All separated words have fixed finite length. For a fixed selection $s$, a difference $d$ is negligible if for each $\epsilon>0$, eventually in $i$ and then eventually in $N$,
$\lvert d(s.p(i),s.c(N))\rvert<\epsilon$. Thus at fixed sufficiently large period index the cutoff threshold may depend on that index. None of the arguments exchange the two limits.

## The finite rule and the exceptional phase

The [free algebra map](LatticeCharacter/Raw.lean) multiplies a gluino by $i$ in slots 0 and 1 and by $-i$ in slots 2 and 3. Curvature is fixed. Covariant derivatives commute with a fixed spin scalar. Consequently evaluation after the map equals evaluation on another admissible smooth field, with each gluino component scaled by its phase. This preserves the intersection of the evaluation kernels. The map commutes with constant colour rotations, fixes the weight filtration and satisfies $Q^4=1$ on the [label quotient](LatticeCharacter/Labels.lean). Its [square](LatticeCharacter/Parity.lean) is the given fermion parity. All four [reflections](LatticeCharacter/Reflection.lean) commute with it, since the exchange of spin halves and complex conjugation give the same sign change.

For $z^4=1$ put
\[
 P_z V= V+z^3 QV+z^2 Q^2V+z Q^3V .
\]
Then $Q P_z=zP_z$ and $\sum_zP_z=4I$. The [projected generators](LatticeCharacter/Seeds.lean) span whenever the given generators do. They remain in the same filtration levels.

Fix a period and cutoff of the original residual trajectory and let $A$ be its **centred ordinary** reading. A cyclic shift through the Berezin trace inserts the parity of the first field. By [rolling](LatticeCharacter/ParityWord.lean) the entire word once we get $A(Q^2w)=A(w)$. For a projected word set $u=\prod_j z_j$. [Multilinearity](LatticeCharacter/PhaseWord.lean) gives $A(Qw)=uA(w)$ and hence
\[
 (u+1)(A(Qw)-A(w))=0.
\]
This holds on the finite lattice, even on coinciding supports. For $u=-1$ the difference is $-2A(w)$. The empty word has phase one. Every centred one-point function is exactly zero by [the finite expectation formula](LatticeCharacter/One.lean). This leaves just the stated tests of length at least two.

Each fixed difference extends by [slotwise linearity](LatticeCharacter/Extend.lean), keeping the tests and the selectors fixed. The converse uses multiplication by $-1/2$ on each exceptional word. Neither direction uses an estimate uniform in word length.

## Contact terms and the same denominator

For a separated word $w$ write $A_0(w)$ for `corr0 X` at $w$ and $O_0(w)$ for `zeroWords o` at $w$. The latter uses [ordering within each field before forming its product](../lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean). It subtracts the actual expectation of that ordered field. We retain the exact mass-zero normalization in $O_0$. In particular, a constant subtraction from an ordinary polynomial would not perform the internal pair erasures.

The existing mass comparison supplies $A_0-A$ on both $w$ and $Qw$, which have identical supports. For $A_0-O_0$, the [zero-mass contact comparison](LatticeCharacter/Ordered.lean) first transfers the many-field estimate. Its bounded ordinary words, the original generator span and the nonzero massless denominator then give `Ordered.near_mean`. The identity of the actual renormalization coefficients in `ren.atZero` identifies its first array with $A_0$. Applying the comparison to projected words gives
\[
 A_0(Qw)-A_0(w)\ \text{negligible for all separated words}
 \quad\Longleftrightarrow\quad
 O_0(w)\ \text{negligible on the charge-two tests}.
\]
The proof uses the mass comparison in the residual route. At exact zero it follows from the same-map identities. There is no assertion of literal finite equality between two ordering prescriptions.

## Why the internal symmetry commutes with spin

The argument in [Internal](LatticeCharacter/Internal.lean) works in any theory with the recorded label spaces, rotations, fields, relativity and field injectivity. Suppose $c$ is an onto linear map on the labels which commutes with the adjoint and preserves all vacuum expectations of words with compact tests. For $g$ in the two complex spin factors set
\[
 c_g=R(g^{-1})cR(g).
\]
For real Lorentz transformations $(A,\bar A)$, [unitary covariance](LatticeCharacter/Transport.lean) and the pullback followed by its inverse show that every compact word state built with $c_g$ has the norm of the original state. To use vacuum-expectation preservation for this step we apply it to the entire adjoint word times the word. Products of individual one-field norms would not suffice.

Take an upper or lower shear $u$. For fixed $w\in\mathbb C$ the curve
$g(z)=(u(zw),u(z\bar w))$ lies in the physical subgroup at every natural $z$. For any fixed label, its orbit along the shear and its inverse is polynomial by the finite-level spin action. Applying $c$ to finitely many coefficients still gives a finite list of labels. Thus each transformed [word state](LatticeCharacter/States.lean) is a Hilbert-space polynomial in $z$. Pair with a fixed vector. Its scalar polynomial is bounded on the natural numbers, so its degree is at most zero. This proves equality of the state with its value at zero for every **complex** $z$.

To recover one label, [choose preimages](LatticeCharacter/Recognize.lean) of all suffix labels under $c$. The equality for the suffix and for the word with a new first field implies that the difference of the first fields annihilates all local word vectors. The given field bounds and graph density extend this identity to smooth vectors. Field injectivity gives $c_{g(z)}=c$. This step does not require an a priori continuous extension of $c$ in any label norm.

Finally the directions $w=1,i$ suffice. An arbitrary pair $(u(v),u(w))$ is the product of the two curves at $(v+w)/2$ and $(w-v)i/2$ respectively. Upper and lower shears generate both complex special linear groups by [elimination](LatticeCharacter/Generate.lean). This proves commutation with the entire spin action, without a stress charge, an axial Ward identity or a selected energy-zero hypothesis.

## The two currents and the last input

[Descent](LatticeCharacter/Descend.lean) uses the original representation of separated limits and preservation of null labels to obtain $c$ with $c\,\mathrm{read}=\mathrm{read}\,Q$. The order-four identity gives surjectivity. Reflection supplies the adjoint relation, so the internal argument yields the required identity **after reading**. The plus label has eigenvalue $-1$ by [the original bilinear calculation](LatticeCharacter/Plus.lean).

Let $I_*$ be the lift of the two half-turns in the disjoint coordinate planes, represented by two quarter-turns each. On every odd label through twice-weight seven,
\[
 QV=i I_* V.
\]
To check this on the raw algebra, sum over the identity and the three colour half-turns. This kills each one-letter word and multiplies an invariant by four. The only remaining odd pairs at that weight are a gluino and a curvature, in either order. The [spin product](LatticeCharacter/Inversion.lean) on the gluino is the grading matrix, and the curvature has even inversion sign. Three letters already exceed the weight bound. [ColourOdd](LatticeCharacter/ColourOdd.lean) descends the result through the classical quotient.

The vector-spinor quarter-turn law gives $I_*J=-J$ by cancellation of the spin matrices and inversion of the vector index. The finite name $J$ need not itself be in the low filtration. Use the dimension bound on the limit current and the definition of the dimension subspaces to choose a low representative with the same reading. Odd projection preserves the reading. Both $Q$ and $I_*$ preserve this equality, by descent and by the lattice rotation law respectively. Thus [ReadCurrent](LatticeCharacter/ReadCurrent.lean) gives $-i$ on $J$ and $+i$ on its antilinear mirror. The [direct clover computation](LatticeCharacter/Clover.lean) also holds before reading for every pair of coefficients. It is independent of the representative argument.

[Selected](LatticeCharacter/Selected.lean) obtains energy zero for every choice from the original box flux, parity and word data. This allows the low-current part of the existing measured law to be used on each of those limits. At no point is the final mass gap used to build the character. The ordered exceptional words, including their genuine local corrections, still require a physical estimate.
