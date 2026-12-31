# One component of the same-chirality square

The [original leaf](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Halves.lean) asks for
$\delta_0^2 R_\mu=0$ in every limit theory of energy zero. This is a consequence of [Supercharge algebra, Theorem 1 (15)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md#L283-L287). Here is a different proof of that leaf. Its key geometric input is the equivalence of rotation representations in [Schedule symmetry, Theorem 3(c)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L147-L157). It requires the mixed Ward relation, and uses Hilbert space positivity at the end.

## 1. Weight support of a filtered label

Write $N$ for the filtration index (twice the physical dimension), $g=(\operatorname{diag}(2,1/2),1)$ and $U$ for its action on labels. Put
$$
B_N=\{2^j:j\in\mathbb Z,\ 2|j|\le N\}.
$$

For a good [letter](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/FreeModel.lean#L81-L86), let $a,b$ count its undotted and dotted indices. Its filtration cost is $a+b+2$ and $a-b$ is one of $1,-1,2,-2$. The undotted weight $j$ is the difference of the two counts of undotted components, so
$2|j|\le 2a\le a+b+2$. The costs and signed weights add. The triangle inequality gives the same bound on every word, without a restriction on its length or on derivatives. Each word is an eigenvector of $g$ with eigenvalue $2^j$. [Weights](ChargeSquare/Weights.lean) uses the actual action on the free polynomial algebra.

For a set $S$, write $v\in\mathcal R(U,S)$ if some finite product of $U-\lambda I$ with $\lambda\in S$ kills $v$. The empty product is allowed. The elementary facts needed here are in [Spectrum](ChargeSquare/Spectrum.lean) and [Transport](ChargeSquare/Transport.lean).

* Products commute, so sums of vectors killed by two products are killed by their product. This also gives the assertion on the linear span.
* An intertwiner pushes the assertion forward, and an injective one pulls it back. If $VA=cAU$, the image under $A$ has its roots multiplied by $c$.
* Disjoint sets of roots have zero intersection of their annihilated subspaces. For example, a nonzero eigenvector cannot be killed by a product with no factor at its eigenvalue. Apply this observation at the final nonzero vector of a shortest annihilating chain for one set, using commutation with every factor of the other set.

The actual invariant free space injects into the free algebra and this inclusion intertwines the rotations. First pull the bound back along that inclusion. Then pull it back along the comparison of the two filtered representations and push it to the ambient labels using invariance of the filtration. This proves
$$
V\in T.\mathrm{dim}(N)\quad\Longrightarrow\quad V\in\mathcal R(U,B_N).
$$
There is no projection onto a chosen complement of the invariant space. [Frame](ChargeSquare/Frame.lean) needs just the comparison at $g$ for this conclusion.

## 2. Long powers vanish on labels

Set $d=\delta_0$. The current transformation law and the filtration estimate on the variations give
$$
U d^k=2^{-k}d^k U,\qquad d^k T.\mathrm{dim}(N)\subseteq T.\mathrm{dim}(N+k).
$$
Consequently $d^k V$ belongs to the two subspaces for $2^{-k} B_N$ and $B_{N+k}$. For $k>2N$, even the largest exponent $N/2-k$ in the first band is less than $-(N+k)/2$. Distinct integral powers of two are distinct complex numbers. Thus $d^k V=0$ by [Powers](ChargeSquare/Powers.lean). The filtration exhausts the labels, so $d^2$ is locally nilpotent. This step alone gives no universal bound of two on the nilpotence index.

## 3. Commutation on the invariant smooth domain

Use the original smooth domain throughout. Write $Q=Q_0$, $\bar Q=\bar Q_0$, $A=Q^2$, $B=\bar Q^2$ and $\bar d=\bar\delta_0$. The mixed relation gives
$$
d^2\bar d-\bar d d^2=d(d\bar d+\bar d d)-(d\bar d+\bar d d)d=0,
$$
since the anticommutator is a linear combination of translations, which commute with $d$. Also $d^2$ commutes with parity $\pi$. For each smeared field $F(V)$ the graded action gives the ordinary identity
$$
A F(V)=F(V) A + F(d^2 V).
$$
In the commutator $C=A\bar Q-\bar Q A$, the two calculations give $C F(V)=F(\pi V) C$. The mixed terms cancel before any norm is taken. The vacuum is killed by $C$ and $C$ has an adjoint on the smooth domain. The cyclicity argument of `Charges.zero_of_move` applies. Therefore $C=0$, hence $AB=BA$. The original adjoint identities applied twice give
$\langle w,Bv\rangle=\langle Aw,v\rangle$ on the same domain. See [Action](ChargeSquare/Action.lean) and [Normal](ChargeSquare/Normal.lean). This is algebraic commutation on an invariant domain. No spectral theorem for closures of unbounded operators is used.

## 4. Positivity lowers the exponent to one

Moving $A$ through a finite word gives a sum of words in which one letter is replaced by $d^2 V$. If $(d^2)^p V=0$ and $A^q u=0$, a finite power of $A$ kills $F(V)u$, by induction on the two exponents. Start with $A\Omega=0$. Finite sums remain killed by some power. Thus $A$ is locally nilpotent on the dense subspace of local words by [Orbit](ChargeSquare/Orbit.lean) and [Words](ChargeSquare/Words.lean).

If $Av=0$, then $ABv=BAv=0$ and $\|Bv\|^2=\langle ABv,v\rangle=0$. If $A^{n+1}v=0$, induction applied to $Av$ gives $A(Av)=0$, hence $BAv=0$ and $\|Av\|^2=\langle v,BAv\rangle=0$. The case $n=0$ follows directly. Both $A$ and $B$ therefore kill every local word. For arbitrary smooth $u$ and a local vector $v$, $\langle Au,v\rangle=\langle u,Bv\rangle=0$. Density gives $Au=0$ without taking an unbounded operator through a limit. The ordinary field identity and field injectivity give $d^2 V=0$ for every label, in particular for $R_\mu$. See [Positivity](ChargeSquare/Positivity.lean) and [Vanishing](ChargeSquare/Vanishing.lean).

## 5. Recovering the hypotheses in the original order

1. [Rotation](ChargeSquare/Rotation.lean) extracts exactly the representation clause `Free3.same` and adapts the two proofs of [QuarterSpin](../reconstruction_leaves_20261230/Recon/Compose/QuarterSpin.lean) to this weaker input. Dimension $7/2$ for the current follows from the half multiplet and dimensions of the named fields. The two diagonal quarter turns identify the weights at this degree. One more quarter turn and the diagonal torus generate the group. This gives the undotted current spin, and reflection gives its partner.
2. [Mixed](ChargeSquare/Mixed.lean) obtains a local functional and calls [`WardLabels.mixed`](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/WardAlgebra.lean#L93) with the mixed current variation $\bar\delta J$. The same functional gives commutation with derivatives. The construction of the adjoint variations and total real-time action uses this order as well. [Supply](ChargeSquare/Supply.lean) applies `ChargesFromLabels`, which only needs the mixed relation at this step. [Original](ChargeSquare/Original.lean) proves the result for every selected theory with zero energy, with no premise asserting the same-chirality algebra.
3. [FromWard](ChargeSquare/FromWard.lean) builds these inputs from the given ordered words and lattice hypotheses. The intermediate theorem `from_ordered` already works with the rotation comparison alone in place of the full frame. Establish that comparison, the half multiplet and the other premises **independently** of the square. In particular, a later proof of the frame can use this argument after obtaining its representation clause, before proving a shell estimate which may require nilpotence.
4. [Restore](ChargeSquare/Restore.lean) projects that comparison out of the original frame, retaining the full frame for the other parts of the construction. It gives back the exact missing field for every $G,t$ satisfying the original `Theories` hypothesis. On the massless path `Massless.massComparison` and `Massless.contact` give the required specializations. There is no assumption on a positive-mass comparison in the massless statement.
5. [Final](ChargeSquare/Final.lean) applies the existing consumers after the same pair of nested subselections. [Averaged](ChargeSquare/Averaged.lean) uses the given averaged kernel and the site identity at that grid. The formula for the scalar, the denominator, the vacuum choice and all data parameters are unchanged.
6. [Selected](ChargeSquare/Selected.lean) uses the common cutoff and period selection of #2368, then restores the square only inside the programme callback, where the chosen trajectory, bounds and fields are already available. The two reductions therefore make no demands on one another. Comparing the entire dependent signatures in both orders gives the same inputs.

This is an implication among the specified construction inputs. The existence of a tuned trajectory with the remaining bounds, a rotation comparison and the Ward and current data is still a physical problem.
