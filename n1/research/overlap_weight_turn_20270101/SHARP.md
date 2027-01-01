# Why the first lower coefficient matters

The [sharpness theorem](WeightTurn/Sharp.lean) concerns the original `Renormalization` type and the four reflections of `OneMap.Covariant`. It compares the leading entries for **all** weights and test derivatives in that class. It does not assert failure of a particular fitted column, an integrated selection rule or a Ward identity.

## The input survives the free equations

Let $V$ be the class of the ordered curvature square
$$
 \sum_{a=0}^2 F^a_{01} F^a_{01}.
$$
[Plaquette](WeightTurn/Plaquette.lean) proves gauge invariance by orthogonality of the adjoint matrix. This is a pure weight-eight label fixed by all four reflections and the chiral turn. To see that it is new at this stage, take the smooth real potential
$$
 (A_0,A_1,A_2,A_3)=(-x_1,x_0,0,0)e_0,\qquad \psi=0 .
$$
It is radial, the divergence of the curl vanishes, and the commutator vanishes in its one-colour image. The Dirac equation is immediate. The curvature in this plane is $2e_0$, hence the value of the square is $4$. The [free test](WeightTurn/Detected.lean) proves $V\notin\mathrm{freeNull}$ and $V\notin\mathrm{Label.dim}\,7$. This field tests the local polynomial quotient. It is not being integrated in a lattice vacuum.

## The output is visible for every link field

With $B_{uv}=\sum_a\psi_u^a\psi_v^a$ in the original **ordered** polynomial algebra, put
$$
 C=(B_{01}-B_{10})+(B_{32}-B_{23}).
$$
The order of $3,2$ is significant. [Scalar](WeightTurn/Scalar.lean) proves that the four reflections fix $C$ and $TC=-C$. Put $C$ only at the empty derivative list, independent of the lattice. This is the family $F$ called `scalarRow`.

For any site $x$ retain just spin slots $0,1$ and colour $0$ there. The induced map on the exterior algebra sends the second bracket to zero. The first maps to
$$
 (a^{-3/2})^2(e_0\wedge e_1-e_1\wedge e_0)
 = 2a^{-3}e_0\wedge e_1\ne0 .
$$
[Detector](WeightTurn/Detector.lean) and [Visible](WeightTurn/Visible.lean) prove this on the actual $\mathrm{polyAt}$ evaluation for any positive spacing, every allowed size and arbitrary links, including a one-site grid. In particular $F$ lies outside the eventual exterior kernel.

## A rank-one perturbation with the same leading symbols

Choose a complex-linear functional with value one on $V$, average it for the four reflections (conjugation on the target) and parity, then compose with $P_8$. The resulting [functional](WeightTurn/Functional.lean) $\ell$ satisfies
$$
 \ell(V)=1,\qquad \ell(P_8W)=\ell(W),\qquad
 \ell(r_\mu W)=\overline{\ell(W)}.
$$
Start with the bare map $R$ from [Lift](WeightTurn/Lift.lean) and [Bare](WeightTurn/Bare.lean), and set $S W=R W+\ell(W)F$. The correction vanishes below eight and has output weight six with no test derivatives. Its coefficient bound follows with the same exponent as in the original definition, using the upper bound on the lattice spacing. The [construction](WeightTurn/Change.lean) actually works for any reflection-covariant starting map.

Both maps obey the four reflections. For a pure input with weight $d\ne8$ they coincide. For $d=8$ their difference has no component with $m+2|\gamma|=8$. Thus all leading entries agree. But $tV=V$ and
$$
 TS V-S tV=-2F.
$$
Since this lies outside the eventual exterior kernel, the span argument excludes `NullTwist.exteriorTest S G` for every spanning $G$. In contrast, at all input weights at most seven the discrepancy vanishes identically by [`discrepancy_low`](WeightTurn/Defect.lean). This proves sharpness at the level of local exterior observations.
