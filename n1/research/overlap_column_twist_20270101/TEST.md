# Three checks on the conventions

## At the filled bra

Take one site and one colour, and the two slots of spin 0 and 1 in that order. Their product before contact subtraction has character $i^2=-1$ in the observable algebra. Their separately ordered product is the same product, since a singleton has no internal pair. Nevertheless the full reading against $K=1$ is $-1$ at the reference. Indeed [`raw_touch`](ColumnTwist/Coincident.lean) gives the contact for every pair of plus slots and `touch` computes its sign here. Ordering the whole pair subtracts this value. This is why the argument for separately ordered products uses disjoint support. The example tests the CAR identity for invariant right factors.

## When the empty term is allowed

[Short distance (6)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L155-L170) discards a completely contracted result. On a two-letter word $pq$ the nonempty start keeps $pq$, whereas the full start gives $pq-C(p,q)1$. Thus
$$
  W_C^1 W_D^0(pq)-W_{C+D}^1(pq)=D(p,q)1.
$$
This is the one excluded order of flags in [`compose`](ColumnTwist/Inverse.lean). [`flag_ne`](ColumnTwist/Flags.lean) proves the inequality whenever the displayed coefficient is nonzero.

## An error that survives omission of the empty term

Use one occupied and one vacant mode in that order. In [Plane](ColumnTwist/Plane.lean) the two idempotents are
$$
   M=\begin{pmatrix}1&0\\1&0\end{pmatrix},
   \qquad P=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
Their ranges agree, and $P$ is Hermitian. Create with the first unit vector and remove with the second dual vector. The raw reading $z$ is 1, the regular reading is $1/2$. Both reverse orders give $-z$ because the two unit vectors are orthogonal. [Probe](ColumnTwist/Probe.lean) proves both values and both signs in the graph ket.

Put $A_a=\psi_{0a}$, $B_a=\psi_{1a}$, $D_a=\psi_{2a}$ for colour $a$. Use three diagonal colour copies of this two-slot test on $A,D$, setting the other entries to zero. Thus $C(A_a,D_b)=z\delta_{ab}$ and $C(D_a,A_b)=-z\delta_{ab}$. Take the actual raw polynomial
$$
   S=\sum_b A_bB_b,\qquad F=\big(\sum_a A_aD_a\big)S.
$$
It is gauge invariant and has doubled weight 12. Work first with ordered words, including $a=b$. In $A_aD_aA_bB_b$ the first two slots give $-z A_bB_b$. The middle two give $+z\delta_{ab}A_aB_b$. All other contractions are zero. Summing gives
$$
 W_C^0 F = F -3zS + zS = F-2zS,\qquad
 W_{\rm raw}^0 F-W_{\rm regular}^0 F=-S.
$$
See [Triplet](ColumnTwist/Triplet.lean), [Four](ColumnTwist/Four.lean) and [Difference](ColumnTwist/Difference.lean). Each output is still gauge invariant, and both covariances respect the charge. Thus a character check alone would miss the error.

[Visible](ColumnTwist/Visible.lean) gives two independent tests. The difference has a class in `Label.dim 6` outside `freeNull`. After `polyAt` at any positive spacing it also gives unequal exterior elements for every positive lattice size, every link field and every site. These are statements about two prescribed stencils. They do not assert that the two-mode block is an interacting covariance, that a fixed physical measurement separates the stencils, or that the difference survives integration in a particular state.
