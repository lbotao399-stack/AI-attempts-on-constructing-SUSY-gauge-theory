# Test construction for the translation estimate

The numbering refers to [the January 1 rapid Ward argument, §3](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). The three steps are the compact test identity, a finite system of frames with a uniform margin, and an estimate along one motion for all participating sublists.

## The differential identity

The variables are in real Euclidean four-space. We use `GoT.E4` and its complex Schwartz tests. All contractions in this packet have positive metric. The time coordinate here is 0. When comparing with the reconstruction convention, the map `TargetReconstruction.Donor.pointEquiv` sends the four coordinates to $(-x_1,-x_2,-x_3,-x_0)$. Distances and absolute time separations are unchanged. The tensor formulas and Ward identity below must be read in one consistent convention. A spectral or field transformation law is not inferred from this coordinate change.

Use [commuting directional derivatives](TargetEnclosingTest/Partials.lean) $d_i$ on tests. For a vector test $V$ put
$$
 A_{ij}=d_iV_j-d_jV_i,\qquad w_j=\sum_i d_iA_{ij},\qquad
 C_{ijk}=\tfrac12(3d_kA_{ij}-\delta_{ik}w_j+\delta_{jk}w_i).
$$
[Tensor](TargetEnclosingTest/Tensor.lean) gives skew symmetry in the first two indices, zero cyclic sum and zero trace. [Divergence](TargetEnclosingTest/Divergence.lean) gives
$$
 \sum_i d_i C_{ijk}=d_kw_j,\qquad
 \sum_k d_k C_{ijk}=d_iw_j-d_jw_i .
$$
In particular the second identity makes the [axial contraction](TargetEnclosingTest/Axial.lean) zero, since the remaining mixed derivatives are symmetric in the two indices contracted with the alternating symbol. This takes place before the axial reading. The coefficient multiplying it is unrestricted.

[Reading](TargetEnclosingTest/Reading.lean) first projects an arbitrary three-index input onto the hook component. This projection fixes $C$. With derivatives put on the test, symmetry of $\Theta$ gives
$$
 -\operatorname{reading}(\Theta,R,o,C)
       = \sum_{j,k}\Theta_{kj}(d_kw_j).
$$
In particular the sign is fixed before taking an absolute value.

Let $A$ now denote the moving set of labels, and let every cross distance be at least $r>0$. No lower bound is placed on distances on the same side. The cutoff $\chi$ is one minus the product of the complements of smooth bumps centered on $A$, with plateau radius $r/8$ and support radius $r/4$. For a constant translation direction $a$, take $V_j(y)=a_j\|y\|^2\chi(y)/6$. The factor six is $2(4-1)$. On the plateau balls $w=a\chi$ and $C=0$, including any coinciding marked centers. Thus $w-a\chi$ has compact support off the closed spectator balls of radius $r/16$. [Conservation](TargetEnclosingTest/Ward.lean) eliminates that difference. The plateau identity then identifies the derivative of the product with **minus** the reading of $C$. No differentiation of a motion-dependent choice of cutoff is involved.

[Uniform](TargetEnclosingTest/Uniform.lean) proves the estimate for every iterated coordinate derivative of order $k$, with bound $B_k r^{-k}$ when $\|x\|\le D r$. Dilate to radius one. The prefactor $r^2$ in $V$ cancels the two derivatives defining $C$. On the unit scale the center tuple and the support lie in compact sets. Joint continuity and the finite number of indices, subsets and direction lists of fixed length give one bound. The [volume estimate](TargetEnclosingTest/Volume.lean) costs at most a constant times $r^4$.

## A fixed finite collection of rotations

[Frame](TargetEnclosingTest/Frame.lean) constructs actual Euclidean rotations by left multiplication using the normalized vector $(1,-t,-t^2,-t^3)$. The unitary spin representative and the polynomial giving the time coordinate are proved there. We use the definitions and identities from `WardLib.Turn` and `WardLib.Pole` only. No assumption on a `GoT.Theory` enters the geometric argument.

Take $3n+1$ distinct values of $t$. At any four of these the time readings, multiplied by the normalizing lengths, are the Vandermonde matrix times the input vector. [Recover](TargetEnclosingTest/Recover.lean) bounds a component by a fixed inverse row sum times the maximum reading. Maximizing over the finite injective choices of four rows gives a positive lower fraction $\delta$ for which at most three rotations fail on any nonzero vector. Each of the $n$ differences to a center can therefore exclude at most three rotations. [Menu](TargetEnclosingTest/Menu.lean) produces a simultaneous choice.

On the support of $C$ every center is at least $r/8$ away. With $c=\min(\delta/32,1/16)$ and $w=cr$, some rotation has every absolute time separation at least $4w$. For each rotation a smooth screen is one at these separations and vanishes if any is at most $3w$. Multiplying each screen by the complements of the preceding screens gives a nonnegative partition on the support. [Margins](TargetEnclosingTest/Margins.lean) allows both ends to move by $w$ in closed balls and still retains time separation at least $w$. This is a statement about the support of **each** piece. The chosen frame may vary between pieces.

[Kernel](TargetEnclosingTest/Kernel.lean) gives a sufficient local hypothesis for the 64 entries of the projected reading. A bounded representing kernel on a small closed ball at each isolated point gives the required local $L^1$ estimate. The radius of this ball need not be uniform. [Peel](TargetEnclosingTest/Peel.lean) and [Local](TargetEnclosingTest/Local.lean) pass to a compactly supported test using finitely many smooth nonnegative cutoffs. The split preserves the sum of absolute integrals. The same holds for the frame partition, without any dependence on an inverse local radius or the number of small patches. [Price](TargetEnclosingTest/Price.lean) therefore bounds the reading by $B r^4$ times the isolated bound.

## One gap throughout the motion

If $R>0$ is the maximum distance, some coordinate has spread at least $R/2$. Ordering the heights gives a split with gap at least $g=R/(2(n-1))$, as proved in [Gap](TargetEnclosingTest/Gap.lean) and [Axis](TargetEnclosingTest/Axis.lean). Translate the upper set by $s\ge0$ along that axis. In the frame centered at a moving label the cross distances are at least $r=g+s$ and all centers have norm at most $D r$ for $D=\max(1,2(n-1))$. The same proof works after removing arbitrary labels as long as both sides remain represented. [Common](TargetEnclosingTest/Common.lean) takes a common smaller margin and a common larger constant over all such sublists.

With the local inputs in [Motion](TargetEnclosingTest/Motion.lean), $|F'(s)|\le B L/(g+s)^{1+M}$. [Compare](TargetEnclosingTest/Compare.lean) integrates the derivative comparison on finite intervals and uses the specified limit. This gives (8) for $M>0$. The input only specifies the derivative at each displacement. The readings and representing kernels chosen at different displacements need not form a continuous family.

To use the result for the actual sector one must still identify the completed product and its plateau action, prove the isolated estimates uniformly for the required finite frames and translations, and establish the product limit on that same sector. The finite logarithm, passage to joint tests and summation over relative boxes in (9)–(10) are separate steps.
