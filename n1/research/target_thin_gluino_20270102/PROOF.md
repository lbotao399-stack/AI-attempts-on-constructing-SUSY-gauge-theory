# Two forms of the corrected equation

## 1. Which fields are multiplied

The reference is [Schedule field equations, §2](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md#2-the-lattice-equations), especially the subtraction in (2). The finite realization uses [Composite contacts](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md) and the order of the auxiliary and physical variables in [Occupied words](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md). The distinction below matters when a stencil is placed beside a word of lattice fields.

Work at a fixed gauge field $U$. Let $C^T=-C$, $C^2=-1$, $M=CD$ and $M^T=-M$. The Berezin functional on the pair of exterior algebras has weight $G(-C)\,G(M)$ in that order, where $G(B)$ is the exterior exponential of the quadratic form with matrix $B$. Write $X_j=-i(\eta_j+\lambda_j)$, with $\eta$ in the first summand, $\lambda$ in the second. For a row $u$ write $X(u)=\sum_j u_j X_j$. A list $P$ denotes the ordered product of these letters, and $|P|$ is its length. Define left deletion by

$$
  E_j(\varnothing)=0,\qquad E_j(uP)=u_j P-X(u) E_j(P).
$$

Set $K=(1-D)(-C)$, $H_i(P)=\sum_j K_{ij} E_j(P)$ and $T_i(P)=(DX)_iP-H_i(P)$. The order in $K$ is part of the assertion. A general insertion can be handled by linearity whenever the resulting sums and integrals are justified.

## 2. One auxiliary integration for the whole word

Write $J$ for integration in both sets of generators. Then

$$
 J(T_i(P)W)=(-1)^{|P|}J(P H_i(W)).
$$

Indeed the [right derivative identity](TargetThinGluino/Doubled.lean) follows by integrating the derivative of the entire density. Applying it in both summands gives the two slopes for $-C$ and $CD$. On an ordered product, moving the differentiated factor to the other side converts the right derivative to the [signed left deletion](TargetThinGluino/Word.lean) with the length sign. The two factors of $i$ and the two length signs cancel in [`field_equation`](TargetThinGluino/Equation.lean), giving $J((DX)_iP)=J(H_i(P))$. Now apply this equality to the appended list and use [`hit_append`](TargetThinGluino/Stencil.lean). The term hitting the first list is the prescribed subtraction. The sign of the second term survives even when $P$ and $W$ have different lengths.

The first integration is normalized by the auxiliary scalar $\kappa=\int G(-C)$. This scalar is nonzero for the physical charge matrix. With $E$ denoting the resulting linear map, $E(1)=1$ and the physical reading of $E(Y)$ is $\kappa^{-1}J(Y)$. See [Physical](TargetThinGluino/Physical.lean). For the actual $D$ with the opposite seam the skew identity holds wherever the Wilson weight is nonzero. Elsewhere the integrands vanish. [Lattice](TargetThinGluino/Lattice.lean) consequently gives equality in the original unnormalized integrals with the same gauge field on both sides. The equality is pointwise before integration. [TameInsertion](TargetThinGluino/TameInsertion.lean) and [JointSlot](TargetThinGluino/JointSlot.lean) give the bounded measurability used for the estimates. In particular the sign functional calculus can be treated with continuous [clips](TargetThinGluino/Clipping.lean) which agree eventually on each finite spectrum, including zero.

For each $j$ let $V_j$ be the integral of the absolute value of the full scalar density for $E(P E_j(W))$, with the Wilson factor included. If the second list is supported at lattice distance at least $r$ as in [`distant`](TargetThinGluino/LocalDensity.lean), the normalized contact is bounded by

$$
 \min\{1,300(511/512)^{\lfloor r/2\rfloor}\}
       \frac{\sum_j V_j}{|Z|}.
$$

The charge [column](TargetThinGluino/Partner.lean) has exactly one entry of modulus one. Thus [overlap decay](TargetThinGluino/Decay.lean) enters without a spin or colour factor. [JointBudget](TargetThinGluino/JointBudget.lean) uses the absolute value after the Grassmann reading and before gauge integration. If $\sum_j V_j\le A y^b |Z|$ and $r\ge\delta y$, the [result](TargetThinGluino/Rate.lean) is at most $301 A y^b\exp(-\delta y\log(512/511)/2)$. A bound on each signed integral alone would leave the required variation estimate unproved.

## 3. An ordinary gluino spectator

Let $W$ now be any polynomial of the physical variables inserted after $E$ acts on the first factor. For the right derivative of the paper put $R_i W=\sum_j C_{ij}\partial_j W$. The exact identity is

$$
 \int G(M) E(T_i(P)) W
     = i \int G(M) E(P) R_i W .
$$

In the doubled calculation the second factor is now the inclusion of $W$ in the second summand. Its derivative in the first summand is zero. The derivative in the second summand gives [the right contact](TargetThinGluino/LocalContact.lean). [Separate](TargetThinGluino/Separate.lean) performs the auxiliary integral on both terms. The result uses no inverse of $D$ and no division by the value of the fermion integral at $U$.

The derivative is zero when $W$ does not use the specified site and colour, in any spin. For two spectators $L,R$ the proof first [rotates](TargetThinGluino/Rotate.lean) $L$ to the right as its gluino parity transform. The exclusion property is preserved by that map and by multiplication. This proves the vanishing for $L E(T_i(P))R$ without requiring homogeneity. It is valid for the linear span at this same $U$ of all the displayed corrected polynomials with $i$ in a prescribed ball. [Subspace](TargetThinGluino/Subspace.lean) places no restriction on where the other rows of $P$ live.

## 4. Actual smeared words

A fixed bare polynomial has finite spatial reach. A family which on each input stays in the span of a finite list of fixed polynomials has a common reach on that input. This statement requires no bound on the coefficients. [Orbit](TargetThinGluino/Orbit.lean) and [Paths](TargetThinGluino/Paths.lean) propagate the hypothesis through the specified averages and difference paths. For an actual `IsBare` array, the label decomposition then gives [one radius for a fixed spectator list](TargetThinGluino/WordReach.lean), common to the two grid indices.

Two geometric tests are used. For a row at a known lattice point, [Array](TargetThinGluino/Array.lean) uses tests supported strictly within the fundamental box and a coordinate gap in $[\delta,d-\delta]$. A radius $r$ for the spectators suffices when $(d/N)r<\delta$. For a general position in a separated word, [Clearance](TargetThinGluino/Clearance.lean) allows the wrapped terms and the parity action across the seam. With radius $t$ for the differentiated points around the inserted site, it suffices that $2(d/N)(t+r)<\delta$. Every nonzero summand then has both neighbours free of the relevant variables. The strict inequalities avoid a possible hit on the boundary.

It follows that two site readings which differ by this equation space at every Wilson-supported field can be [exchanged](TargetThinGluino/Replace.lean) at any one position with all other positions fixed. If $(d/N)t$ tends to zero, the comparison holds eventually for each separated word at a fixed period. [Residual](TargetThinGluino/Residual.lean) passes to the same cutoff subsequence in both readings. This yields the sufficient condition of [Reference](TargetThinGluino/Reference.lean) for the target minus the turning reference. It does not assert that the physical columns meet that condition.

Finally [Price](TargetThinGluino/Price.lean) uses the zero deletion cost for a registered emitted row which has the indicated smeared form. Its two lower estimates concern the original spectator and the vacuum, respectively. The registration, hypotheses on those estimates, and the identification of the physical source with these rows are independent work. No continuum product of independently replaced slots is inferred.
