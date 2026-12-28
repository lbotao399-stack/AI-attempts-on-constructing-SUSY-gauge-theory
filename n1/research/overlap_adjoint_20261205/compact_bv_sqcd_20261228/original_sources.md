# Matching the mixed product to the original nonperturbative sources

## 1. Two lists of sources

The [mixed construction](mixed_extension.md) uses a new extension of separated functions. We show how to **keep the originally prescribed products and ghosts** on their entire domain while adding mixed vertices. This also compares higher contacts. The comparison is conditional on the original estimates used in [Completed products](simple_completion.md), [Connected groups](connected_groups.md) and [Unequal internal distances](nested_scales.md). We will use single-cluster bounds with fixed exterior distances only in the new part of the argument.

Use the chosen common shifts, subtractions and normalizations of Connected groups. Write $U$ for the **original** product of its section 5 on independent positions. In a simple factor this uses [Local columns](simple_columns.md), including the scalar correction (8) of [Positive products](simple_positive.md), with the full equation and derivative labels. In the torus take the [Wick product](wick_products.md) including the support of the white columns when using [Off-shell sources](off_shell_sources.md). $U$ at coincident positions in its distributional sense is already prescribed. Use $T$ for the new product on the space $V$ of Mixed products. Write $B_{\rm in}$ for the original single-label space (direct sum by factors), and
$$
                 \rho:B_{\rm in}\longrightarrow V                  \tag{1}
$$
for the separated one-letter map. It includes constants when the centering differs. Its image consists of sums of one-factor labels. For Maxwell it deletes the white slots of a Wick symbol by mapping every Wick monomial containing one to zero, then takes the physical separated quotient. A derivative input has the actual differentiated single field for its image, with the sign fixed by the profile convention. Identify the integrated scalar slots in this discussion, keeping the multiplicity. We use homogeneous finite lists at a time and allow arbitrary finite tops.

Write $r^U_X$ and $r_X$ for the list operations of Connected groups section 5 and [Mixed Ward identities](mixed_bv.md) (7), including the normalizations to the same $A$ in their spin brackets. Let $\mathscr S(B)$ denote the coaugmented graded symmetric coalgebra of lists with the unshuffle coproduct. Its unit is the empty list. A numerical output is represented by a single integrated identity, distinct from the empty list.

**Result.** There is a unique map by local substitution
$$
       P:\mathscr S(B_{\rm in})\longrightarrow\mathscr S(V),\qquad
        P_1=\rho,\qquad U=T P,\qquad
                           P r^U_X=r_X P .                           \tag{2}
$$
Here and below the product identities hold also beside separated exterior fields and in all central reweightings in Connected groups. $P$ is even, covariant under the common symmetries of the prescriptions, and preserves total multiplicity. The subscript $1$ specifies the one-letter coefficient on a one-letter input. On a set $I$ the map is the sum over partitions of $I$ of the product of its one-output coefficients $P_A$ on the blocks. Every $P_A$ is a finite normal jet on the diagonal of its own inputs, with a finite local output including a possible number. It can be read from finitely many smooth exterior tests at that order. Blocks are ordered, for example, by their smallest indices with the Koszul sign for the full reordering. The value is independent of the ordering of blocks. For a passive integrated identity every higher coefficient consuming it is zero.

Choose a homogeneous linear section of (1) on its image. There is a multiplicity-triangular invertible change of the **physical** source coordinates, with linear part the identity, producing a product $T^\sharp$ and operations $r^\sharp_X$ on **all** of $V$. On inputs of the chosen section its products agree with the given $U$ through all orders. There is a separate, generally noninvertible map from the full original slots to this convention, intertwining the operations and carrying all original coefficients. The first change gives a canonical transformation of the source BV actions, with unit Berezinian on joint finite source actions. The second is a resolution of the redundant sources by contact substitutions and does not postulate acyclicity of the microscopic gauge complex.

## 2. A small cluster of the original completed product

We need the following property. Fix a list of original labels and test its joint product in a ball of radius $C s$ about $z$, where $0<s\ll1$. Take translates of a fixed smooth shape in scaled coordinates, with prefactor at most $s^{-D}$ for fixed $D$, or bounded sets of those shapes with the finitely many norms used below. For any $p>0$ the evaluation beside fixed separated smooth fields $W$ outside a fixed larger ball about $z$ is, up to $O(s^p)$, given by a finite sum of **single local fields at $z$**. Their coefficients are independent of $W$ and of translations of this cluster. The fields and their tops can depend on the input list, $D$ and $p$. Use the untwisted evaluation for this step. Fixed exterior supports and $z$ range over bounded sets with fixed margins. No separation **within** the original product is assumed.

Here are details distinguishing this assertion from an expansion only at separated points. First take a single interacting factor. Use $q=q(s)$, $M=M_{0,q}$ as in Unequal internal distances (4). Consider a product of bumps at that scale. At $l\ge q$ the actual internal multi-mark arrays, **after** their nonconstant diagonal subtractions, have the bounds
$$
                  |G_l(J)|\le C M^{B_0} M_{q,l}^{C_J}
                         \quad(\varnothing\ne J\subset I).         \tag{3}
$$
At $q$ the same bound with $M_{q,l}=1$ holds in total norm after increasing $B_0$. The scalar numbers at $q$ after the prescribed subtractions are also bounded by $C M^{B_0}$. Crucially $B_0$ can be fixed **before** the order of local expansion below.

For (3) use (6) and section 5 of Local columns, with $M_l^{w_J-4+\delta}$ on the fixed list and the indicated finite profile norms. Those norms cost powers of $M$ depending only on the original list and $D$, since $a_q/s$ is subpower. The diameters of the profiles for the root sums at $q$ are $O(a_q)$, and a spare cover unit pays for the accessible roots as in Completed products (3). For a scalar of $J$ a potentially divergent fine-scale sum must use the Taylor-subtracted increments of Local columns section 5. After summing roots their tails are bounded by a polynomial in the profile norms times a convergent sum of negative powers of $M_l$, by the gain $\rho_l^{w_J+1}$ for $w_J\ge0$ and the negative power otherwise. The singleton subtraction leaves the sum below $q$ controlled by the linear transport. For a multi-mark Taylor term from the levels **below** $q$, any compensation carried along with the numbers at $q$ has only a finite sum of terms with polynomial bounds in $M_l$ times the same fixed profile norms. The fixed compact supports and the spare cover also give this bound for the root sums, independent of the period. Even a factor $q+1$ is at most a fixed power of $M$. The final numerical correction of Positive products (8) is bounded by the connected moments of the already subtracted law on the compact translates. Their seminorms through (1) there have polynomial bounds of precisely this kind. This proves the assertion on the numbers. In particular absolute summation of **unsubtracted** scalar extractions through the ultraviolet is not being used.

Give each of the $|I|$ variables the weight $M^{-B_0-2}$, increasing $B_0$ for the finite sublists when necessary. Above $q$ include $M_{q,l}^{-C_3}$ per occurrence, with $C_3$ sufficiently large. Then the weighted single-cluster estimates of Unequal internal distances section 2 hold at $q$ and above it directly from (3). All internal multi-mark coefficients remain in the exponent and the exceptional packing until $q$. At $q$ apply exactly the merger of section 3 there. It is an identity of the **marked density** for all those internal coefficients. It requires bounds on them and on the numbers but no condition that different marks be on disjoint supports. The separation from the exterior marks is fixed, so mixed terms with those marks starting in the exponent across the gap vanish, and joins above $q$ have the spare cover bound as before. At the merger the new variable of the full set is propagated linearly, with the proper terms tracked in the other variables. The factors $M^{-B_0-2}$ are paid just once per original label in taking this coefficient.

For any expansion order $b$ use (10)–(13) there for the merged array. In the reflected filling the object in a cell is now an actual completed product minus its subtraction. The reflection and chessboard estimates apply to precisely these products by Positive products sections 3–4, with all scalar compensators. On a fixed bounded testing region one can use cells of side $3^a/2$ with fixed integer $a\ge0$ large enough to fit the entire region with a margin. Indeed in periods $3^i$, $i\ge a$, this gives an even number of cells on the circle and the faces can be taken at common link planes. The constant per cell may depend on $a$. Thus the fixed-distance argument gives a smooth output at scale $a_q$ with error at most
$$
               C_b\, M^{(B_0+2)|I|}\ s^{b+2/5}.                    \tag{4}
$$
The exponent in front of $b$ in the power of $s$ is independent of the fixed original weights. In this application $I$ is a finite list with arbitrary coincidences. The proof uses that the subtracted coefficients still have the same support rule on connected entries. An estimate only on original products with no internal coincident counterterms would not prove (4).

Replace the output bump by a field at $z$ using the moments in (20) of Unequal internal distances. Fixed-distance errors can be made smaller than (4). Then use the fixed separating probes to replace the possibly placement-dependent local combination by the measured projection, with at most the error (4). Its coefficients are translation independent by the prescription of Positive products (8). The component of top $u$ is bounded by $C_{b,\delta} M^{(B_0+2)|I|} s^{u-\delta}$ by (11) of Unequal internal distances, for any fixed $\delta>0$. We may enlarge $B_0$ once for numerical components. All these arguments extend to general scaled joint tests by Fourier expansion on a slightly larger fixed scaled box with product cutoffs. The frequency power needed in (3) and the scalar estimates is fixed by the original lists. No differentiations in those input tests of order depending on $b$ occur in the linear tuning after (3). Alternatively finite sums can first be used with the same bounds proportional to the corresponding product seminorms, and the measured projection is then continuous on the joint tests by the Fourier sum. This proves the asserted estimate by taking $b$ large.

In a Maxwell factor use the fixed Wick graph extensions, including the white fields if present. Pair the internal legs and keep the unpaired legs in joint Wick order. For computing the correlation with separated exterior labels, all contractions crossing to the exterior are smooth on the cluster. The numerical product on the internal graph is exactly its already extended distribution acting on the test times those exterior kernels. Indeed the recursive counterterms spanning the exterior gap vanish, and all internal derivatives act on the full residual test and kernels. This follows by the forest formula (3)–(5) of [Wick products](wick_products.md), applied with the external positions fixed. Taylor expand the remaining Wick slots around $z$ through an arbitrarily high order. Derivatives up to the fixed distribution order in the internal variables cost only a fixed loss in the Taylor gain. The remainder is therefore arbitrarily small in powers of $s$ for fixed smooth exterior tests, with local Wick coefficients of at most a fixed power growth independent of Taylor order. White legs must be paired internally for a nonzero result, because a crossing white kernel vanishes on separated tests. The surviving separated outputs can use the physical representatives.

Finally reorder in the untwisted product by factors. On a product of tests apply these estimates to each factor, choosing the precision to pay the fixed polynomial losses on the others. The local output at $z$ is then one of the mixed fields. Sum joint tests by the same Fourier argument. This proves the property at the start of the section. We only need approximate reproduction on fixed exterior probes and the ability to increase $p$ on a fixed input list, not an estimate uniform over all orders.


## 3. Determination of the block maps

For a singleton take (1). Suppose the one-output coefficients are known on all proper sublists, with the product identity (2) on those sublists beside any separated smooth one-factor word $W$. For the induction one may take these exterior labels among any fixed lifts of the separated physical basis. They span the physical spaces and separate arbitrary mixed field coordinates by products in the different factors. Set
$$
     D_I(f;W)=U(F_I)(f;W)-
           \sum_{\pi:\,|\pi|\ge2}\epsilon_\pi\,
                    T\left(\prod_{B\in\pi}P_B(F_B)\right)(f;W).     \tag{5}
$$
The product inside $T$ is a list of block outputs. The tests are first differentiated and restricted on the blocks, keeping multiplicities, exactly in the normal coordinates (3) of Mixed Ward identities with positive input multiplicities. In this comparison use the **untwisted** product. A derivative on a block is not integrated by parts through the other blocks.

To prove that $D_I$ is supported on the complete diagonal, it suffices to work locally where two of the active positions differ. Choose a coordinate with a strict gap after ordering that coordinate of the active points, and a parallel plane in the gap avoiding the finitely many exterior points. Work in slightly smaller open boxes so all these assignments are strict. A partition suffices for compact supports in this region, also for the exterior words. For tensor tests on the two sides, the original expectation is the reflection pairing of the two products in the **same** untwisted Hilbert space as $T$. For every axis this follows from the construction of [Connected groups (5)](connected_groups.md), the positive completion in each simple factor, and Mixed products (16). In Maxwell the same statement follows directly from the contraction expansion with only smooth cross kernels on opposite halves. The included white fields have no cross contraction and their internal distributions multiply the physical classes. This also proves that all the original labels with white slots have well-defined half-space classes. Positive and negative sides use the chosen reversing adjoint; the charge normalization does not enter this argument.

Each side has fewer active positions. Its vector for $U$ with its exterior words equals the vector with the expansion already obtained in $T$. Indeed pair with arbitrary separated opposite-side physical words, applying the induction assertion with those words included in the exterior. Such vectors are dense by completion. The statement for the other half uses the same argument or reversal. The lower coefficients respect reversal by uniqueness and equivariance of the two functionals. The product of the two expansions is precisely the partition sum in (5), since a block meeting both halves has vanishing diagonal jets. This proves the support assertion. Joint tests follow by the usual compact Fourier expansion, using the finite orders of both product systems. This use of Hilbert space avoids multiplying a small weak error on one cluster by potentially unbounded cutoff coefficients on another.

Write the supported distribution (5) as a sum of finitely many normal derivatives on its diagonal as in (4) of Mixed Ward identities. Its test order on the active arguments can be fixed independently of the exterior on separated boxes. For $T$ this is the criterion (4) in Mixed products. For the original simple marks use the **per-list test orders** from Local columns and Positive products (7), on the one active list. The exterior labels can use their own orders. In fact at large levels only separate groups have to be projected on their respective local lists, since their supports are disjoint. Their mixed arrays have the extra traversal estimate at the actual separation as in Local columns section 5, paying all fixed powers from the other lists. At the finitely many remaining steps use the numerical arrays without a new lift on the joint diagonal. No scalar Taylor subtraction that spans a fixed separation uses derivatives at an actual common point. These estimates also follow by using the different group orders before the Fourier sum in Positive products section 4. For Maxwell the order on the active list is that of its internal Wick distributions acting on smooth crossing kernels. Thus fixing the exterior supports at any positive distance may change constants and onsets, without increasing the needed active order.

Use the isolating tests (5) of Mixed Ward identities. By section 2 here the $U$ term can be approximated beside each fixed exterior by local fields at $z$, with error going to zero. For the other terms in (5) use the approximation (4) of Mixed products and the projection of Unequal internal distances, as in the proof of (4) of Mixed Ward identities. All the terms have some common finite output list at this requested precision. The measured coefficients converge exactly by the integrated finite left inverse argument in that proof. Explicitly, on the remaining jet $\alpha$ take a separating family $(g_j,W_j)$ and the matrix
$$
     M_{ju}=\int g_j(z)\,S(\phi_u(z)W_j)\,d^4z,\qquad
     d_{j,\alpha}=\lim_{s\to0}
       \int g_j(z)\,D_I(f_{s,z,\alpha};W_j)\,d^4z.                   \tag{6}
$$
Here $u$ indexes a basis of the corresponding finite space of mixed local fields. Choose the supports of $g_j$ at a fixed positive margin from their $W_j$. The limit on the right exists by the diagonal distribution and its finite order. The coefficient vector is $M_{\rm left}^{-1}d_{\cdot,\alpha}$ for any left inverse of $M$. This also covers the empty exterior used for the numerical output. Define $P_I$ by these coefficients. Its equality beside **every** separated exterior follows by the approximations with those same fields at (6), independently of the left inverse. This proves the induction. The same separated measurements prove uniqueness, and hence the common covariance of the block coefficients used above. If a list contains a passive identity integrated separately, keep only its singleton block. This convention is consistent by multilinearity and the product identity.

The result has been proved for the untwisted functional. For a product in a half-space its $U$ and $TP$ classes agree by pairing with separated words on the other side. Each sector form on such a product is obtained by its specified bounded multiplier on those **same** classes, after a common translation into the open half-space. This is proved for $U$ by [Vacuum multipliers](vacuum_multipliers.md) and (3) of Connected groups and for $T$ by the separated approximation of Mixed products with (16) there. Thus the coefficients already obtained work for each allowed multiplier and for the full state, even if a sector numerator on the empty product vanishes. One can take disjoint exterior words on the same side as well. This proves the middle assertion of (2).

## 4. Intertwining and the physical change of coordinates

The partition formula defines a coalgebra map, since splitting its outputs is equivalent to splitting the initial list with each block entirely on one side and forming the partition independently there. Consider one of the global generators $X$. In addition to the original master identity we need its form **beside an exterior**. For $U$ it is
$$
          U(r^U_X F;W)=-(-1)^{|X||F|} U(F;X W).                    \tag{7}
$$
Use the global Ward identity of Connected groups with all these inputs, first in the untwisted vacuum. No contact spans a separated exterior position, so its transformation is the physical single-label one. In particular a white-field term on an exterior Maxwell slot is separated null, and the physical derivative acts on the exterior in its own support. The equations of the original source lists are on their representatives; an output on an exterior slot can be replaced by the chosen representative because the difference is null beside separated products. This follows by the single-letter class or by (1) of Equation contacts there. For $T$ use (8) of Mixed Ward identities. Subtracting the two identities gives
$$
                         T((P r_X^U-r_X P)F;W)=0.                  \tag{8}
$$
The difference is a coderivation along $P$, since each individual term is one. At the first multiplicity where a one-output coefficient could differ, every multi-output coefficient agrees by induction. Indeed its expression uses one changed block and unchanged $P$ on the others, with exactly the unshuffle signs. Normal derivatives compose in the directions (3) of Mixed Ward identities because the new multiplicity is the sum on the block. This applies also to the old $r^U_X$, which uses the same convention on its initial inputs. Thus only an ordinary finite normal jet on the total diagonal is left in (8). The probes in (6) and independent normal test jets show that this coefficient vanishes. This proves the last assertion of (2) as an equality of lists.

Let $V_{\rm one}=\operatorname{im}\rho$ and choose a homogeneous complement $V_\times$ in $V$ and a section $j:V_{\rm one}\to B_{\rm in}$. Use one common integrated identity. The one-factor physical representatives and mixed tensors give such a splitting directly, and it can respect the common compact coordinate symmetries. Define the block coefficients of a coalgebra self-map $B$ of $\mathscr S(V)$ by
$$
      B_1=1,\qquad
      B_I=P_I\circ j^{\otimes I}\quad (|I|\ge2,\ \text{all slots in } V_{\rm one}),
      \qquad B_I=0\quad\text{otherwise for }|I|\ge2 .               \tag{9}
$$
This convention on mixed slots is one choice. $B-1$ strictly decreases length, so the inverse is a finite geometric sum on every input. It is a coalgebra map since $B$ is one. Its outputs are again finite on normal test jets by (3) there. Put
$$
   T^\sharp=T B,\qquad r^\sharp_X=B^{-1}r_X B,\qquad
                         P^\sharp=B^{-1}P.                          \tag{10}
$$
The prescribed product on the chosen representatives is $T^\sharp=U\circ\mathscr S(j)$ on the one-factor lists. On all the other original labels
$$
              U=T^\sharp P^\sharp,\qquad
                       r^\sharp_X P^\sharp=P^\sharp r_X^U .          \tag{11}
$$
In particular $P^\sharp\mathscr S(j)$ is the identity on lists of one-factor representatives. A list containing a null equation or an auxiliary component can map to a nonzero contact even when its unary image vanishes. Restriction to one factor in (6) reads exactly these **original** contacts, by uniqueness. For example a white pair can have a nonzero scalar image. This is not an instruction to discard the equation variables before transformation.

The product $T^\sharp$ has the same separated fields and preserves positive reflection in the two physical states. Indeed $B$ factors across disjoint halves and commutes with reversal for a compatible section, so the Gram form is pulled back by $B$. The positive-space image is unchanged since $B$ has the indicated inverse. This construction preserves the common signed coordinate symmetries. Continuous spin covariance **of a specified coincident prescription** is only asserted if the corresponding choices in both original and new products have it. Nothing in the argument changes the full covariance of the physical separated fields.


## 5. Canonical lift, including the finite quantum equation

On formal sources the map $B$ is substitution of the Taylor series with coefficients $B_I$ and factorial denominators on even points (odd coordinates use the Koszul pairing). Denote this source map by $b$. It leaves the same two commuting ghost spinors and the translation ghost unchanged. With $b^*$ denoting pullback and $s$ the derivation of (12) in Mixed Ward identities,
$$
             W^\sharp=b^*W,\qquad
             s^\sharp b^*=b^*s,\qquad W=\log Z.                    \tag{12}
$$
Here one uses the coalgebra property for the logarithm and the definition of the contragredient derivation for the second equality. This proves the classical source relation without use of an infinite-dimensional determinant.

More concretely take finite source actions of the kind in [Finite source actions](finite_source_bv.md) sections 1–2. Use common spaces for the two systems, closed on the requested range of multiplicities $m$ and steps $k$ under the generator outputs and under all substitutions of $B,B^{-1}$. They exist by taking increasing lexicographic order of $(k,m)$. A generator needs only entries of smaller step, and a nonlinear substitution uses smaller multiplicities at the same or smaller step. At each pair one takes only finitely many spans of finite collections of new jets. This includes a prescribed finite set of tests. Consequently the evaluations at $(u,v)$ there intertwine both the generator operations and the change of coordinates, with the change using zero step increment. The induced ordinary polynomial map on the free coordinates at finite bidegrees has the form
$$
                    Q^a=q^a+G^a(q^{\rm earlier}) .                 \tag{13}
$$
Its inverse is triangular and its Berezinian is one, with all diagonal blocks identities. This is an assertion on the physical section. It does not refer to a Berezinian of $\rho$.

For clarity here is the odd cotangent lift in the left convention of [BV (1)](bv.md). Factor the point transformation into shears in **decreasing** target order, so the lower input coordinates in a shear still have their original values. For one shear on a set of target indices $a$ put
$$
          K=-\sum_a G^a(q)q_a^*, \qquad
                \mathcal C_K=\exp((K,\,\cdot\,)).
$$
$K$ is odd. It gives
$$
     \mathcal C_K q^a=q^a+G^a,\qquad
     \mathcal C_K q_i^*=q_i^*-\sum_a(\partial_i^L G^a)q_a^* ,
                                                                  \tag{14}
$$
with all remaining coordinates unchanged. The expression for the antifields uses the displayed order, including for odd $q^i$. To check it, $(q_i^*,q^j)=-\delta_i^j$, and $(K,q_i^*)=\partial_i^L K$ for an odd Hamiltonian. The second bracket on each of these coordinate images vanishes because $G$ uses no target coordinate. Each shear is canonical by Jacobi and commutes with the flat $\Delta$ since $\Delta K=0$. Compositions give the cotangent pullback $\mathcal C_b$. It has triangular unit Berezinian also on the combined coordinate space. The ghost cotangents do not change.

Let $S_f$ be the finite source action for $T$ and any fixed coefficient combination of $W$ as in (7) there. Its pullback is precisely $S_f^\sharp$ with the corresponding coefficient combination of $W^\sharp$. In fact the part linear in antifields remains linear, and its bracket on base coordinates is fixed by (12), hence is the unique lift with the sign $(-1)^{|q^i|}$ of BV (2). We obtain
$$
       \mathcal C_b S_f=S_f^\sharp,\qquad
          (S_f^\sharp,S_f^\sharp)=0,\qquad
               \Delta\exp(S_f^\sharp/\hbar)=0.                     \tag{15}
$$
Equation (11) is a different, possibly rank-deficient, substitution. It gives pullback of the connected functional and intertwining of the **base** derivations of the original full lists. Those lists have their own finite source actions. There is no inverse-transpose formula on the kernel and no step here that would divide by an Euler or ghost determinant.

## 6. Scope

The comparison uses the originally renormalized products and charges in their asserted physical domain. In particular, it treats a redundant derivative input by its own polarized test before reducing it, and the corrected numerical term is fixed by (6) together with the other measurements. The results are statements about the coefficient functions **after the indicated limits**. They do not identify an inverse on microscopic auxiliary or gauge variables, or improve an estimate on separately marked bare contact columns. The folded action and choices of coupling and subsequences are the same as in Connected groups. A new interacting SQCD estimate cannot be obtained by regarding its Yukawa vertex as an external product of independent pure factors.
