# A rigidity theorem for separated multiplication on relative SU(2) jets

We ask which extra hypothesis beyond the perturbative charge controls the product. There is an algebraic answer if spectator letters are translated **before** projecting to a local coefficient. The translation is essential. A finite number of selected letters at separated points need not give a finite-order differential operator at coincidence.

Use [the charge](quantum-q.md), [relative.md](../overlap_quantum_supercharge_rigidity_20261229/relative.md), [rigidity.md](../overlap_quantum_supercharge_rigidity_20261229/rigidity.md) and [descent.md](../overlap_quantum_supercharge_rigidity_20261229/descent.md). We use the algebraic vanishing argument in rigidity.md §4 with a completed coefficient module below. All algebras and maps are formal. No assumption about a continuum kernel is built into the theorem.

## 1. The class of maps

Write $A$ for the colour invariants in the supercommutative polynomial algebra on even jets and positive ghost jets, $\widehat A$ for completion in the output grade $N$. The tree differential is $\delta$, and $d=\delta+\sum_{j>0} h^j q_j$ is the square-zero fan family. Extend it continuously to the output. Fix two **distinct** points $s_1,s_2$ of the holomorphic plane. Let $t_i$ send each jet to its Taylor expansion at $s_i$ about the origin, also on individual letters. No zero ghost is needed. The tree product is
\[
                       M_0(a,b)=t_1(a)t_2(b).
\]

At a given perturbative order allow the following operations. Select $m_i$ letters from input $i$, apply a multilinear kernel to the selected jets with values in the completed output, and multiply by the translated remaining letters. Sum over selections with the exterior signs and the symmetric multiplicities. The kernel may depend on arbitrary jet indices and has no continuity requirement on the polynomial inputs. It is equivariant for **simultaneous** colour rotations. Take a finite sum with bounded $m=m_1+m_2$. The change $p$ of total letter count is fixed, so the kernel has $l=m+p$ output letters. Only the restrictions to independent invariant inputs are retained. Bounds on $m$ can depend on perturbative order. We call $m$ the order before translation. The coefficient of $h^j$ in a product has $p=-j$ and ghost change zero.

**Theorem.** A bilinear map $M=M_0+\sum_{j>0}h^j M_j$ in this class exists with
\[
                dM=M d_\otimes .                                      \tag{1}
\]
Any two such maps are related by a bilinear chain homotopy in the same class, starting at order $h$. At each order $j$ the homotopy has ghost change $-1$ and $p=-j-1$. The theorem holds through any fixed order as well. In particular all such prescriptions give the same cohomology product on projection to $N_{\rm out}=N_1+N_2$ with these fixed positions. No uniqueness of a raw contact coefficient on chains is claimed.

Here and below the tensor differential includes its Koszul sign. Since $d$ preserves $N$, the projection statement follows by projecting the homotopy itself. If only two perturbative orders are available this gives equality modulo $h^3$ before any specialization.

## 2. Vanishing for fewer output letters

For an operation $F$ write $\partial_0 F=\delta F-(-1)^{|F|}F\delta_\otimes$. We prove that on the indicated operations, for $p<0$,
\[
                  \partial_0 F=0\quad\Longrightarrow\quad
                         F=\partial_0 H.                             \tag{2}
\]
The primitive has shift $p-1$ and order at most the order of $F$. This requires the independent invariance of the inputs to be treated twice, although there is a single output field.

### 2.1. The symbol quotient

Filter by total order. Use both sets of formal momentum slots for selecting letters and one set of output jets. For each input and colour generator $a$, let $\tau_{ia}$ be the linear momentum symbol of the infinitesimal colour action on that input followed by $t_i$. Thus on a letter $v$ it is $t_i(T_a v)$. At top order composition on the input with $T_a$ multiplies the symbol by $\tau_{ia}$. The symbols on invariant inputs are the simultaneous invariants modulo the six $\tau$'s.

Here are details of this quotient. First set both positions equal to the origin. On three fixed even jets $x_1,x_2,x_3$ the six equations on the two sets of momenta say that each annihilates the tangent to the same rotation orbit. If the infinitesimal stabilizer has dimension $e$, their common fibre has dimension $12+2e$. For the three-dimensional adjoint of $\mathfrak{sl}_2$ the open stratum has $e=0$. The nonzero rank-one triples have dimension five and $e=1$, and the zero triple has $e=3$. Hence the dimensions of these three parts are $21,19,18$. This proves that the equations form a complete intersection with a dense irreducible open vector bundle. It is smooth there by the momentum derivatives. Consequently the quotient is a domain, and the determinant $\Delta$ of the frame is regular on it. The same conclusions about Koszul exactness in positive degree and regularity of $\Delta$ follow on all symbols by filtering by the number of other output letters as in relative.md Lemma 3. This filtration is finite at fixed output length. Only regularity of the determinant is asserted on the enlarged quotient, which also has odd variables.

For nonzero positions a single grading on all momenta needs care. Assign to a coefficient with input order $I$ and output order $J$ the integer $J-I$. In a Koszul differential at zero positions an inserted slot of index $K$ consumes the input of that index and produces the identical output index. A translated term gains a strictly positive integer. Although $J-I$ has no common lower bound over all inputs, it is bounded below at each input. To justify the lift without assuming any uniform pole bound, use the finite-frame filtration instead. Split off the three frame momenta in each copy. Filter by the number of **other input momenta**. The differential inserting a nonframe momentum raises that number by one and all steps have a fixed finite total slot budget (including Koszul generators). The associated differential is the Koszul differential of the six frame equations with coefficients $t_i x_j$. Now the input frame momenta have bounded derivative indices. For this associated differential the grading $J-I_{\rm frame}$ is uniformly bounded below. Its initial equations are the identical-frame equations above, extended by arbitrary other outputs. Exactness lifts recursively in increasing degree, including the injectivity test with the additional determinant factors $t_1\Delta,t_2\Delta$ separately. Each recursion is convergent in output degree. Returning through the finite filtration proves positive Koszul exactness and regularity of each translated determinant on the quotient for the full symbols.

Finally, if a top symbol acts by zero on invariants, the alternating subset test of relative.md Lemma 4, separately in each argument and with spectator multiplication by $t_i$, makes it vanish on differentials of invariants in every slot. In each input frame the Gram differentials span the annihilator of rotations after inverting $\Delta$. Dot products with the frame allow inclusion of every other variable. More explicitly, the variation of an invertible frame matrix $X$ has vertical part $X^{-t}\operatorname{skew}(X^t dX)$ for the Gram splitting, and the zero Gram variations are precisely $\Omega X$ with $\Omega$ skew. One may instead use the vertical projection $\operatorname{skew}(dX X^{-1})X$. Thus there are three forms dual to the rotations with fixed frame denominators. Splitting each differential into invariant and vertical parts expresses the symbol in the ideal of the six $\tau$'s after multiplying by bounded powers of both translated determinants. Regularity removes these powers. Lifting the factors of the $\tau$'s gives actual operators with a rotation on the corresponding input, which vanish there. This lowers order and proves the asserted symbol quotient. All choices can be projected to simultaneous colour invariants, coefficientwise in the jet grading.

### 2.2. The differential and the completed coefficient module

Use $L=\mathfrak{sl}_2\otimes\mathbb C[z_1,z_2,\theta]$, $\theta$ odd, and $L_+$ the kernel of evaluation at the origin with $\theta=0$. At slot $a$ belonging to input $i$, take the completed adjoint module
\[
        V_a=\mathfrak{sl}_2\otimes\mathbb C[[u_{a1},u_{a2}]][\theta_a],
 \qquad f\cdot v=[f(s_i+u_a,\theta_a),v].
\]
Take the completed tensor product over all the slots, with one parity reversal per slot, then symmetric powers separately within each group. Write $V$ for this module. The complex of simultaneous invariant symbols at these orders, with $l$ outputs, computes $H^l(L,\mathfrak g;V)$.

We give the identification because translating the spectators affects the coefficient representation. First use raw slots with the constant even part of $V_a$ removed. They are stable under brackets with the whole module of series. With factorial Taylor indexing the dual to a positive ghost jet or an even jet is exactly one such slot after parity reversal. Outputs are cochains of $L_+$, completed since the values on each tuple of polynomial currents are arbitrary series in the input indices. For a slot kept active, the tree bracket against the translated unused daughter of a split letter multiplies its dual series by $f(s_i+u_a,\theta_a)$ in the adjoint representation. To see the constant term in this rule, use the tree variation of a translated positive letter. Its difference from the translation of the reduced tree variation is the infinitesimal rotation with parameter the positive ghost series at $s_i$. The same holds for an even letter. In a word the corresponding rotation of all spectators can be moved onto the selected slots with opposite sign by invariance of that input. This supplies the missing constant action on those slots. Equivalently evaluate a polynomial current $f$ on the selected letter and expand
\[
   f(s_i+u,\theta)=f(s_i,0)+\big(f(s_i+u,\theta)-f(s_i,0)\big).
\]
The second term is the split with a positive unused daughter, the first is the spectator correction. The output tree term brackets two cochain arguments. These are exactly the coefficient and bracket terms of the Chevalley–Eilenberg differential with the graded signs. If both daughters are selected the order drops. This also proves preservation of the order filtration on independent invariant inputs.

To restore all slots, include their constant even parts. After parity reversal these are exterior frame generators, one copy of $\mathfrak g$ for each group in the symmetric power expansion. Filter the cochain complex by the number of raw slots and output letters so the first differential is the replacement of one such constant $a$ by
\[
                   f\longmapsto [f(s_i+u,\theta)-f(s_i,0),a].
\]
Indeed this term increases both the raw slot count and the cochain degree by one. The remaining differential raises only cochain degree. One can filter by cochain degree minus raw slot count. The displayed replacement is precisely the Koszul differential for the $\tau_{ia}$, up to the uniform choice of sign on the exterior generators. By §2.1 only exterior degree zero survives, with the quotient there. The remaining differential is the one just computed. All filtrations in a given cochain degree have finite length. Colour invariants are exact on these products of finite-dimensional coefficient spaces by compact averaging. This proves the identification.

These arguments also work for operations vanishing if either input is the unit. In order zero there are none, and in positive order one keeps only groups $m_1,m_2>0$. To see this, remove terms involving just one input by testing the other on the unit and multiplying the result by its translated spectator factor. Such terms vanish on invariant inputs for a normalized operation. The symbol proof works at each pair of orders separately. Each primitive with both orders positive vanishes on a unit argument, and the differential preserves this property.

### 2.3. Why the completion causes no loss of vanishing

Before the two symmetrizations, the coefficient module is obtained from $L^{\otimes m}$ by base change from the polynomial ring $O$ in the $m$ positions to its completion at the tuple of assigned positions. This completion is flat over $O$ by Noetherian completion after localization. Use the filtration by collision strata of rigidity.md Lemma 2, tensoring its complexes with this flat module **before** applying the cochain functor. No interchange of cohomology with an infinite product or with completion is required. A localization for a partition $\pi$ still has the separating linear differences invertible. Proposition 1 there applies to arbitrary such coefficient modules. Thus the same lower bound on absolute cohomological degree is
\[
                  2(m-|\pi|)+\#\{\text{singleton blocks}\}\ \ge m .
\]
The lowest nonzero relative group would survive in absolute cohomology by the split-extension argument of relative.md Lemma 5. This argument applies here since the colour representations at each fixed tensor and cochain length are products of a bounded set of finite types. Symmetrizations are direct summands. Hence the symbol cohomology vanishes for $l<m$. At the top order of $F$ in (2), $l=m+p<m$. Subtract the differential of a lift of a symbol primitive and descend in order. A closed symbol with no outputs at all must be zero. This proves (2), preserving the specified ghost grading by homogeneous projection.

## 3. Applying the vanishing

For a homogeneous cochain write $\partial F=dF-(-1)^{|F|}F d_\otimes$. Every coefficient of $\partial$ preserves finite order before translation. Indeed for $q_j$ acting on the output, only up to $j+1$ new spectators can be selected. A fan on an input likewise only enlarges the selection by finitely many slots. Output series converge coefficientwise since $q_j$ preserves $N$. The tree product is closed at order zero, since the extra rotations on the two translated factors annihilate invariants separately.

At order one use the chart primitive in descent.md (2)–(3) with the sign of its Proposition 5, **before** taking a constant term. Use either nonzero component of $s_1-s_2$. For differentiated inputs differentiate the separated kernel in the individual positions. The primitive uses two letters and lowers their number by one. Its output ghost, when present, is differentiated. The absolute tree identity restricts to invariant inputs since all zero-ghost rotations cancel. This gives (1) through order one in the chosen fan normalization.

At order $j\ge2$ the first remaining defect in (1) is $\partial_0$-closed since $\partial^2=0$. Its letter shift is $1-j<0$, so (2) removes it. This proves existence by induction. To compare two solutions, after subtraction of previous homotopies the first difference has shift $-j<0$ for every $j\ge1$. Apply (2) again, subtract the full $\partial$ of that primitive and continue. All series terminate on fixed input words for the specified ghost changes, since each step decreases the number of even letters by the perturbative order. This proves the theorem.

## 4. The physical test this makes possible

Fix a common charge basis. If two candidate products have separated lifts as in §1 through order two, their outputs on the corrected $X,X$ differ through that order by a $d$-boundary after projection to the indicated grade. One may also project to the rotation scalar. By [the detector](detector.md) the difference then has zero $h^2$ coefficient under $F_h$. The same holds on $S,C_4$. This is an implication on closed inputs including the corrections to their representatives. It does not amount to an assertion that an arbitrary projection of a coincident map has a separated lift.

For an application to the actual sphere one needs a controlled expansion through second order in the common charge coordinates. Its relevant projection should be that of such a separated lift or a normalized average of them, with an error $o(|h|^2)$ under the detector. [The separated square](separated-square.md) evaluates the $X,X$ reference directly in this class. That single channel suffices for the weight-four implication under the other physical hypotheses. A charge equivalence without a rate does not imply either assertion. Contact terms in a raw local product need not admit the lifts. The point of the theorem is that **if** the two separated descriptions satisfy the chain identities and the finite-selection hypothesis, comparing their individual two-loop integrals is unnecessary.
