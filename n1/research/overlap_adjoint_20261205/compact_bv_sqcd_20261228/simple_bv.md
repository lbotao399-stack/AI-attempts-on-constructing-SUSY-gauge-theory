# Global supersymmetry ghosts with all the interacting equation contacts

## 1. Statement

Work on the **same** selected limit as [Completed products](simple_completion.md) with its zero-energy hypothesis. Use [Equation contacts](simple_contacts.md), the charge normalization $a>0$ of [Charges](simple_charges.md) and the parent proof of [Ward sections 1–4](../overlap_full_action_ward_dec26.md) at the revision in Start. We prove a source master equation on all completed products for the simple groups in this construction. Its higher operations include numerical contacts. A second result in [Finite source actions](finite_source_bv.md) gives genuine finite-dimensional quantum master equations encoding any requested finite set of these coefficients.

The fields in this paper are physical, with gauge-invariant color contractions. Gauge ghosts at the microscopic level remain those of [the weighted gauge BV action](bv.md) and [Centered BV](centered_bv.md). No inverse gauge-fixing determinant or gauge-ghost expectation is introduced in passing to the physical coefficients. The claim here is conditional on the indicated estimates for interacting **pure** theories. In particular it does not follow by setting a lattice master defect to zero.

## 2. Divergence and plateau

Use centered field labels at arbitrary finite tops $\Delta_i$, including the independent polynomial coordinates and their derivative coordinates. Include the null labels as inputs. For every $m\ge1$ allow a copy of the label space with that positive integer multiplicity. The spin signs are on the labels, independently of this multiplicity, which records how many original arguments a position represents. An even integrated unit at each multiplicity is also allowed. Operations incident to this unit vanish, including the unary ones. Use the same conventions when a numerical output is produced. An unconsumed unit integrates its profile before evaluation of a product.

For derivatives of an input in $T$ use its profile derivative on the **full** joint test before restriction, including at a coincidence. Take a list $I$ and define enclosing operations $X=\mathsf q_\alpha,\bar{\mathsf q}_{\dot\beta},\mathsf p_\nu$ on $E=T(F_I)(\Phi)$ by the corresponding current $J,\bar J,\Theta_{\cdot\nu}$ tested on $\partial_\mu h$ with $h=1$ near the active projections of $\operatorname{supp}\Phi$. Use $s_X=1/2$ for the odd operations and $1$ for translation. The divergence **test** label $V_X$, namely the sum of the current labels on those derivatives, is centered, has top $4+s_X$ and is separated null by conservation. It therefore has the full identity of Equation contacts (1), with position 0 the test of the current and fields $F_i$ the others. For any smooth $h$ we have the contact formula
$$
       T(V_X,F_I)(h\otimes\Phi)
          =\sum_{\varnothing\ne A\subset I}\epsilon(A,I\setminus A)
              T(C_{0A},F_{I\setminus A})(h\otimes\Phi).             \tag{1}
$$
As throughout these equations are tested beside admissible separated exteriors. The normal derivative order plus output weight on $\{0\}\cup A$ is at most
$$
                   w_A+s_X,\qquad
                     w_A=4+\sum_{i\in A}(\Delta_i-4).
$$
The left side is a **completed** insertion. In particular a local current profile that varies at a collision is covered by (1).

Use normal coordinates with the current position relative to the weighted center $y$ of $A$, and within $A$ the directions $d_i^A$ of Equation contacts (12). Together with the common derivative they are invertible coordinates after dropping one redundant direction per axis. This follows also by expressing $\partial_{x_i}$, $i\in A$, as
$$
      d_i^A+\frac{m_i}{m_A}
                  \big((\partial_{x_0}+D_A)-\partial_{x_0}\big).
$$
The common derivatives are tangential derivatives of the output. Use the triangular reduction of Equation contacts section 6 when changing coordinates. Keep all derivatives with respect to $x_0-y$ for a general $h$. For the plateau only the terms with **zero** such derivatives survive. Denote the resulting one-output rule by $R_X(F_A)$, with output multiplicity $m_A$. Then
$$
    X E=\sum_{\varnothing\ne A\subset I}\epsilon(A,I\setminus A)
                       T(R_X(F_A),F_{I\setminus A})(\Phi).           \tag{2}
$$
Indeed the field in $V_X$ now has its differentiated support a positive distance from the active positions, so the left side of (1) factors. The current part of (1) is accounted for exactly once in (2). A Taylor coefficient with one current-profile derivative need not be readable at all in (2).

There is a uniqueness principle for (2), for any fixed bounds on order. Suppose a rule of that form is zero on all lists beside separated **physical** exteriors. At a singleton its output is a centered class plus possibly a number. Both are determined by those tests. At a larger set remove the zero proper outputs by induction, and use the normal-jet tests of Equation contacts (11) at its complete diagonal. This proves coefficientwise vanishing. Multiplicities only change the basis of these jets. Thus identifications from physical exteriors apply also in (2) beside the permitted measured exteriors once both sides have been written by the same prescription.

## 3. Translation including all higher operations

Let $\mathcal D_\nu E$ denote the plus common derivative of the joint test in $E$. By Completed products (7) the enclosing translation on $E$ is $-\mathcal D_\nu E$ beside all physical exteriors. To use this in the uniqueness principle, differentiate one input test in its original coordinates. Resolve that derivative label through its increased top into its centered representative and a separated null. The former is the corresponding singleton output. Use Equation contacts (1) on the null with the other positions. The terms resulting on $A$ containing that input have degree at most $w_A+1$. Move the input to the front within $A$, with the corresponding internal sign, and sum over all possible differentiated inputs in $A$. There is no derivative contribution of an integrated identity. This gives a one-output rule $R_{\mathcal D_\nu}$, purely in terms of the separated derivative map and the contact reductions. Uniqueness gives
$$
                       R_{\mathsf p_\nu}=-R_{\mathcal D_\nu}         \tag{3}
$$
at every subset with all its derivatives and numbers. This proves the insertions agree also beside the prescribed measured exteriors, without translating a discontinuous observation. The unary action is the physical derivative. In general the change of a derivative label to the chosen representative inside $T$ involves more than that unary map.

For two enclosing odd fluxes the cutoff for the outer current can be subtracted on a smaller ball enclosing just $E$. Use nested plateaux supported outside the external projections, with common margins. The difference encloses precisely the middle current. The sign when the two odd shells pass each other cancels the sign of the inner cutoff subtraction, yielding the anticommutator on $E$. By (2) at a single field the transformation of the middle current is its local action from Flux (9) and Trace, with zero number by Charges (1). For a mixed pair the improvements have zero flux by antisymmetry against the cutoff Hessian. The same-chirality transformed currents are improvements as well. Thus on all these insertions the only nonzero bracket is
$$
             \{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\beta}\}E
                    =a\sum_\nu t^\nu_{\alpha\dot\beta}
                                        \mathsf p_\nu E.             \tag{4}
$$
The constant translations commute with one another by (3) and with the odd operations by the differentiated shell calculation. In the latter the leftover term is a conserved current on $\partial_\mu\partial_\nu h$ with $\partial_\nu h$ vanishing near the active sets. In the presence of measured exteriors only enclosing actions have been used.

## 4. A graded algebra on source lists

Take the symmetric tensor coalgebra on the graded source slots, initially on finite lists of compactly supported smooth profiles and their tensor products. Use the unshuffle coproduct. Include the integrated units as formal slots rather than dropping an output of degree zero. Set
$$
  r_X(F_I)=
       \sum_{\varnothing\ne A\subset I}\epsilon(A,I\setminus A)\,
                R_X(F_A)\odot F_{I\setminus A}.                      \tag{5}
$$
The normal derivative applies to the whole incident test. On tensor tests it is a finite combination of derivatives and pointwise multiplications of the profiles, or their integral for a number. All compositions in this paragraph act on tensor tests and then extend by continuity to joint tests of fixed finite order. Derivatives on unchanged positions commute with every restriction or integration on the incident set. The multiplicity carried by a merged entry fixes its derivatives at all later mergers.

The map (5) is a coderivation. In a coproduct its one output lies on one or the other side, so the incident set travels entirely on that side. This gives precisely the two signed terms in the coderivation rule. On taking a graded commutator the two contributions from disjoint sets cancel. For instance for two odd operations on blocks of input parities $b,c$, ordering the outputs of the second block and then the first gives respective extra signs $(-1)^c$ and $(-1)^{c+1}$ relative to the common unshuffle. This remains true for a numerical output, whose output parity then is even. In the remaining terms the outer operation sees the merged inner entry. Their one-output coefficient in order $X$ after $Y$ is
$$
   K_{XY}(F_A)=\sum_{\varnothing\ne B\subset A}
           \epsilon(B,A\setminus B)
                       R_X\big(R_Y(F_B),F_{A\setminus B}\big),        \tag{6}
$$
with zero for a numerical inner output. Its order bound is $w_A+s_X+s_Y$, by (12) of Equation contacts and the addition of the weight budgets.

For the evaluation of a composition one can take the outer current first as an exterior in (2), then use (2) again. The operations on the right have supports within the original active projections. By (3)–(4) and the uniqueness principle, the graded commutator of (6) equals the one-output coefficient for the bracket. Thus as **list** operations,
$$
    \{r_{\mathsf q_\alpha},r_{\bar{\mathsf q}_{\dot\beta}}\}
          =a t^\nu_{\alpha\dot\beta}r_{\mathsf p_\nu},\qquad
       \{r_{\mathsf q},r_{\mathsf q}\}
             =\{r_{\bar{\mathsf q}},r_{\bar{\mathsf q}}\}=0,\qquad
                         [r_{\mathsf p},r_X]=0.                      \tag{7}
$$
The passage from evaluations to lists here relies on using the fixed complements for **outputs**. A vanishing bare test on an unspecified space of representatives would not justify it.

## 5. Master equation

Let $Z$ have constant coefficient one and multilinear coefficients $\omega_\infty(T(F_I))$, symmetric in the graded sense. Use the dual of the above unshuffle coproduct with the Koszul tensor pairing. Thus the usual Taylor series on an even point has a factor $1/n!$ on the term with $n$ entries. Formal even points allow odd coefficients in an auxiliary exterior algebra. In the algebra of these formal functions define
$$
 L_X F=-(-1)^{|X||F|}F\circ r_X .
$$
The coderivation rule gives the derivation rule for $L_X$, and the two transpositions give $[L_X,L_Y\}=L_{[X,Y\}}$. Take two independent **commuting** Weyl ghosts $x^\alpha,y^{\dot\beta}$, and four odd translation ghosts $\tau^\nu$, all of ghost number one. Let
$$
 \begin{split}
    s &= x^\alpha L_{\mathsf q_\alpha}
        +y^{\dot\beta}L_{\bar{\mathsf q}_{\dot\beta}}
        +\tau^\nu L_{\mathsf p_\nu}
        -a\, x^\alpha t^\nu_{\alpha\dot\beta} y^{\dot\beta}
                                              \partial^L_{\tau^\nu},\\
    W&=\log Z,\qquad
    S=W+\sum_i(-1)^{p_i} j_i^*\, s j^i .                           \tag{8}
 \end{split}
$$
Here $j$ includes the source coordinates, units and ghosts, $p_i=|j^i|$, and $t^\nu=(\gamma_\nu C^{-1})_{+\,-}$ in the convention of Charges. The parity and ghost number of an antifield are the shifted opposite ones. In the square, the coefficient of $L_{\mathsf p_\nu}$ from the two odd transformations is $a\,x^\alpha t^\nu_{\alpha\dot\beta}y^{\dot\beta}$. The ghost derivative cancels it once. All remaining terms cancel by (7) and the odd translation ghosts. In particular we retain the full polynomial ring in the two spinors.

By (2) and Completed products (8), $Z\circ r_X=0$. The action on an integrated unit is zero also when it is accompanied by active entries, since the surviving terms are exactly the terms on the latter multiplied by its integral. By the derivation rule we conclude
$$
       s^2=0,\qquad sW=0,\qquad
                \tfrac12(S,S)=sW-\sum_i j_i^*s^2 j^i=0.           \tag{9}
$$
Use the [cotangent convention](bv.md#1-conventions-density-and-gauge-sector). Equations (8)–(9) are **classical** source master equations for the connected functional, with its full nonperturbative coefficients. Pair each output with one dual slot. A bracket introduces a specified contact into another functional or another contact. At fixed order these insertions use precisely the diagonal restrictions already proved, with finite degree. No diagonal trace or infinite volume on source space has been used. Section 3 of [Finite source actions](finite_source_bv.md) gives a particular trace prescription.

Differentiating the antifield part with one ghost and a polarized list extracts the operations, with the graded transpose specified above. Keeping the scalar coordinate even though its insertion in $Z$ factors is essential for extracting the numerical outputs. Setting that antifield to zero at the start, or imposing $x^\alpha y^{\dot\beta}=0$ throughout, loses information. Equation (1) supplies the remaining local coefficients with current-profile derivatives. It would be incorrect to infer their separate values from (9).

## 6. States and normalization

On positive-time classes (2) acts by the operators in Completed products (9). Consequently [Rigid ghosts](physical.md), sections 2 and following, apply with the physical adjoints and real momenta of Charges (2), for every group covered here. On bounded energy cuts the four charge matrices commute with spectral projections of the momenta by graph invariance and are bounded by the square root of the cut. The differential on states uses these operators directly. Its reduced cohomology is (7) of Rigid ghosts, supported on $\ker H$, since the graded commutator with the time-ghost derivative is $H$. This is a statement about states. A current contact or a local operator can have nontrivial cohomology even when it acts trivially on that space.

There are three tests of normalization. The bare ghost translation law in [BV](bv.md) uses its own square and its finite breaking. The source law (8) uses the enclosing bracket (4), which fixes both the sign and the coefficient in the Euclidean test convention. The state law uses the OS adjoint, including the matrix relating the right spinor to the adjoint of the left. Agreement between the latter two follows on the completed domain. A general identification of **microscopic antifields**, prior to subtraction, with these source coefficients is outside that argument. In particular the local collisions of [Local BV](local_bv.md) still require their subtractions.
