# C15: a direct complementary-source bound and an exact comparison

Scope: one true decomposable source term after the proved positive first-lift elimination, before integration. Use the original skew \(A^T=-A\) and ordered columns \(S\) of the source coupled as \(\lambda^T S\); for \(2k\) columns retain the contact/ordered scalar amplitude as a separate factor. Do not change either tagged kernel, the first scalar factor or the signed physical denominator from [the fixed-terminal intake](hit_two_layer_fixed_terminal_source_intake.md).

Let \(P\) have orthonormal columns spanning \(\operatorname{ran}\bar S\), and \(Q\) have orthonormal columns complementing \(P\). If \(S\) is rank deficient, the augmented Pfaffian vanishes. Since \(U=[P,Q]\) is unitary and \(Q^TS=0\), the source expansion of \(U^TAU\) is exact:
\[
 \left|\operatorname{Pf}\!\begin{bmatrix}A&S\\-S^T&0\end{bmatrix}\right|
 =\sqrt{\det(S^*S)}\,|\operatorname{Pf}(Q^TAQ)|.
\]
The sign depends on the original wedge order and \(\det U\); this is a **magnitude** inequality, not an orientation algorithm. The compressed skew Gram satisfies
\[
 (Q^TAQ)^*(Q^TAQ)
 =Q^*A^*\,\bar Q Q^T\,A Q\ \preceq\ Q^*A^*A Q .
\]
For \(M_\varepsilon=A^*A+\varepsilon^2 I\) with \(\varepsilon>0\), the resulting upper bound is \(\sqrt{\det(S^*S)}\det(Q^*M_\varepsilon Q)^{1/4}\). Jacobi's identity gives \(\det(Q^*M_\varepsilon Q)=\det(M_\varepsilon)\det(P^*M_\varepsilon^{-1}P)\). All inverses are of a positive regularization, not the singular original skew. If \(A Q\) has full rank, the unregularized upper bound is exact precisely when \(A Q\) lies in \(\operatorname{ran}\bar Q\); otherwise actual left compression can lose orientations and cancellations. The direct determinant exists at \(\varepsilon=0\), but the factored form may not.

Neither this bound nor [the low-source occupancy method](hit_joint_source_occupancy.md) dominates across source wedges. The exact tests hold the low singular values and the high spectrum fixed and exhibit strict comparisons in both directions on two original-label *controls*. They also give a complex source for which using \(\operatorname{ran} S\) in place of \(\operatorname{ran}\bar S\) would produce an upper number **less than the exact coefficient**. Reproduce with **python3 -I -B hit_joint_source_compression_comparison.py** (requires SymPy).

For several actual source columns at one field and regulator, a factorization of \(M_\varepsilon\) may be reused for every source term; an orthonormal \(P\), small determinant of solves and source Gram are separate per wedge. Factor storage/conditioning and signed or interval log determinant errors must be accounted explicitly; this is not a claim of a viable dense factorization at side 144. The occupancy route has the advantage of separating which low pairs can be filled and retaining exact zeros. A downstream evaluator can take the smaller **certified upper bound per original term**, keep its exact source/contact amplitude, integrate this positive envelope on the same frozen two-kernel history and divide only by the independently certified **original signed** physical denominator. It must still sum any original marked/restoration labels according to their support norm; using a two-slice marginal, vacuum \(1/16\), or independent surrogate denominator is not valid. No fixed-terminal source case or physical integral has been evaluated here.
