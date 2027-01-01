# From oriented links to the common bare array

## The two actual observables

Write \(o=(1,1,1,1)\) in the bare coordinates. In direction \(-e_i\) use the inverse of the link starting one step earlier. Let \(P_{st}^{ij}\) be the loop from \(o\) in directions \(se_i,te_j,-se_i,-te_j\), \(s,t\in\{+1,-1\}\). Define
\[
 q_a(g)=\frac{\operatorname{tr}(\sigma_a g)}{2i},\qquad
 F_{ij,a}=q_a(P_{++}^{ij}),\qquad C_{ij,a}=\frac14\sum_{s,t}st\,q_a(P_{st}^{ij}).
\]
For an SU(2) matrix the signal is real and changes sign on inversion. In particular every negative edge and every signal is available in the prescribed algebra of coordinate polynomials and conjugates. Reversing the order of the directions inverts the loop. For a signed permutation the signs permute the four summands and the factors \(st\) supply exactly the signs of the two columns. See [Face](TargetBareClover/Face.lean), [Coordinate](TargetBareClover/Coordinate.lean) and [Clover](TargetBareClover/Clover.lean).

Both strengths use the gluino at the **same** root. In passing to the torus the chart at \(x\) sends \(o\) to \(2x+1\) on the doubled lattice. The difference between the symmetric and nonnegative representatives of \(x\) disappears modulo \(2n\) after doubling. This proves `literal`, with no size restriction. The bilinears have the original factors \(2,-2\) and both retain the term \(-6\). Their equality at the site is exact. The strength difference is the sum over colors of \(F_{ij,a}-C_{ij,a}\) times the corresponding letter. In particular no translation of the letter was made to align a face.

The spin action on the strength follows by applying the two signed columns and the spin lift to this formula. On either chiral plane the wedge transforms by its determinant, which is one. Reflection exchanges the two scalar labels with the sign from the ordered product. The two separate conclusions for the linear map \(R\) given by these centered columns are `equivariant` and `reflected`. They do not assert any equivariance of the forward stencil under arbitrary signed turns.

## Identifying the image of \(R\)

Exchange of the two tensor directions annihilates the symmetric part, including the diagonal. The reverse implication uses actual coefficient functionals. Contraction followed by augmentation extracts a linear coefficient. Two contractions in the specified order and color 0 extract the corresponding chiral coefficient, killing both the constant and linear parts.

For each \(i<j\), change the single positive \(j\)-link at \(o+e_i\) to \(g\), keeping the other links trivial. Among ordered planes the only signal left is on the \(++\) corner of \(ij\). Taking \(g=\operatorname{diag}(i,-i)\) gives \(q_2(g)=1\). Thus four times the first coefficient at spin \(\alpha\) and color 2 reads the corresponding oriented strength coordinate. A chiral test on trivial links, divided by the signed factor, gives a scalar coordinate. This algebraic evaluation requires no assertion that the large pulse lies in the support of a Wilson weight.

The 26 evaluations therefore give a left inverse to the 26-column synthesis map. On the original 66 coordinates the composition reads
\[
 u_b,\quad u_{ij\alpha}-u_{ji\alpha}\quad(i<j).
\]
This proves the kernel assertion and the retraction [directly](TargetBareClover/Retraction.lean). No rank property for a limiting correlation functional was used.

Average the retraction over the finite spin lifts, then replace the result \(P_0\) by \((P_0+jP_0j)/2\) for the bare antilinear reflection \(j\). The range remains in the image of \(R\), and every summand fixes that image. The resulting \(P\) is complex linear, idempotent and commutes with the lifts and reflection.

A map \(f\) from label vectors to bare observables has a right-angle compatible extension \(M\) with \(MR=f\) if and only if it kills the kernel and intertwines the turns. Indeed the decoder on \(P\) gives an extension \(E_f\). Its value is independent of the choice of label preimage. For any compatible spectator operator \(D\), one can take
\[
 M=E_f+D(1-P).
\]
Conversely this recovers every compatible \(D\) on taking \(f=DR\). Reflection of the projection does not impose an extra reflection law on arbitrary \(D\).

## Detecting the finite discrepancy in the original integral

Fix \(n\ge2\), any site and a real coupling. Let \(J\) be the forward combination with coefficients \(u\) minus the centered combination with coefficients \(v\). Pull the site letters back to the local exterior algebra. For each chiral coefficient and each of the four linear coefficients in color 2, take the expectation of the squared norm of that scalar coefficient times the exterior unit.

[Scalar](TargetBareClover/Scalar.lean) proves the formula for this expectation using the original opposite seam. The constant `massIntegral` cancels by its nonvanishing. The remaining numerator integrates the nonnegative Wilson density times the real massless fermion factor and the test. At a zero of the Wilson weight the integrand vanishes. Elsewhere the support gives regularity. Both factors are positive in a neighborhood of the free field by Step 03 and continuity there. The denominator is positive. A continuous nonnegative test that is positive arbitrarily close to the free field has positive expectation, since a nonempty open subset has positive gauge measure. Consequently a zero second moment forces the coefficient to vanish on a neighborhood of the trivial field.

The chiral tests immediately force \(u_b=v_b\). For a fixed ordered plane and spin write \(a=u_{ij\alpha}-u_{ji\alpha}\) and \(b=v_{ij\alpha}-v_{ji\alpha}\). Use two curves through the trivial field, with \(g=\operatorname{diag}(e^{it},e^{-it})\).

| Changed positive \(j\)-link | Forward signal | Centered signal | Tested coefficient of \(J\) |
|---|---:|---:|---:|
| \(g^{-1}\) at \(o-e_i-e_j\) | \(0\) | \(\sin(t)/4\) | \(-b\sin(t)/4\) |
| \(g\) at \(o+e_i\) | \(\sin(t)\) | \(\sin(t)/4\) | \((a-b/4)\sin(t)\) |

[Window](TargetBareClover/Window.lean) verifies that the needed chart coordinates remain distinct modulo \(2n\), including when \(n=2\). Each row isolates the indicated plane. Vanishing for small nonzero \(t\) forces \(b=0\), then \(a=0\). Conversely these identities give \(J=0\) everywhere. This proves `six_iff` and `exact_iff`. For one equal-strength pair the upper pulse has discrepancy \(3\sin(t)/4\). The sum of all three squared color coefficients therefore has strictly positive expectation, proving `strict`.

## Passage to the original quantifiers

The wave projection kills opposite parity entries and takes the antisymmetric part of each strength **row**. For the mixing, average the conjugates under the finite spin lifts. Both maps fix already admissible data. Apply the existing presentation theorem to obtain an `IsBare` witness. Separately choose a single calibration \(m\) and put \(R_m=\operatorname{orbit}(m)R\). For every equivariant reference \(f\) the previous kernel argument represents \(f\) after the label projection `faces` in this form. The transport theorem allows exactly this projection in the separated tests.

For an oriented unit label \(l\), [`probe_entry`](TargetBareClover/Frame.lean) gives the insertion
\[
 \sum_k Z_{lk}\,\mathrm{latticeField}_k(x,U)
   -\mathrm{bareField}\bigl(x,U,\mu(\operatorname{orbit}(m)(R_l))\bigr).
\]
Here \(Z,\mu\) are the output wave and mixing, and \(R_l\) is the literal centered column. The formula keeps the target \(Z\) on the forward term and does not determine the fitted action of \(\mu\) or \(m\). The six families of analytic requirements in [`tests`](TargetBareClover/OneArray.lean) use these very choices. Transport in both directions gives `array_iff`. Applying it after the common selections, with exactly the same energy sequence, gives `schedule_iff`.

The pulse test concerns equality of coefficients at one finite site. The separated comparison concerns expectations of complete words after fitting and passing to a limit. Neither the finite test nor symmetry supplies that estimate.
