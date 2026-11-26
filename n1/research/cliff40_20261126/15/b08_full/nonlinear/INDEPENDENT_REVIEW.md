# Independent review: complete nonlinear physical sources

26 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/b08_coarse_integral.
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/b08_connected_transfer.
The reviewer did not author this nonlinear theorem. This review does
not certify the reviewer's separate coarse or canonical components.

## Decision and frozen input

**Accepted on the stated, newly selected conditional domain.** The
frozen-covariance construction supplies the complete mass dependence
of the generated nonlinear correction. Its input contains the full
original action defect and the stated current Ward variations, with
their correct parity, complete scalar terms, mixed contacts and bare
coupling dependence. The full fine interaction theorem and subsequent
one-copy theorem apply with the displayed support and norm budgets.

The reviewed proof is
[complete_nonlinear_source_domain.md](complete_nonlinear_source_domain.md),
SHA256
90208520ec4fb236063b515709ca109f388a2cb2f9c9dff2fb257e9a4f1b489f.
The accompanying receipt pins the final verifier, source registry and
certificate. Ten inputs are pinned to upstream Git revisions. The
eleventh is the separately frozen current-domain component in this
packet; its copied bytes agree with the actual companion proof,
SHA256
ab1b31f6fa3c5a813ae06954b47047e0ea653d0abef48169cda4cb42cfb72d6b.

## Detailed analytic review

1. **Original parity is preserved.** CW Section5 explicitly takes
   the four-component spinor parameter xi to commute, with the single
   odd infinitesimal separate on the left. The derivation Q_xi is odd.
   The original currents and B_0 are odd, so eta and eta_B are odd
   sources. Each g Q_xi current is even, so its t_O sources commute.
   All four xi components have radius one. Every term of the fine
   activity is even in the full coefficient algebra. The source-left
   sign Q_xi(eta O)=-eta Q_xi O is retained.

2. **The entire original linear defect is priced.** The original
   word inventory retains the product defect, Bianchi defect, actual
   plaquette force and Wilson term: 2592 literal words with total
   coefficient magnitude 192. The proof uses algebraic color
   orthogonality before pricing the two transported factors in the
   product defect. This identity remains valid for complexified links
   with inverse words; it uses transpose orthogonality, not Hermitian
   conjugation. The resulting words have length at most six, giving
   the complete exponential factor exp(9s). The coefficient
   48*2*192=18432 is a conservative full spinor/color entry count.

3. **Both point-split cubic hopping blocks remain.** Each original
   differentiated Wilson matrix has two endpoint blocks of size
   twelve by twelve. The resulting canonical quadratic price is
   2*12^2=288. The incoming adjoint rotation contributes its complete
   three-entry sum and an additional exp(3s). The outer spinor matrix
   has entry sum at most eight. Thus 4*3*8*288=27648 pays the complete
   cubic coefficient, with both orientations, all color indices and
   the original temporal seam signs. No coincident Fierz cancellation
   is used.

4. **The current marks include their scalar part.** The quadratic
   part of g Q_xi O retains every differentiated clover occurrence
   and endpoint spinor. The six-family aggregate is
   5*2304+1152=12672 before multiplying by g^2. The scalar-in-fermions
   curvature products have aggregate price
   5*3456+1728=19008. Consequently the factors 50688 and 19008 in the
   written complete source price are valid. The scalar terms still
   carry the physical t_O source and xi parameter. They are not part
   of a source-empty normalizer.

5. **The complete original supports are used.** The B_0 support is
   the union of the 33-vertex clover set and its eight nearest-neighbor
   translates. It has 121 vertices and 256 positive-link
   representatives, with all nine possible gluino endpoints. The
   current-Ward support has 33 vertices and includes all link-endpoint
   spinors and xi positions. Rooting the translates costs 121 and
   33 respectively. Periodic identifications can reduce these counts;
   they do not remove any winding occurrence or seam sign. Hence the
   support exponents 123904a=121*1024a and 33792a=33*1024a are paid.

6. **The compact fine-interaction hypotheses are actually supplied.**
   Choosing a=a_old/2048 puts the required input exponent 1024a
   strictly inside the existing compact inverse domain. The scalar
   covariance conversion factor 144 bounds all row, column and rooted
   entries of G and GC^(-1). The additional 432=36*12 source-map
   conversion, together with the reduced common source radius,
   gives the marked source-mean norm at most one at exponent 128a.
   These are precisely the hypotheses used to define h_f, B_f and
   C_F in the imported theorem. The support and source reductions are
   explicit new choices; they are not inherited unchanged from the
   current-only result.

7. **Generated mass dependence is included before integration.**
   The original canonical Wilson matrix satisfies
   D_W(m+delta_m)=D_W(m)+delta_m I. The signed insertion
   -delta_m psi^T C psi/2 in the activity is therefore an exact
   change of the original action. The lifted covariance, Pfaffian,
   source mean and source contact Gaussian are frozen at the real
   center. Applying the full Gaussian interaction identity then puts
   the entire mass displacement into W, including its scalar,
   quadratic and higher source coefficients. This does not assume
   that a previously generated W is mass independent. It also avoids
   a hidden mass-dependent conversion to a hopping spinor.

8. **All explicit coupling coefficients are controlled.** At fixed
   original links the cubic coefficient is 1/(beta+delta_beta),
   while the quadratic current-mark coefficient is
   4/(beta+delta_beta). Their complete absolute series sums are
   exactly 1/(beta-r_beta) and 4/(beta-r_beta). The imposed beta>=4
   and r_beta<=1/4 give the uniform bound 1/(beta-r_beta)<=4/15.
   This accounts for every explicit coupling mark in the nonlinear
   activity. The separate gauge/kernel ratio retains the original
   fine-dependent kernel normalizer, and the coarse radius still
   prices beta+r_beta. There is no lost mixed beta/coarse term.

9. **The all-mark Gaussian logarithm and weak-factor budgets match.**
   The imported fine interaction algebra explicitly permits
   unrestricted commuting mark powers and all compatible exterior
   parities. Its complete norm bound applies to the source and
   parameter coefficient algebra used here. Each of the mass,
   action-defect and current-Ward families uses at most one third
   of epsilon_*. Therefore

   \[
   16B_f\varepsilon_*\le1,\qquad
   \|W\|_{4a}\le2C_F\varepsilon_*.
   \]

   Repeating the one-copy parameter choice at input exponent 4a
   supplies 3bv_N<4a. The finite support expansion then gives

   \[
   81v_N\|W\|\le162v_NC_F\varepsilon_*\le\frac12,\qquad
   162v_N\|W\|\le324v_NC_F\varepsilon_*\le\frac b{16}.
   \]

   The source, gauge/beta and coarse families each have their
   separate b/16 allocation. With the old b/4 reference budget,
   the elementary sum is b/2. No second mass-displacement family is
   added. The two one-copy tree inductions require a budget at most
   b, so their use at b/2 is justified.

10. **Full contacts are retained at the stated source scope.** The
    exact fine identity retains FGC^(-1)F^T, its mixed colored/current
    contacts, and the complete W produced by the nonlinear vertices.
    The latter includes contractions between arbitrary admitted
    source degrees and all mass/coupling marks. The output is not a
    replacement of a nonlinear insertion by its Gaussian mean.
    The proof explicitly distinguishes these contacts from a further
    Ward derivation of B_0 or an arbitrary colored-source dictionary.
    The conditional kernel Ward variation is also a separate term.

## Domain consequences and limits

The result is a full compact **fine** gauge-integral theorem conditional
on an admitted real coarse background. It closes the nonlinear insertion
admission left open by the current-only component, on a smaller common
domain. It does not automatically extend the separately frozen
physical-saturation theorem at its old radii, localize the dependence
on the real coarse base field, or admit a repeated generated history.

The inverse-theorem and whitening geometry constants are fixed before
the physical volume. The resulting mass radius is positive and uniform.
Thus a separately supplied bound
|delta_m(N)|<=c K_0/log N does enter the radius once
log N>=c K_0/r_m. At the zero center the additional threshold
log N>=2592c K_0 gives the original signed mass cap. This is a valid
conditional intake calculation. It supplies neither the compensator
nor a bound on its coefficient, and the original coupling and coarse
intake conditions remain.

The full coarse integral, its physical determinant margin, endpoint
signs and signal-scale relative response remain open. The common
physical partition still cancels from the Ward ratio. Fixed-bare RC
and fixed-output RC' remain different prescriptions. No B08 closure
or score increase follows from this review.

## Independent frozen execution

I independently executed the following command from the nonlinear
component after the author's final freeze:

    python3 -I -B verify_complete_nonlinear_source_domain.py --check

Exit code: zero. **90,093 exact mathematical/source checks passed,
with all eleven source records and the frozen certificate matching.**
The full frozen mass identity is checked on all 65,536 exterior labels
of the declared twelve-fine-coordinate, four-odd-source fixture.
The generated quartic source logarithm has nonzero mass, beta and
mixed response. The commuting scalar source exponential is retained
exactly, with a negative control detecting its improper division.
Support counts, graded source signs, complex color cancellation and
the rational admission budgets are checked separately.

The fixture is not the physical Wilson lattice. Its auxiliary
constant-spinor derivation is used for graded-sign checks; its
square-zero identity says nothing about the physical link-dependent
Ward derivation or supersymmetry closure. The finite replay supports
the algebra and bookkeeping; the all-volume statement rests on the
written analytic argument and its pinned inputs.

This is a separately attributed internal AI review, not external human
refereeing or proof-assistant certification. **B08 remains open;
accepted Wilson score remains 40.**
