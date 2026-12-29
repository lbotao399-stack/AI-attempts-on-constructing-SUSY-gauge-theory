# N=10 scalar comparison: two all-perturbative survivors, exact physical associated ranks (Dec29)

Continuation of the independently narrowly accepted N8 scalar sector. Original First/Product/Scale selected overlap hypotheses and LLC pure SU2 relative BF. Distinct formal E2/all-perturbative survival and exact physical associated-grade cohomology, no raw physical coefficient matching or full filtered equivalence. The actual N10→N6 possible nonperturbative filtered arrow is treated separately.

## Exhaustive exact scalar table

Using the pinned N6 exact scalar invariant basis checker (8692B SHA d799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d), enumerate all N10 scalar monomial spaces over Q, imposing color invariance and opposite-spin scalar condition, and compute delta rank and exact delta². Each (h,r): dimension, rank to r+1 (omitted zero):
h0: r2=(1,1), r3=(2,1), r4=(10,9), r5=(22,13), r6=(15,2), r7=(2,0).
h1: r1=(1,1), r2=(8,7), r3=(29,20), r4=(36,16), r5=(22,5), r6=(5,0).
h2: r1=(5,5), r2=(28,19), r3=(26,7), r4=(9,2), r5=(3,1), r6=(1,0).
h3: r1=(8,6), r2=(10,4), r3=(4,0).
h4: r1=(1,1), r2=(2,0).
Thus H_delta nonzero only h1,r3=2; h1,r5=1; h2,r2=4; h3,r1=2; h4,r2=1, ten total.

## Four explicit genuine first-obstruction product columns

Let Pi be projection to opposite-spin scalar in the fixed compact frame of First §2; for weight-zero free inputs the exact polynomial product_{j=1..5}(1-FE/(j(j+1))) suffices because total jet derivative degree≤10 and thus spin≤5. B=b·b, J1=c1·b, S=c1·c2, C=p2J1-p1J2. Let D1 be formal d1 divided by alpha_form, with D1 B=2C, D1 J_i=p_i S, D1 S=0, D1 C=0, odd Leibniz and commuting invariant translations on H_delta, as in LLC marked derivation theorem and #1103. The four candidate source lists are:

h3,r1:
  Pi[(p2 B)(p1 p2 J1)],
  Pi[(p2² B)(p1 J1)].

h2,r2:
  Pi[(p2 J1)(p1 p2² J1)],
  Pi[(p2² J1)(p1 p2 J1)].

The corresponding outputs apply D1 to these very ordered product lists including the minus sign for crossed odd J at left. The exhaustive checker verifies that all four sources and outputs are relative delta-closed scalar, and the two outputs in each target are independent modulo the actual classical delta-boundary span by exact rational ranks. Thus the h3,r1→h2,r2 and h2,r2→h1,r3 formal first differentials both have rank two (the adjacent classical H dimensions cap them). No numerical raw action or higher bracket computation on arbitrary cochains needed. The same four coefficient lists with the original actual physical separated product, translations, spin projection and separately varied output matrices give bounded moving source columns. Original T_l B=gamma_l C, T_l J_i=alpha_l p_i S, gamma/alpha→2 and original alpha lower bound imply T_l divided by alpha_l on each list converges to the same ordinary D1 output, using error o(alpha_l) from First (6). This step needs no stronger g rate or signed absolute calibration. It uses exactly the same selected physical state/source, and does not identify the local coincident product or assert h preservation by T_l.

## Exact rank and actual representatives

Total scalar dimensions at r=0..7: (0,15,49,61,55,47,21,2). Classical delta ranks: (0,13,31,28,27,19,2,0). Appending the four moving columns to the delta ranks normalized by the larger tree scale as before gives lower ranks (0,15,33,28,27,19,2,0). Every rank equals its upper bound from its own and adjacent dimensions and the proved neighboring lower ranks. Therefore exact physical associated T_l cohomology has dimension one at r=2 and one at r=5, zero elsewhere, for large l. Formal E2 has exactly one at h4,r2, represented by B²S (explicit nonboundary check, no adjacent h3,r3 or h5,r1 H_delta), and one at h1,r5 (by exact rank); all adjacent r to these two are E2 empty, hence every higher formal d_r is zero both incoming and outgoing, and the classes survive all orders. The formal claim uses the finite N/h grading and loop filtration, not arbitrary infinite negative powers of the loop parameter.

For the physical r5 class, both adjacent ranks equal the classical ranks, so the exact kernels and images of T_l divided by the tree scale converge to the free delta spaces (fixed-rank matrix lemma) and any chosen classical h1,r5 representative has a nearby exact *associated-grade* physical representative.

For the physical r2 class one can also arrange the intended leading B²S despite the extra low rank. Let P be the known N6 scalar primitive delta P=SC, take the actual separated moving U_l=V_l(B,B,S) with free limit B²S, and actual bounded V_l with free limit BP at N10,r2 (e.g. the declared moving P source and B product). Exact original product Ward gives T_l U_l/alpha_l→4BSC. The actual D_l=T_l/sigma_l, sigma_l=-zeta_l, converges to delta, so T_l V_l/sigma_l→BSC. Hence U_l-4(alpha_l/sigma_l)V_l tends B²S and its T_l error is o(alpha_l). The smallest nonzero singular value of the exact outgoing T_l is bounded below by c|alpha_l|: form a column submatrix given by a fixed independent tree rank basis divided by sigma_l and the two first-obstruction columns divided by alpha_l. It converges to a matrix with full independent column rank; multiplication back by the two larger/smaller scales gives the bound, since physical rank equals this total rank and all source columns have bounded norms. The minimum-norm inverse on the image corrects the o(alpha_l) error by o(1), yielding an exact moving associated-grade cycle tending B²S. It is nonboundary: the entire incoming rank is spanned by the independent tree boundary columns plus the two product increments; their normalized limiting images occupy delta boundaries and h2,r2 classes, and B²S not in that span (b count grading of the *free* space). This is constructive up to exact finite physical matrix inverse, not asserting the literal fixed physical B²S coefficient equals a formal one.

Thus a complete finite N10 scalar comparison with two survivors, including the intended leading class choices, under the original physical associated and formal assumptions. It does NOT prove an exact full filtered N10 ring; the discrete charge permits lower N mixing outside this comparison, a separate genuine nonperturbative target. No score.

Checker check_twist_comparison_N10_scalar_formal_physical_rank_dec29.py 3346B SHA b6e1049b2dc26df15716fb2e4b4b350d1a4cdb41fea78b4b94635f2b40dad8fb, exact combined final replay EXIT0, every h=0..5 delta², all ranks, four product images, B²S nonboundary and upper rank identities passed. Dependency pinned above. Peer pending.
