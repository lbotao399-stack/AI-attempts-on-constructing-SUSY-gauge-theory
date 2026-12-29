# Finite limitation: sharp all fixed mass coefficients alone do not imply secondary odd-weighted height moment

Signed /root/d01_low. Research-only synthetic source, not an actual Wilson gauge/history or counterexample to the physical U08 scalar. Companion exact secondary μ_O criterion f45150ee and original #1716 finite obstruction. This example isolates why the new more source-targeted **sufficient moment** cannot be obtained merely from uniform sharp mass Taylor coefficients of the vacuum and complete retained source, even when there is no extensive compensator. The actual direct independent scalar here is harmless by exact observer geometry. Thus the moment is NOT necessary and proving the physical direct scalar may require exploiting that geometry rather than forcing this sufficient bound.

## Two true overlap-circle blocks and fixed bare weights

Let b>0 be ordinary physical height unit, w∈(0,1/4], y=m/b∈(0,w], e.g. b=a/β, w=x^-1, y=βρ in the physical scaling (b,w and raw weights chosen independent of y). Two quaternionic four-slot blocks with actual overlap-circle matrix
 D(t)=(t²+tQ)/(1+t²), Q=[[0,I],[-I,0]], J=C^-1=diag(J2,-J2)
in the displayed chiral basis, t_1=bw,t_2=2bw; J2 canonical real skew. Complementary draw D=I on both blocks. Event bare weight w^4/p_0, complement bare weight 1−w^4, positive fixed before varying m, with common normalization if desired. Here p_m is actual paired positive vacuum polynomial in m², by the half-overlap formula; define A=w²+y², B=4w²+y². Event unnormalized weight q=AB/4, total
                 Z=1−w⁴+q=1+5w²y²/4+y⁴/4.
For each block retain its own four coordinate rows scaled √b, with NO mixing between the two blocks. The whole 8-coordinate row Gram is exactly bI, not a nearly degenerate fitted frame. On event the unscaled retained H blocks have diagonal same-chiral coefficient d_i=y/A_i and opposite coefficient z_i=(w or 2w)/A_i, A_1=A,A_2=B; true H_i norm=1/sqrt(A_i). On complement H=0. These are two distinct actual original whole positive heights for w>0 and small b w. No height grouping trick.

The positive complete-line even and odd contributions of one block are
 E_i=1+d_i²+z_i²=1+1/A_i,   O_i=2d_i=2y/A_i.
For both independent blocks actual complete retained norm-positive F=(E_1+O_1)(E_2+O_2), O=O_1 E_2+E_1 O_2 (subset parity), exact on event, complement F=1,O=0. Then
 q F=(A+1+2y)(B+1+2y)/4,
 q O=y(A+B+2)/2.
Thus E_{π_m}F bounded, E_{π_m}O= y(A+B+2)/(2Z)≤C y, and also >=c y. Original row inverse-square second moment for each row on its block is q/(Z b A_i) (norm² in event 1/(b A_i)), hence ≤C/b. Original norm/charge diagram inputs have the same scaling. All orthogonal block paired orientations maintained.

Crucially ALL undivided fixed retained source coefficients are sharp polynomials, not just odd total. At one block multiply any normalized ordered coefficient by A_i: possible scalar numerator A_i, 2-slot coefficient ±y or ±(w or2w) (or zero), full 4-slot Pf coefficient ±1, and odd zero. For the product two blocks multiply by q=AB/4, giving a product of two such polynomials divided by4 and original fixed ordering sign. Complement coefficient is its actual vacuum/zero. Thus all full fixed exterior coefficients, and in particular every positive complete-line subset and vacuum/odd sums, are polynomials in y of degree≤4 with uniformly bounded coefficients as w→0. Under physical parametrization y=β z (m=a z, b=a/β), their Taylor coefficients are bounded by C_k β^k at EVERY degree, with no numerical mass compensator needed (take b_comp(z)=0 in this finite model). This is stronger than merely allowing fixed cutoff-polynomial Taylor coefficients. There is no claim this synthetic bare distribution is the actual microscopic measure.

## Failure of the sufficient secondary moment despite harmless direct scalar

At these two contributing low whole heights and below b x^-ε with w=x^-1 and ε<1 eventually, the actual D_secondary=Σ||H_c||−max||H_c|| equals 1/sqrt(B). The normalized odd finite measure μ_O=(βρ)^-1 O π_m=O π_m/y at physical y=βρ has event mass
         μ_O(event)= (A+B+2)/(2Z) ≥ c>0.
Hence ∫D_secondary² dμ_O ≥c/B ≥c' w^-2 diverges for y≤w→0. This happens despite sharp original-type compensated fixed-degree mass coefficients of ALL degrees and ordinary response bounds just checked.

But the two fine height images are orthogonal literal retained subspaces. Their H_c, exact Q=(I+H)^-1, and true original direct profile covariance split block-diagonally. The independent cross-height direct entries vanish identically. Each remaining one-block diagonal H_c−H_c Q H_c=H_c(I+H_c)^-1 has norm≤2 by accretivity and Q≤1 (indeed finer block constant possible). Thus the true direct scalar is bounded under E_m N_*≤E_m F≤C; it is not an obstructed physical scalar even at this finite synthetic level. The example refutes only the implication 'sharp full mass Taylor coefficient caps + ordinary row response + positive F/O => secondary μ_O² moment', not the sufficient estimate in f45150ee nor original U08. It illustrates that large observed responses in multiple different heights can be entirely benign when literal output ranges separate. An actual physical proof can exploit this conditioned geometry instead of demanding the stronger moment.

## Exact finite check receipt

Inline Python fractions.Fraction, w=1/n, y=w², n=2,4,8,16,32,64,128,256; evaluated A,B,q,Z,E_i,O_i and asserted six exact rational statements per scale:
 Z identity, q O identity, q F identity,
 q/Z/A<=2 and q/Z/B<=2 (one combined statement),
 q O/(Z y)>=1/2,
 (q O/(Z y))/B>=n²/10.
Observed stdout: PASS: 48 exact rational identities and inequalities at 8 scales (the combined assertion checks both inverse-row inequalities).
This confirms fixed discrete algebra only; uniform formulas are proved above. No external model, no score.