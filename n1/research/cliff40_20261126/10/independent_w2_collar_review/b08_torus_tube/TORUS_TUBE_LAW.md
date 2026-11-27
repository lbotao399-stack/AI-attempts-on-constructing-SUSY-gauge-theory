# Fixed-section AP normalizer tube, Wilson phase factoring and Pf suppression

Native raw #53 Wilson source (e0e4f72639e84002fb0f0be4a149721ce29d8c09),
wilson/ward_ensemble/ward_sample.py L23–43, L46–64, original AP seam,
N=6, beta=8. Conditional on the stated near-zero mode site-norm and
direction mismatch bounds, fix one real unit color section n_x. Use local
SU(2) frames g_x taking z to n_x. For link e write h_e=g_x^-1 U_e g_y
and let sigma_e indicate the AP temporal wrap. A fixed J sends z to -z.
Then h_e J^-sigma_e has SU(2) coordinates (a_e,b_e), with direction
defect squared 4r_e, r_e=|b_e|². Its closest torus/coset representative
has a_e/|a_e| instead of a_e and b=0; squared chord
2(1-sqrt(1-r_e)) <= 2r_e (the phase at a=0 can be chosen arbitrarily).

For fixed section, product probability Haar gives independent uniform
r_e in [0,1] and independent uniform a and b phases. E=5184, Q=3481/5184;
the tube r sum<=Q has exact Haar volume Q^E/E!. For Q'=39, its volume is
at least (39^E/E!) [1-E(38/39)^E]; remove using union bound the translated
simplex for each offending coordinate >1. These formulas make no
independence assertion about Wilson-weighted fields or existential sections.

For each contractible plaquette its AP cocycle parity is even. Expand
each normalized link about its coset replacement; odd offdiagonal terms
have trace zero. The diagonal amplitude loss is <=sum r_e, pair terms
<=3/2 sum r_e, quartic term <=1/4 sum r_e (all r_e<=1). Each 4D edge
belongs to six plaquettes, giving |S-S_torus| <= (33/2) sum r_e. Hence
the same reduced Wilson phase integral cancels in a comparison of fixed
fine and thick tubes under pure Wilson probability:
  P_W(tube(Q)) <= exp(beta*(33/2)*(Q+39))
                  (Q/39)^E / (1-E(38/39)^E).
This is not an upper bound for the union over all sections. On the AP
coset exactly, every phase has the 4 spin modes n_x in ker D_W(0), so
the torus Pfaffian integral at m=0 vanishes identically and cannot provide
a relative bound for the absolute-Pf normalizer.

## Quantitative absolute numerator suppression

Let the test subspace S have spinor times n_x/sqrt(V) at every site.
It is real in site-color, with C preserving it. All projected forward
and backward overlap scalars are equal on each axis; the complementary
spin projectors add to I. Thus the compression of D_m to S is exactly
(m+2q/V) I_4, q=sum r_e. On each axis the vector D_0 on S from forward
and backward differences has squared operator bound equal to that axis'
total color mismatch squared /V (orthogonal P±); sum using Cauchy–Schwarz
over four axes gives cross norm <=t=4sqrt(Q/V). Mass itself adds no cross
block. An orthonormal real complement defines a skew block matrix
K=C D_m whose 4x4 part is (m+2q/V) C_spin, with just two explicit
C_spin pair slots. The other rows of those slots' complement contribute
through their alternating cofactor comass, without an inverse.

Expansion of Pf over the four S coordinates yields an absolute bound
  s² C_(d-4) + 2 s t² C_(d-6) + t⁴ C_(d-8),
s=|m|+2Q/V, d=15552, C_k=(d*a/k)^(k/4).
Indeed with 2,1,0 internal pairs the unused S rows contract respectively
0,2,4 complement source vectors (wedge norm <=t^number), and the
corresponding complementary Pf against orthonormal ordering is bounded
by its comass. The squared Frobenius norm of the skew complement is
at most d*a with a=(4+m)^2+4, so AM–GM on the top k singular values
bounds that comass by C_k. All terms are absolute; phases are not guessed.
At m=0 the bound is O(q²), i.e. quartic in total normal amplitude;
the lack of complement gap presents no issue for this upper bound.

Relative to the uniform raw Hadamard bound a^(d/4), use
C_(d-j)/a^(d/4) <= exp(j/4)*a^(-j/4),
a>=19 and conservative elementary bounds e<3,e^(3/2)<5,e²<8.
The rational relaxed cap is below 3.4e-6 over |m|<=1/2592.
This saves about 5.47 log10 units and does not close the >57000 log10
gap of the earlier absolute-Pf probability estimate. It is an unsigned
numerator bound, not an ensemble sign or a full normalization proof.
