# Verified original right portal cluster supplier

This computes genuinely integrated raw Z,K,S,M (k and s first derivatives plus mixed) for **one actual cap odd x=(5,4,3,3)**, all five native incident even spins, and its three original direct links. It keeps its only two genuine external inputs, p1=(5,3,4,3) and q=(5,5,2,3), as arbitrary rational SU(2) unit quaternions. This is a conditional tensor supplier at k=1,s=0; it is not the full exterior tensor or an island-integrated score.

## Exact native factorization

The five native even backgrounds are:
- (4,4,3,3): 3e0 (actual two negative fixed edges);
- (5,4,2,3): 6e0+q;
- (5,4,3,2): 7e0;
- (5,3,3,3): 6e0+p1 (the true right separator portal);
- (5,4,3,4): 7e0 at s=0, native marked phase sums d=-1, e=3.

All x-to-even incidences are (+1,0). Check.py verifies every relevant original neighbor set and signed contribution, not just counts. The three direct primitive terms at s=0 sum to 3x0; two have positive phase +1 relative to x and fixed other endpoints, making their total first s derivative 2x_z. For fixed n=e_z, write G=||A+x||²=1+||A||²+2 A·x. Every original even normalizer is F(k²G), with F(g)=∑ g^j/[4^j j! (j+1)!]. The marked even gives G_s=-2x_z; all other G_s=0. Thus each new factor has exact jet
    (F, 2G F', G_s F', 2G_s(F'+G F'')).
The direct factor, scaled by the k,s-independent e³, has jets
    e^(3x0−3) (1,3x0,2x_z,2x_z(1+3x0)).
Multiply four-slot jets before Haar averaging, retaining K×S cross terms. The source orientation is original native phase convention. The right portal itself has no source, but its own K propagates into M.

## Directed cap integration

x uses the literal chord cap radius 1/250. Set t=1−x0 with 0≤t≤h=r²/2, and imaginary length sqrt(2t−t²). Parametrize by normalized coordinates (t/h, x_1/r, x_2/r, x_3/r), all in [-1,1]. Use degree-five Taylor in each G around its cap center and in the tiny direct exponential correction. F^(j) coefficients use exact rational sums through n=40 and a geometric positive tail; F^(j)(G)≤3000/[4^j(j+1)!] on [0,64] follows termwise from nonnegative coefficients and F≤exp(8)<3000. The calculator propagates polynomial-product tail, center coefficient quantization and uniform signed errors using coefficient absolute norms. Each operation discarding monomials of degree >5 charges their entire L1 mass; no convergence or floating precision assumed.

For each retained monomial, integrate its angular part under uniform S² with exact double-factorial moments (odd exponents zero). Radial density is proportional to t^(1/2) sqrt(1−t/2). The density Taylor terms from order 1 on are negative; their geometric omitted magnitudes are explicitly bounded on the actual cap, and the radial normalizer is bounded by the same true density, not set to a nominal volume. The output raw jet carries one shared k,s-independent omitted scale, e³ times the normalized native cap Haar mass. All conditional ratios and likelihood comparisons can be made using the scaled jet; a caller mixing a different cap size must restore the proper actual scale.

## Reproduced physical controls

At p1=(9/41,0,0,40/41), q=(3/5,0,4/5,0), the conditional real ratios B=K/Z, A=S/Z, D=M/Z−AB enclose:
    B in [30.784507779671,30.784507779672]
    A in [.000000652477,.000000652478]
    D in [.000001450235,.000001450236].
Changing specifically the portal y=(5,3,3,3)'s K term to zero, without changing its Z or the other terms, changes the scaled M by [941.529847212916,941.529847213314]. It is a real thermal-source cross term, not a missing phase. Reflection/rotation of the physical boundaries has overlapping even K/Z and sign-reversed S/M as required by exact shared conjugation. A second true noncollinear boundary (105/233,0,0,208/233) and q=(9/41,0,40/41,0) has different certified jets. Its B, A and D are in [30.647687457631,30.647687457632], [.000000583585,.000000583586], [.000001292710,.000001292711]. These tests concern the conditional cap law and do not average or infer the two islands' signs.

Replay from the restored original C16 replay tree:
    python3 ifleft-right-portal-supplier/check.py
    python3 ifleft-right-portal-supplier/check.py 105/233 0 0 208/233 9/41 0 40/41 0
Use eight exact rational arguments for other actual boundary points. q remains part of the real right exterior; a full supplier must integrate it jointly under the native right/remainder law. No Git or sampling.
