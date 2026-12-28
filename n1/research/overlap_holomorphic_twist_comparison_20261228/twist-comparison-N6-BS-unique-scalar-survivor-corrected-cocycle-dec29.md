# Corrected N=6 scalar obstruction page: unique BS class and an explicit all-order cocycle

Scope: exact finite relative pure-BF algebra and a conditional same-physical-associated-grade comparison; not a numerical lattice next-order computation or full ring. Supersedes the preliminary assertion of two scalar survivors: the K cocycle below is a boundary. Use LLC immutable commit f927e3492c1c8b730026041478fcc8ab62741a4a, main.tex blob 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, Eq2-16, Eq2-34, Eq2-78, Appendix A Eq-A-16 and Appendix B Eq-B-14. Actual physical source: #1103 tree 3b872498e35ea06d59b82598149c4127bbb4cb64, First.md 7e2782608c928f42c08c2967ecef9a8501b63f94, Product.md c149eb433c5be3426445a436f9a94a9a0183cce2 at tree 39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5. The formulas here use the previously reviewed coherent LLC normalization, not arbitrary physical field scalings.

## 1. Relative scalar chain and exhaustive ranks

Use color epsilon epsilon_123=+1, bosonic adjoint b, odd adjoint c with undifferentiated c omitted. Ordinary (not divided-power) dotted derivative labels x=c_1,y=c_2,u=c_11,z=c_12,v=c_22; b_i and b_ij are corresponding ordinary derivatives. Write epsilon(X,Y,Z)=epsilon_{abc} X^a Y^b Z^c with exactly that order. The relative δ acts as [c,c]/2 on c and [c,b] on b, differentiated and then with c_0 omitted. Q0=-g δ. Set B=b·b, S=x·y, C=x·b_2-y·b_1; dotted epsilon^{12}=+1. The pure BF Q1B=γ C, γ=-g²/(16π²), Q1S=0 in these conventions. Formal loop parameter ℏ is not g: Q_n includes g^{n+1}, changes (h,r,j) by (-n,+1,+2n), and preserves N=j+2h. The lattice has no independent ℏ.

The N=6 scalar grade has spin n=(6-r)/2, operator engineering weight 6+r/2, β=9, residual charge -r mod4. Here the scalar is under the dotted group; the extremal other spin of the reduced complex is fixed by n. In particular the r=2 target has n=2 and weight7. h is b-count and r ghost-jet count; h is not required to be preserved by the exact physical T. Parity is r mod2. All omitted h,r groups below are zero: h>=4 impossible, h=3 requires j=0 so r=0 only and epsilon(b,b,b)=0.

Full finite algebra enumeration gives (dim scalar cochain, rank δ to next r):
h=0: r2=(1,1), r3=(1,0), r5=(1,1), r6=(1,0);
h=1: r1=(1,1), r2=(3,2), r3=(2,0);
h=2: r1=(1,1), r2=(2,0).
Thus Hδ scalar is zero at r1 and r3, and one-dimensional at r2, supported at h2. Its representative BS is nonzero modulo image; no other scalar cohomology anywhere at this N. The standalone exact integer/rational checker exhausts monomials, not just trial invariant expressions. At given h,r,j=6-2h it generates all even multiset and odd subset color-component derivative labels (odd total degree>=1), only total derivative degree j and spin weight zero. On that finite basis impose spin raising (replace one derivative index 2 by 1, multiplying by its multiplicity) and two Cartesian infinitesimal adjoint color rotations. A weight-zero vector killed by raising is a spin singlet by finite-dimensional sl2 decomposition; two rotation generators generate the full color Lie algebra, so their simultaneous kernel is exactly SU2 invariants. Sparse exact rational elimination tracks the original monomial combination for every kernel vector. Then compute the full relative δ matrix in the original monomial coordinates, verify δ²=0, and rank it, with no choice of cohomology representatives assumed. For (h,r)=(2,2), the independent extra column BS alongside the incoming image increases rank to two. Degree-truncated combinations are exhaustive since every label has nonnegative derivative degree. This also catches incoming images from groups with vanishing cohomology.

Explicit h1 scalar r2 cochain basis:
PA=epsilon(x,x,b22)-2epsilon(x,y,b12)+epsilon(y,y,b11);
PB=epsilon(x,v,b1)-epsilon(x,z,b2)-epsilon(y,z,b1)+epsilon(y,u,b2);
PC=epsilon(u,v,b)-epsilon(z,z,b).
Their δ images have rank2 with δPC=(1/2)δPA-δPB. Define
P=-PA/12-PB/6, K=PC-PA/2+PB,
L=u·b22-2z·b12+v·b11,
R=c111·c222-3c112·c122.
Then δP=SC, δK=0, δL=-2K, and δR!=0. The last identity δL=-2K is essential: K's apparent scalar closure does NOT produce an independent class. L is an incoming cochain even though its own cohomology is zero. Correction to the preliminary two-survivor report is substantive, not a normalization difference.

## 2. Exact shifted one-loop coefficients

For reproducibility, the checker implements Eq2-16 on a mixed b,c spoke pair and Eq2-34 on the ordered product S with a b-containing second operand. For Q1 mixed contraction the emitted odd derivative pair is epsilon^{ij} (p_i c^d)(p_j c^f); the color contraction is delta_{ab}delta_{df}-delta_{af}delta_{db}, where a,b are input b,c colors. The two assignments of endpoints agree after reversal. In units g²/(32π²), the coefficient has one overall minus multiplying the color factor and the odd left-derivative removal sign. This uses the corrected Appendix A -ig derivative in Eq-A-16. The input differentiated b and c momenta are (1-r1)p_D+r2 p_E and r1 p_D+(1-r2)p_E respectively. All ordinary binomial multiplicities are kept. For m1(S,U), the emitted c crosses one odd measure and the net overall coefficient is -g/(32π²), with color epsilon_{d,a,b}, S endpoint derivative evaluated on r1 p_X-r2 p_Y, U's b endpoint on (1-r1)p_X+r2 p_Y, and the displayed outer raised derivative on the remaining S letter. Moving a marked S odd slot to the left contributes its exact removal sign. Simplex integrations use the exact formula integral r1^a r2^b=(a! b!)/(a+b+2)! over r1,r2>=0, r1+r2<=1, expanding (1-r_i)^k by binomial. This is the original ordered product, not an assumed ordinary Leibniz rule.

The checker outputs the following exact identities:
m1(S,B)=-g PC/(48π²);
Q1(SB)+Q0 m1(S,B)=γ SC;
m1(S,C)=-g δR/(768π²);
Q1P=0;
Q1K=-g² δR/(192π²);
Q1L=-g²R/(96π²).
For the second identity the pure both-b graph contributes -2 SC in g²/(32π²) units. The mixed graph contribution is exactly δ of the normalized m1(S,B), canceled by Q0 m1. Pure c operands have no positive-loop Q action. In particular the K boundary corrects with the SAME quantum action:
(QL)/(2g)=K-ℏ gR/(192π²).
There is no second survivor even after correction. No negative ℏ powers are used (g is the nonzero coefficient parameter).

## 3. Explicit all-order formal BS representative

Use the prescribed marked product ⋆ of LLC, not an arbitrary binary product replacement. The following cochain, including all terms, is closed:
O_BS=S⋆B+ℏ(γ/g)P+ℏ² g² R/(12288π⁴).
Indeed exact product Leibniz on the closed S and B variations gives Q(S⋆B)=ℏ γ(S⋆C) with Q S=0 and Q B=ℏ γC. The classical term cancels ℏ(γ/g)Q0P=-ℏγSC. Q1P=0. The only remaining product term is ℏ² γ m1(S,C)=+ℏ²g³δR/(12288π⁴), canceled by ℏ² times Q0 on the displayed R term. Positive graphs beyond these are excluded by b count: S⋆B only through m2, S⋆C only through m1, QP only through Q1, QR=Q0R. Thus the explicit corrections relative to ordinary BS are
x1=g(PA+2PB-4PC)/(192π²),
x2=m2(S,B)+g²R/(12288π⁴).
Here m2(S,B) is the actual finite two-loop marked kernel of the original paper, not a freely chosen counterterm; its value has not been evaluated in this note. Writing S⋆B retains that exact term as defined by the original prescription. This computes a nontrivial genuine second-order closed lifting, unlike raw Q2 on a one-loop-lifted input. Both d1 and d2 vanish on [BS], also independently by the scalar obstruction-page rank table: possible outgoing classes at r3,h1 or h0 do not exist; potential incoming classes r1,h3 or h4 have impossible positive derivative cost. For n≥3 the outgoing h is negative, while incoming j=2-2n is negative. Nontriviality of the formal class follows from the leading BS not δ-exact (over C(g)[[ℏ]], no negative ℏ expansion). This is a formal survivor as a scalar vector, not an asserted independent generator of the entire ring.

## 4. Physical rank and correction scope

Use exactly First(1)-(6), the free-pair contraction and actual common moving I_l, r grading and same selected A, as in the reviewed #1103 audit. T_l is the exact associated-grade charge, T_l²=0, T_l/(-ζ_l)→δ, fixed finite compatible complements and all source normalization hypotheses of First. In this scalar grade the cochain dimensions r1,r2,r3 are respectively 2,6,3 and δ ranks δ1=2, δ2=3. Hence rank T1>=2, rank T2>=3 for large l (nonzero finite minors). Because the domain of T1 has dimension2 and codomain of T2 dimension3, the ranks equal these values exactly. Thus H(T_l) at r2 is exactly one-dimensional and an exact representative tending to BS exists: kernels and images of these constant-rank normalized matrices converge to the corresponding free spaces, and project a convergent BS lift orthogonally onto ker T2, then use a fixed complement to the incoming image. No extra loop comparison, relative power estimate or independent α/γ magnitude is necessary for this conditional same-physical-associated-grade result. It is not a theorem about the full filtered ring: other filtration grades and genuine higher physical mixing are not classified by this rank argument.

A numerical matching of the actual corrected cochain x1,x2 would require more. The reviewed joint first-loop corollary supplies, conditionally on the actual qZ and signed elementary sources in the same coherent LLC units, ζ_l/g_l→1, γ_l/g_l²→-1/(16π²), α_l/g_l²→-1/(32π²), and separately T_l V_l(SB)/g_l²→-SC/(16π²) by exact separated product Ward. Its leading normalization yields a physical first correction -(g_l/(16π²))P when using the physical ordered separated-product source and a fixed actual lift of the classical P. The error after that correction is only o(g_l²), not O(g_l³), unless the actual normalized two-order cochain/source response is proved. In particular neither ζ/g→1 nor α/γ limits determine an O(g) relative correction rate. The physical exact scalar kernel argument establishes a genuine second-page *cohomological* survivor in this associated grade; it does not calculate a second-order physical cochain coefficient or imply equivalence of the nonclosed marked-product scheme. The latter still requires actual same-history marked second-positive response and first-positive source correction rates, including receiver/contact/EOM/profile/Gram effects in the fixed physical scheme. No numerical physical Q2 or full ring claim.

Executable companion: check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py. All arithmetic exact Fractions; replay with python3 -I -B -W error. Only finite algebra/graph formula arithmetic, no lattice path integral or selected source evaluation.
