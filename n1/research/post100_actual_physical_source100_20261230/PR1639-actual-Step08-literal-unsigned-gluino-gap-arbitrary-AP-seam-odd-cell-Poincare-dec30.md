# Literal Step06 unsigned gluino block: AP seam-safe uniform gap

New independent mathematical repair of concrete Step08 source mismatch in actual current author code (Transport, Cells, GluinoGap, Step07). The literal blockGluino has unsigned adjoint transports and coefficient 1/9; Step07 gluinoAverage has AP-signed gluinoLink transport and coefficient 1/81 at corner row. Actual target cut for fine fermion lattice of size 3N is floor(3N/2), whose residue mod 3 is 0 if N even and 1 if odd, so it sits inside the aligned 3-cells; no literal compatible-cut equality follows without transforming the source. A seam rephase conjugates D but changes Q; avoid this circular pair comparison altogether. This proof supplies actual unsigned gluino quadratic coercivity only, not centered gauge tree or full nonlinear Step08.

## 1. Exact odd-cell sign and uniform Poincare

Use actual coarse fermion links V=fermionLinks(U), fine fermion lattice side 3N, corner cell y with coordinates 3x and its 81 sites y+d, d∈{0,1,2}^4. Inside each corner cell use the actual ordered coordinate corner paths of Cells.frame. Signed parallel transporter T_s(d) is product of gluinoLink cut V (unitary adjoint matrix including scalar ±1 seam). Unsigned T_u(d) uses adjoint V alone. Both unitary; T_u(d)=s_d T_s(d) with s_d∈{±1}. The cut sign depends only on the traversed coordinate's equality to cut_i, so s_d=∏_{i=0}^3 s_i(d_i), each factor one sign on each of the three coordinate offsets. Thus S=∑_d s_d=∏_i ∑_{r=0}² s_i(r), and every odd sum is ±1 or ±3. Exactly |S|≥1 for ANY actual cut including four AP seams crossing the cell. This is why b=3 is special; an even cell may have cancellation.

For one spin component set v_d=T_s(d)ψ(y+d), v_0=ψ(y). The difference v_d−v_0 is a sum over at most 8 actual signed tree edge differences after unitary transport. Let D_C=∑_{tree edges e in this cell}||gluinoLink(e)ψ(end e)−ψ(start e)||². Then ||v_d−v_0||²≤8 D_C, ∑_d ||v_d−v_0||≤81 sqrt(8D_C). The unsigned corner row with literal normalization is Q_u ψ=(1/9)∑_d T_u(d)ψ(y+d)=(1/9)(S v_0+∑ s_d(v_d−v_0)). Consequently
 ||v_0|| ≤9||Q_u ψ|| +81 sqrt(8 D_C)
 ||v_0||² ≤162||Q_u ψ||² +16·81² D_C.
Since each ||ψ(y+d)||=||v_d||,
 ∑_d ||ψ(y+d)||² ≤2·81 ||v_0||² +16·81 D_C
 ≤26244 ||Q_u ψ||² +(32·81³+16·81)D_C.
Sum over disjoint cells and four spins. Actual tree edges disjoint between cells, and D_C is bounded by the full forward signed hopping difference norm. Thus uniformly in volume, arbitrary AP cut, arbitrary gauge V,
 X=||ψ||² ≤ C0(∑_i||(hopping cut V i−I)ψ||² +||Q_u ψ||²).
This is the exact replacement of GluinoGap.gluino_poincare, NOT an assumption of unsigned parallel constancy or a seam relocation. No small field needed for this Poincare inequality.

## 2. Literal centered row geometry

The actual Step06 cellSite x d=3x+1+shift(d), same 81 sites as corner y=3x. centerSite(fineSite x)=6x+3=fineSite(3x+1). Exact toCell2 d transport on fine doubled gauge U is the corresponding unsigned transport of V=fermionLinks(U) from center spin site to site (each ±2 fine traversal is precisely two-hop V, backward inverse). Thus Q_act=blockGluino U is rectangular coarse row with coefficient1/9, same disjoint support; spin identity. Let R_y be adjoint of any fixed bounded path from center to corner, a unitary identification of the output row. For sufficiently small fine plaquette norm ||U_p−1||≤ε, any center→site path and center→corner→site path differ by a bounded number of elementary contractible cell plaquette swaps, including actual backward paths; hence their SU2 transports differ by O(ε) operator norm. The adjoint representation difference has the same bound by conjugation telescoping. Each row difference is finite support on one 81-site cell; Cauchy–Schwarz and disjoint cells give global operator norm
 ||Q_act−R Q_u||≤C1 ε
uniform volume (no seam in either unsigned transport, so no sign error). Therefore ||Q_u ψ||²≤2||Q_act ψ||²+2C1²ε² X. Insert in Poincare and absorb 2C0 C1² ε² X≤X/2 by choosing fixed small ε. Obtain
 X ≤ C2(∑ signed hopping difference squares + ||Q_act ψ||²)
with C2 independent volume/cut.

The fine two-hop coarse plaquette is product of four transported fine plaquettes; hence regularity and adjoint plaquette bound η≤C3 ε for actual V. This uses actual geometry no equality to an undoubled Wilson target.

## 3. Same original spectral algebra gives actual literal gluino gap

The exact author GluinoGap.gluino_gap proof after GluinoGap.difference_bound and overlap_real uses only the Poincare inequality, regularity, and band/plaquette η. Set D=||overlap cut V ψ||², Q=||Q_act ψ||². Native bound ∑ signed hopping difference squares ≤60η X+52 sqrt(D) sqrt(X), and Re<ψ,overlap ψ>=D. Choose η so 60η C2≤1/4. Young 52 C2 sqrt(D X)≤X/4+(52C2)²D then yields X≤4(C2+(52C2)²)(D+Q). Actual rectangular Q_act^*Q_act has real expectation Q. Hence
 Re<ψ,(overlap cut V+Q_act^*Q_act)ψ> ≥ c||ψ||², c=1/[4(C2+(52C2)²)]>0
for actual arbitrary AP cut, sufficiently small literal fine plaquettes. This extends Step07's linear gluino gap to the true Step06 row despite the seam, without asserting un-rephased equality of signed matrices. It is stronger than merely increasing PSD penalty by factor81 on a compatible-cut reference. It is not the nonlinear effective Hessian/determinant bound or full Step08 gauge centered tree; formal port requires a replacement unsigned Poincare lemma plus actual finite two-hop/path O(ε) source comparison, then reuse unchanged algebra.

Review basis exact author current Step07 and Transport definitions on 27e9295f; all code lines read local author snapshot and prior exact source pins. Independent peer requested before public scope. No score.