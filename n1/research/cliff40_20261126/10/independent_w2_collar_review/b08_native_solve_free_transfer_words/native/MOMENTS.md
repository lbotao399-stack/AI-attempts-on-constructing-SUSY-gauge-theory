# Solve-free physical spectral witness at the native N36 transfer epoch
Same β,m,v, native ordinary AP T=Tbar,O=Obar and C0=M R M as prior DUAL/RATIO/RECEIVER. Let x=M^-1vΩ, y=M^-1vp, Z=Tr_phys T^36. Eq20 exact physical HS bound uses T^(17/2) C0 T^(17/2) and coefficient 6/(36³ Z). In particular, testing this HS operator against T^(1/2)x,T^(1/2)y gives the finite, no-spectrum inequality
 A ≥ [6/(36³ Z)] |B_9|²/(J D_v),
 B_9=<T^9x,C0 T^9y>=<T^8 x,[T,O]T^8y>.
Here <x,Tx>=<vΩ,K_n vΩ>=J, while <y,Ty>=<vp,K_n vp>≤D_v by symmetric kernel and pointwise 2||p(U)||||p(V)||≤||p(U)||²+||p(V)||²; positivity of T suffices, no artificial sign of raw p kernel. Other terms in thermal comparison are untouched. B_9 is a difference of two ORIGINAL finite transfer words,
 <x,T^9 O T^8 y>−<x,T^8 O T^9 y>,
 with exact 36-slice Z; no inverse, no whole system eigenbasis and no fractional powers to evaluate. Initial x,y dressing in these words can be removed exactly in their matrix representation: x=M^-1 vΩ,y=M^-1vp, T^j y=M(K_n G)^(j−1)K_n(vp) for j≥1, similarly for x. For B_9, its divided form can equivalently be computed as
 <G(K_n G)^8 K_n(vΩ), R G(K_n G)^8 K_n(vp)>.
The displayed expression contains real compact gauge integrals and Fock matrices only, including every original F and source row. Efficacy/cost of evaluating these words at N36 was NOT measured.

One can first test the true spectral-deficit hypothesis with only nonnegative directional moments, in the SAME T scale. For positive a put H=(T/a)^9, w_x=Hx,w_y=Hy. For z=x or y the exact squared loss is
 Δ_z²=m0(z)−2m9(z)/a^9 +m18(z)/a^18, m_j(z)=<z,T^j z>.
The moment m0 has explicit vF^-1 in its quadratic form, hence no inverse Wilson factor; all m_j with j≥1 are bare explicit finite words with the M^-1 at the boundaries canceled. These are same-normalizer positive moments, not an assumed spectral gap. For example choose a^-9=(m9(x)+m9(y))/(m18(x)+m18(y)) if denominator positive, which exactly minimizes Δ_x²+Δ_y²; or use per-direction independent a_x,a_y. Exact lower propagation:
 Re<a_x^-9 T^9x,C0 a_y^-9 T^9y> 
 ≥ (2κ)^−1/2 D_v/2593 − Δ_x ||C0 y|| − Δ_y ||C0† (a_x^-9 T^9x)||.
The norm products are two directional same-law receipts, not global ||C0||. This identity supplies a diagnostic: tight normalized Cauchy ratios m9²/(m0 m18) imply useful near-scale concentration, but the first moment or D_v/Z alone does not. With the directed right-hand side b>0, B_9 has lower bound (a_x a_y)^9 b. Test against needed A_req by verifying (a_x a_y)^18 b² > A_req·36³ Z J D_v/6, or input a directly evaluated B_9 into the first gate. For a numerical receipt, upper rather than lower Z,J,D_v is required in this final inequality; the existing lower D_v/Z may be used only to build b, not to reverse this inequality.

The actual old evidence supplies identities for the two denominator directions, not m9 or m18 (nor the marked B_9). No evaluated native N36 forward word or proof of useful concentration alleged here. Provides precise alternative to nine shifted solves per direction and a falsifiable directional-moment condition. No Git or native sampling.
