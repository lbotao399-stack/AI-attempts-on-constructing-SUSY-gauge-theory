# X3: deeper native regular asymptotic in probability

The [ambient shallow-floor estimate](x3_native_ambient_truncated_sign_1542.md) supplies the starting cubic. Use original positive p0, actual Z0, physical AP overlap and fixed x,y=x+R e4 with 1≪R≤β^1/128. This improves the inverse floor for convergence in probability and good-event L¹. It does not prove unconditional L¹/signed asymptotic at the new floor, or any exact mixed-zero statement.

## True good-box local projector suppression

Choose auxiliary m_a=β^-17/160, λ=β^-8/25, S=C m_a^-1 log β, and G the event every actual plaquette in an S-box around the two marks has chord ≤λ. This is separate from the smaller good box used for the base signed asymptotic. Use the established all-N original p0 plaquette tail C[α/(βλ²)+e^-cβλ²+V^-1], α=β^-1/15(1+log β)^2, and actual translation/union. The complement probability is O(β^-1/600 (1+log β)^6)+negligible, since 4·(17/160)+2·(8/25)=213/200=1.065 and 16/15−213/200=1/600. This tends to zero. No fixed microscopic template is required. Genuine local axial gauge gives δ=C Sλ=O(β^-171/800 log β) (8/25−17/160=171/800), and δ² decays faster than m_a⁴.

On G let H be the selfadjoint overlap dilation [0 D;D* 0], and R_m=(H−i m_a)^-1, with true flat AP comparison R_f. For the actual low spectral projector of |D|≤m_a, use the pointwise operator inequality
    1_{H²≤m_a²} ≤ 8 m_a⁶ |R_m|⁶.
For either literal unit local source e_z in the correct doubled block, the free AP Fourier estimate gives ||R_f³ e_z||≤C m_a^-1 (4D inverse power six in its squared norm). To compare the powers use the exact telescoping sum
    R_m³−R_f³ = Σ_{i+j=4, i,j≥1} R_m^i(H_f−H)R_f^j.
The true global massive resolvent norm is ≤1/m_a for both, and ||R_f^j e_z||≤C m_a^(-(j−1)) from its free one-leg norm. For inputs in an inner subbox the actual D difference has full-column operator bound O(δ)+Ce^-cS by true Wilson sign endpoint locality and a separated outside output split, as in the mark-box proof. On the remaining part of R_f^j e_z, use its actual CT weighted tail O(m_a^-j e^-c m_a S). Thus ||(R_m³−R_f³)e_z||≤C δ m_a^-3 plus negligible fixed powers (choose the fixed C in S large). No inverse of the massless soft spectrum appears here.

With fixed local spin/color multiplicity, this proves actual chiral leverage at BOTH literal marks
    tr[1_z P^±_{σ≤m_a}] ≤ d := C (m_a⁴+δ²)=O(β^-17/40),   z=x,y,
on G. It holds for arbitrary true weak-curvature fields within the box, and arbitrary actual admitted exterior. If t≤b0=β^-1/8<m_a, every lower dyadic band inherits this marked cap.

## Real three-line estimate on G and consequence

Expand the regular cubic difference of hard floors b0 and b<b0 by the number j=1,2,3 of actual low legs in [b,b0). As in the native dyadic bridge, use a true positive marked spectral envelope on the smallest band s and its normalized expected count divided by V (drop 1_G only on this nonnegative envelope before translation). But on G, each of the other j−1 LOW legs at scale t has fixed crossed kernel ≤C d/t, since both local chiral projectors have leverage ≤d. High legs retain operator bounds ≤C/b0. Summing the other dyadics geometrically as before yields
    E_{p0}[1_G |j-soft difference|]
        ≤ C d^(j−1)[ b0+(β^-1+V^-1) b^-j b0^(-(3−j)) ].
This is a same-law estimate; the event is not assumed translation invariant and the signed source is not translated.

At b=β^-0.59, the thermal exponent in the j=3 term is −1−2(17/40)+3(.59)=−.08; j=2 is −1−17/40+2(.59)+1/8=−.12, and j=1 is −1+.59+1/4=−.16. All are strictly below −9/128. Combining with the proven base floor L¹ gives
    E_{p0}[1_G |T(B_b)−T_free|] = o(R^-9),
and therefore R^9[T(B_b)−T_free]→0 in probability on the *original* regular law, since P0(G^c)→0. The previous unconditional L¹/signed result through q≈.332 stays valid independently. Here there is still no estimate on the potentially large b^-3 raw cubic on rare bad histories, so concentration does not imply the full signed asymptotic or score, and does not control exact mixed-zero raw. No scoring change.

## Parameter optimization within the same argument

The fixed exponents above give a concrete \(q=0.59\) witness. More generally take \(m_a=\beta^{-r}\), \(\lambda=\beta^{-3r}\), \(0<r<8/75\), and \(S=Cm_a^{-1}\log\beta\). The bad probability is \(O(\beta^{10r-16/15}(1+\log\beta)^6)+o(1)\), so it vanishes. The local bound is \(d=O(\beta^{-4r}(1+\log\beta)^2)\). Here \(m_a>b_0\) and the entire lower band inherits the projector estimate. For \(b=\beta^{-q}\), the three thermal error exponents are
\[
 -1+q+\tfrac14,\qquad -1-4r+2q+\tfrac18,\qquad -1-8r+3q .
\]
Demanding that each lie strictly below \(-9/128\) lets \(r\) approach \(8/75\) and gives every
\[
 \tfrac18\le q<\frac{1+64/75-9/128}{3}
             =\frac{17117}{28800}\simeq0.594340 .
\]
The third exponent is limiting; the first and second still have a strict power margin at this supremum. In particular one can choose any fixed such \(q\) before choosing \(r\). This is an endpoint for the present good-box norm estimate, not a limit on the observable or its actual tails.
