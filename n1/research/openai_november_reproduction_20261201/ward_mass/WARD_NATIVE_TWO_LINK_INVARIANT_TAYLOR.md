# Exact invariant Taylor recurrence for arbitrary true two-link exterior staples

For a genuine adjacent pair with its actual exterior frozen, use normalized quaternion Haar on \(S^3\) and the exact Wilson exponent \(h\cdot x+k\cdot y+J x^T O y\) with the real exterior-dependent \(O\in O(4)\). Rotate the second link and all its source polynomials by the same \(O\), so that the exponent is \(h\cdot x+k'\cdot y+Jx\cdot y\), \(k'=Ok\). This is the same law used by the native two-link tangent sampler, but here it generates *joint moments*, including those for complete signed rows and their products. It does not require aligned staples or continuity near a dominant peak.

Let \(H=h^2,K=(k')^2,C=h\cdot k'\). With \(Z_0(s)=\sum_{r\ge0}s^r/(4^r r!(r+1)!)\) the unit quaternion vMF normalizer, the coupled partition is
\[
 Z(h,k',J)=\sum_{n=0}^\infty\frac{J^n}{n!}\mathscr D^n\,[Z_0(H)Z_0(K)],
 \quad
 \mathscr D=\sum_{i=1}^4\partial_{h_i}\partial_{k'_i}.
\]
Differentiate under the original compact Haar integral. Thus \(\mathscr D\) inserts exactly the shared plaquette reader \(x\cdot y\), with its original positive \(J\); there is no expansion of the gauge law into independent target links.

On invariant monomials the entire recurrence is two-term:
\[
 \mathscr D(H^aK^bC^c)
 =4ab H^{a-1}K^{b-1}C^{c+1}
   +c(2a+2b+c+3)H^aK^bC^{c-1}.
\]
Indeed \(\partial_{k'_i} F=2k'_i F_K+h_i F_C\), whence \(\mathscr D F=4CF_{HK}+2KF_{KC}+2HF_{HC}+CF_{CC}+4F_C\). At each step a zero coefficient deletes the corresponding branch. For any multidegree \(p,q,n\) in \(h,k',J\), start from the **single** monomial \((a,b,c)=((p+n)/2,(q+n)/2,0)\) and its two vMF coefficients, or give zero if either half-degree is not an integer. There are at most \(n+1\) values of \(c\) and at a fixed step each fixes \(a,b\), so pair each \(n\)-step replay with only \(O(n)\) stored scalars. The output times \(1/n!\) gives the exact coefficient of \(J^n\) at these two staple degrees. No axis determinant or inverse of \(H,K,C\) ever occurs. Orthogonal, collinear and zero staple cases use the same recursion.

A monomial mark \(p(x,y)\) applies \(p(\partial_h,\partial_{k'})\) before evaluation; hold its measured coefficients frozen when varying fake sources. For example a single marked \(x_i\) uses \(2h_i\partial_H+k'_i\partial_C\) on the invariant partition. Full bounded-degree signed Ward/Pfaffian polynomials or their products therefore use the same scalar recurrence before their actual tensor contraction. This does not divide the insertions by a sampled Pfaffian or \(Z\) until the final original conditional normalization. A rotated tensor is pulled back through the real \(O\); dropping the rotation of the mark would be an incorrect transport approximation.

For any such coordinate monomial the absolute error from omitting \(n>M\) is bounded by \(e^{|h|+|k'|}\sum_{n>M}|J|^n/n!\), because the monomial is bounded by one and all Taylor remainders are taken inside the compact integral. The same reasoning bounds independent exponential Taylor truncations in \(h\cdot x,k'\cdot y\) using their actual \(|h|,|k'|\). These absolute tails can be kept in scaled units and divided only by a separately certified positive tilted partition lower bound. For a linear combination of mark tensors use the coefficient norm or a sharper actual bound on the original mark. Interval cancellation and growth with exterior size must be audited before drawing physical conclusions. In particular this exact generator does not itself provide fast unrestricted Haar integrals, mixing, or physical sign.

The companion independent spherical-moment replay checks 3,213 exact modular identities: unmarked mixed coefficient recurrence and original one-coordinate marked derivatives, including collinear, orthogonal and zero fields. It compares directly against multinomial expansion of the shared matrix exponential and independent exact Haar moments before the tilt. No same-exterior numerical continuation or score claim is made in this packet.
