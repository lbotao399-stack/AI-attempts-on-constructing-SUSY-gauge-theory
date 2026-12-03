# Nonaligned Wilson pair minorization from the effective fields

Extend the [aligned adjacent-pivot reference](RG_ADJACENT_PIVOT_MINORISATION_AND_SIGNED_CONTACT.md) without rotating the two staples into independent backgrounds. Suppose the frozen pure Wilson density of a pair of active quaternions has exponent \(\beta L\) with
\[
 L(u,v)=A\cdot u+B\cdot v+c\,u\cdot Rv,\qquad \|u\|=\|v\|=1,\quad R\in O(4).
\]
This form holds when every varied plaquette in the selected two-link conditional has degree at most two in the two active links; the real trace of a plaquette linear in each quaternion gives a bilinear coefficient, and actual frozen links fix the effective \(R\). No Wilson coupling is removed.

At a joint maximizer with nonzero effective norms let \(h=|A+cRv_*|,\ k=|B+cR^Tu_*|\), so \(A+cRv_*=h u_*\), and similarly for \(v_*\). Put \(x=1-u\cdot u_*,\,y=1-v\cdot v_*\). Expanding the two differences gives the exact deficit
\[
 L_*-L=h x+k y-c(u-u_*)\cdot R(v-v_*).
\]
Here \(\|u-u_*\|^2=2x\), so the last term has magnitude at most \(\tau(hx+ky)\), \(\tau=|c|/\sqrt{hk}\). If \(\tau\le\tau_0<1\), the unnormalized density is sandwiched between products of stiff and loose central Wilson heatbaths, recentered at \(u_*,v_*\), with strengths \(\beta(1\pm\tau_0)h,\beta(1\pm\tau_0)k\). Divide the lower kernel by the **upper** product normalizer for the minorization, and divide the upper kernel by the **lower** one for upper domination. If \(h,k\) are in a compact positive range these ratios are uniform via the Haar-cap normalizer \(Z_s\asymp(1+s)^{-3/2}\); the joint sup density is \(O((1+\beta)^3)\). Thus the same product construction supports the pointwise rare-pattern bound while retaining a nontrivial correlated remainder.

## A certificate before solving for a maximizer

The frozen exterior satisfies a simple sufficient test if \(a=|A|-|c|>0,\ b=|B|-|c|>0\) and \(ab>|c|^2\). The two coordinate alignment maps have Lipschitz constants at most \(|c|/a\) and \(|c|/b\): for nonzero \(X,Y\), their normalized difference is no larger than \(\|X-Y\|/\min(|X|,|Y|)\), as is seen by expanding the squared distance into radial and angular parts. Alternating exact alignment gives a contraction on one sphere with factor \(q=|c|^2/(ab)<1\). Its fixed point is the unique global maximizer by the strictly positive deficit bound, and an approximate fixed point with residual \(\eta\) has location error at most \(\eta/(1-q)\). Even without computing the maximizer exactly, \(\tau\le |c|/\sqrt{ab}\) gives a uniform verified constant from the known exterior. As a sanity check, in the nonparallel example \(A=(4,0,0,0), B=(0,3,0,0), R=I,c=1\), the tested contraction upper bound is \(1/6\); numerical alignment gives \(h\simeq4.396,\ k\simeq3.362\). The proof needs neither that floating value nor a statistical test.

For a fixed finite bilinear active graph use \(h_i\) from each joint effective field and \(x_i=1-u_i\cdot u_{i,*}\). Defining \(M_{ij}=\sum_{\text{shared couplings }ij}|c_{ij}|/\sqrt{h_i h_j}\) off-diagonal, the magnitude of the interaction deficit is bounded by \(\rho(M)\sum_i h_i x_i\), by the Rayleigh bound with coordinates \(\sqrt{h_i x_i}\). If \(\rho(M)<1\), the same normalized product sandwich applies (uniform for a fixed number of active links and bounded constants). A quick sufficient exterior-only criterion replaces \(h_i\) by \(|A_i|-\sum_j|c_{ij}|\) when all these lower bounds are positive.

Neither the pair nor graph test estimates how often the qualifying exterior occurs in the native signed law. The product component is for mixing; its comparison does not replace the actual cross-contact or supply the necessary signed, current-relative mark estimate.
