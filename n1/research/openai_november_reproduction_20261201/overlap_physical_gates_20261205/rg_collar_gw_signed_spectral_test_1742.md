# Native collar spectral test: the real part does not control the signed readout

This is a deterministic diagnostic for the massive seam problem, not a result on the frequency distribution of the warm-bath gauge law. The mass is the physical overlap interpolation \(D_m=m+(1-m)D\).

Let \(D\) be normal with \(D+D^\dagger=2D^\dagger D\). Put \(T=|D|\), \(Y=(D-D^\dagger)/(2i)\), and \(H_m=m^2+(1-m^2)T^2\). The scalar functions of \(T\) commute with \(Y\), \(Y^2=T^2(1-T^2)\), and for any self-adjoint collar multiplier \(B\),
\[
 \operatorname{Re}(BD_m^{-1}B)=\frac{B^2+m BH_m^{-1}B}{1+m},
 \qquad
 \operatorname{Im}(BD_m^{-1}B)=-(1-m)BYH_m^{-1}B.
\]
On the exact-kernel complement these formulas hold with all operators compressed there; the omitted term in the full resolvent is \(m^{-1}BP_{\ker D}B\). Suppose the relevant spectral distribution on the complement obeys \(\|BE_{(0,t]}(T)B\|\le C t\) for \(0<t\le1\). The low band \(0<T\le m\) then contributes \(O(1)\) to the massive real part. In each shell \(t/2<T\le t\), \(t\ge m\), the contribution is \(O(m/t)\), giving a uniform real-part bound. Also \(\|D_m^{-1}B\|^2=\|BH_m^{-1}B\|=O(m^{-1})\), likewise on the other side. The imaginary part has a bound \(O(1)\) per shell, which by this argument only gives \(O(1+\log(1/m))\).

The logarithm cannot be removed using only the spectral distribution and GW/chiral identities, even if the projection commutes with chirality. To see this, let the finite direct sum of two-dimensional blocks use \(s_j=2^{-j}\) for \(j=1,\ldots,J\), with
\[
 D_j=s_j^2 I+i s_j\sqrt{1-s_j^2}\,\sigma_1,\qquad \Gamma=I_J\otimes\sigma_3 .
\]
This satisfies \(\Gamma D\Gamma=D^\dagger\) and the normal GW relation, with no kernel. Take \(v_j=\sqrt{s_j/(\sum_{\ell=1}^J s_\ell)}\) and \(B=|v\rangle\langle v|\otimes I_2\). For each \(t\), the tail sum of \(s_j\le t\) is at most \(2t\), so the stated spectral bound holds uniformly. At \(m=2^{-J}\) every shell contributes with the same \(\sigma_1\) sign; the coefficient in absolute value is bounded below per shell since \(s_j^2/[m^2+(1-m^2)s_j^2]\ge1/2\) and \(\sqrt{1-s_j^2}\ge\sqrt{3}/2\). The imaginary norm grows linearly in \(J\). This abstract example is not an overlap gauge configuration and does not establish logarithmic growth in the physical bath.

At the ordinary AP clock \(m=a/N\), a strategy based on positive boundary spectral counting must therefore also control the signed, matrix-valued shell sum for the imaginary Calderón readout, or use another seam inversion norm that does not require that sum. For comparison, a genuine shell estimate \(\|BE_{(0,t]}B\|\le C t^{1+\epsilon}\) at all scales above \(m\), together with the corresponding bound at \(m\), makes both parts summable. No such physical estimate is assumed here.
