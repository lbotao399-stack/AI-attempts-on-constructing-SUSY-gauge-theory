# Matched spatially summed electric slope and magnetic baseline

Use the same three active links at times \(0,2,17\) of the [fixed-geometry electric slope](WARD_N48_FIXED_GEOMETRY_CENTERED_E_SLOPE.md). For the linear clover current with spin matrices \(\gamma_\mu\gamma_\nu\), only the electric part is nonzero at source time 1. At reader time 17 the central electric leaves cancel, so only the magnetic part remains. At shifted reader times 16 and 18, the magnetic part vanishes. At a fixed spatial site the nonzero electric and magnetic reader supports do not coincide. Thus use the **same spatial summation** for the complete linear current in both reads, not division by a pointwise coefficient from a different background.

The source sum is over the two endpoints \(x,x+e_1\). For the slope, include both reader endpoints of this spatial link at each shifted time. For the center, sum the transverse corners \(x,x+e_1\) shifted by \(\pm e_2\) or \(\pm e_3\). With reader displacement \(re_1+ye_2\), source displacement \(ae_1\), link \(s\) and reader clock \(\ell\), the charged trace uses the ordered kernels
\[
 G_{\ell-s}((r-u)e_1+ye_2)\, V_u\,G_{s-17}((v-w)e_1)\,V_w\,G_{16}((z-a)e_1).
\]
Here \(u,v,w,z\) are the ordered endpoint selectors used in the linked coefficient formula. Extract the \(\gamma_0\) component for the electric slope with \(y=0,\ \ell=16,18\), source-time weights \(-1/2,+1/2\). For the magnetic baseline at \(\ell=17\) extract the transverse \(\gamma_2\) component with weights \(2y(-1,+1)\), the factor two counting the equal transverse planes. The corresponding Pfaffian contribution uses \(16[(A_1-C_1)^2+B_0^2](17-s)\) times the same component of the direct \(G_{\ell-1}\) kernel. Both original AP images were included.

Outward interval replay on the full \(48^3\) momentum grid gives the following degree-four numbers, before the same clover and spatial-current prefactors:
\[
 \text{centered }E\text{ slope}\in(2.623226715,2.623226721)10^{-20},\qquad
 \text{central }B\text{ baseline}\in(1.031567139,1.031567143)10^{-20}.
\]
The ratio lies in \((2.54295295,2.54295298)\); the common flat Pfaffian, equal-radius fourth power and spatial normalization cancel. This is a matched small-radius leading coefficient in lattice time units, not the full Wilson–Majorana integrated Ward quotient. Higher-order terms and the complete nonlinear contact readouts are not supplied by the fixture.
