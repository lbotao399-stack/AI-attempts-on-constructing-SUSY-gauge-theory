# Sharp three-arc absolute-leg tail at the native Ward clock

Use the original propagated source span, with complete AP adjoints and original positive physical transfer \(T\). As in WARD_NATIVE_RELATIVE_TAIL_INPUTS.md, take \(A_j\) for \(j=0,1,2\) to be the original raw marked Gram with \(j\) extra native transfer steps on a chosen leg, normalized by **the original \(Z_N\)** and \(L^j\), \(L\ge\|T\|\). Keep the original spatial lattice, bare parameters and coherent source prescription; only the thermal circumference of the extra-step reading changes. Then \(A_j=\int q^j\,dM(q)\) for \(q=T/L\) on the chosen leg. This is a positive matrix measure on \([0,1]\). Ordinary fixed-circumference clock shifts measure energy differences, not these absolute-leg moments. No interacting inputs are supplied here.

## Sharp scalar full support calculation

For each normalized nonzero scalar direction, put \(m=A_1/A_0,\ s=A_2/A_0\), so \(m^2\le s\le m\). For \(r\in(0,1)\), the **maximum possible** relative left-tail mass \(q\le r\) is
\[
 \begin{cases}
 1,&m\le r,\ s\le r m,\\[2pt]
 (s-m^2)/(s-2rm+r^2),
    &m>r,\ s\le(1+r)m-r,\\[2pt]
 1-(s-rm)/(1-r),&\text{otherwise}.
 \end{cases}
\]
This charges any endpoint atom \(q=r\) to the high-energy/omitted side. It is conservative for a strict tail and exact for the closed relaxation.

In the first case use support \(\{0,s/m\}\) with mean \(m\) (the zero-mean case is simply the atom at zero). In the second, take \(h=m+(s-m^2)/(m-r)\in(r,1]\). The polynomial \((q-h)^2/(h-r)^2\) majorizes the tail indicator globally; it is 1 at \(r\) and zero at \(h\). The probabilities equal the displayed upper value at \(r\) and its complement at \(h\), reproducing both moments. In the third, use \(1+q(r-q)/(1-r)=(1-q)(1+q-r)/(1-r)\), another global majorant, equal to the indicator at \(0,r,1\). The optimizer puts masses
\[
 w_1=\frac{s-rm}{1-r},\qquad
 w_r=\frac{m-s}{r(1-r)},\qquad
 w_0=\frac{r+s-(1+r)m}{r}
\]
at the three atoms. The third-case assumptions give \(w_i\ge0\), including the coincident regime boundaries. The exact checker reconstructs all masses and both moments; 36,864 exact comparisons over 6,144 scalar moment fixtures, with all regimes exercised. This bound can be smaller by arbitrarily large factors than applying a fixed degree-two binomial at a narrow upper spectral band.

The same fixed majorants give rigorous simultaneous Loewner bounds
\[
 M([0,r])\preceq A_0,\quad
 M([0,r])\preceq (A_2-2hA_1+h^2A_0)/(h-r)^2\quad(h>r),\quad
 M([0,r])\preceq A_0-(A_2-rA_1)/(1-r).
\]
A rational \(h\) gives a simple certificate for outward intervals. Direction-specific optimal \(h\) is not a simultaneous operator infimum unless one explicitly handles all scalar directions.

## Exact matrix completion with the same three arcs

For each branch \([l,u]=[0,r]\) or \([r,1]\), its candidate three moment matrices \(Y_0,Y_1,Y_2\) come from a positive matrix measure on that closed interval iff
\[
 \begin{pmatrix}Y_0&Y_1\\Y_1&Y_2\end{pmatrix}\succeq0,\qquad
 (l+u)Y_1-Y_2-luY_0\succeq0 .
\]
This is the explicit degree-two matrix dilation of WARD_HEAVY_FOLDED_MIDPOINT_CONE.md after the affine interval change; it allows singular moment lists. Let \(Y_j\) supply the omitted branch on \([0,r]\) and \(A_j-Y_j\) the other branch on \([r,1]\); impose the two displayed constraints for each branch. Then maximizing \(v^\dagger Y_0v\) is the exact abstract closed optimal matrix-tail certificate for any fixed direction \(v\). The upper bound is exact even with shared endpoint \(r\): if \(r\) mass sits on the right branch, assign it to the left to improve a positive-semidefinite objective. Matrix uncertainty intervals can enter these same constraints.

This really retains cross-direction information. For \(A_0=I\), \(A_1=\operatorname{diag}(1/4,3/4)\), \(A_2=A_1^2\), the variance operator is zero. Multiplication by \(q\) then preserves the two-dimensional compressed source space (the squared outside block is \(A_2-A_1^2\)), so the unique matrix measure is the spectral measure of \(A_1\). At \(r=1/2\) the omitted tail is \(\operatorname{diag}(1,0)\), exactly \(1/2\) in direction \((1,1)/\sqrt2\); the scalar moment relaxation for that same direction gives \(7/8\). Thus separate directional estimates may fail to use available native covariance. No cone result establishes the unrestricted heavy sign without actual raw AP data.
