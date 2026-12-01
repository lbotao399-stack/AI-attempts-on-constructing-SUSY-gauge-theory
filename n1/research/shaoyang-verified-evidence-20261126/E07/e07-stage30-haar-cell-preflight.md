# E07: one-link Haar cell error and cost

Independent calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. This uses the fixed $3^4$ Stage30 thermal torus and the [reviewed anisotropic link bounds](e07-stage30-anisotropic-linkbox.md). It is a single-coordinate preflight: no 324-link physical Haar integral, complement estimate, or continuum conclusion is claimed.

## Exact mass and error of a cell

Write $U=\cos\alpha\,I+i\sin\alpha\,\widehat n\cdot\sigma$ for $0\le\alpha\le\pi$. Fundamental operator-norm chord distance from a cap center is $d=2\sin(\alpha/2)$. Normalized Haar mass of a full cap is independent of its center:
$$
 \mu(B_d)=\frac{2}{\pi}\int_0^{2\arcsin(d/2)}\sin^2 t\,dt
 =\frac{\alpha-\sin\alpha\cos\alpha}{\pi}.
$$
For $0<d\le0.02$, use $d\le\alpha\le1.001d$ and $t^2-t^4/3\le\sin^2t\le t^2$ to bound this mass between $(2/\pi)(d^3/3-d^5/15)$ and $(2/(3\pi))(1.001d)^3$. A clipped cell needs its actual mass.

Let $w=\exp(-S_W/g^2)N$, with the original oriented physical Pfaffian $N>0$ on the audited cap, and $C$ one normalized source component. An unnormalized minor already includes $N$; multiply it only by the Wilson factor. For a cell of mass $\mu$, radius $d$, and center values $w_0,C_0$, use $|C-C_0|\le Ld$ and $|\log(w/w_0)|\le kd$, $k=8(100/47)+24/g^2$. Then
$$
 \left|\int_{\rm cell}w-\mu w_0\right|\le\mu w_0(e^{kd}-1),\qquad
 \left|\int_{\rm cell}wC-\mu w_0C_0\right|
 \le\mu w_0[|C_0|(e^{kd}-1)+e^{kd}Ld].
$$
The positive cell weight also gives $|\int wC/\int w-C_0|\le Ld$. To fit a source subtraction $c=B/F$ from the cell integrals with center ratio $c_0=B_0/F_0$, the propagated error is at most $(L_B+|c_0|L_F)d/(|F_0|-L_Fd)$ if the denominator is positive. If the comparator interval crosses zero, report unresolved. None of these estimates permits dropping the original signed weights outside the audited region.

## One-link numerical preflight

At $x=(0,0,0,0),y=(1,1,1,1)$, fix $m=-1/2592,g=1$; set two direction-1 links originating at $x+e_2,y+e_2$ to $\exp(0.012 T_3)$ and all other links to identity. Vary only the link $((0,0,1,1),2)$; it misses the clovers, corner forest, and cubic site. The slopes are $L_F=2.09$, $L_B=2264$, and this link starts at the center of the allowed $0.01$ cap.

| Separate quantity | Measured center magnitude | Radius with 10% uniform absolute variation | Full one-link cap cover, at least |
|---|---:|---:|---:|
| Clover comparator | $1.04743\times10^{-7}$ | $5.01164\times10^{-9}$ | about $7.94\times10^{18}$ caps |
| Cubic component | $8.99973\times10^{-10}$ | $3.97515\times10^{-14}$ | about $1.59\times10^{34}$ caps |

The bound divides the full allowed Haar volume by the maximum smaller cap mass; overlap cannot help this count. Actual radii in the table are diagnostics derived from floating center values. Given a prescribed exact absolute tolerance $\epsilon$, substitute $d=\epsilon/L$ directly. This is a cost bound for the stated **uniform-radius certification using these slopes**, not for local derivative certificates, nonuniform error allocation, or analytic integration. The $0.01$-cap product over 324 links has only about $10^{-2162.13}$ reference Haar mass; this number is not the tilted physical mass.

Replay: from this directory, use the existing pointwise fixture and install NumPy, SciPy and mpmath; then run the following. It computes the frozen pointwise values, cap mass and cover ratios, not a numerical Haar integral.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 e07_stage30_haar_cell.py
~~~
