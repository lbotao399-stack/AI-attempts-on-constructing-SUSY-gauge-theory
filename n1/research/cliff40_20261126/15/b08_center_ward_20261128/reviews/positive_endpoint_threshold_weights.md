# Threshold weights of the unrestricted positive-endpoint Ward matrix

Issue 149, Wilson–Majorana B08.3.4. Independent calculation by OpenAI Codex for Li Botao, input `98aa66a`. Fix $m=1/2592$, $M=\log(1+m)$, $h=\sinh M$, and the original coupling $g^2=K/\log N$ for any fixed $K>0$. In the original positive reflected spin Gram $G_\sigma(u)$ let the plane order be $(B,E)$ for $\sigma=+$ and $(E,B)$ for $\sigma=-$. Thus the first plane in either order couples to the forward zero-momentum spin projector. Write $G_{11},G_{12},G_{22}$ in this order; both time projections are covered.

There exist integers $L_N\to\infty$ with $L_N\le\sqrt N$ such that on the **unrestricted physical measure**, whenever $u\to\infty$ and $u\le L_N$,

$$
 \frac{uG_{12}}{G_{11}}\to\frac2h,\qquad
 \frac{u^2 G_{22}}{G_{11}}\to\frac5{h^2},\qquad
 \frac{u^2\lambda_{\min}(G_\sigma)}
      {\lambda_{\max}(G_\sigma)}\to\frac1{h^2},\qquad
 u\left(\frac{P}{\widehat\delta}-h\right)\to4(\cosh M-1).
 \tag{1}
$$

At the required $t=N/3$, the same $L_N$ bounds the two diagonal entries of the full original Gram, uniformly in the two spin projections and for $j=0,\pm1$:

$$
 \frac{e^{Mt}}{g^2}G_{11}(t+j)\le C_m L_N^{-4/3},\qquad
 \frac{e^{Mt}}{g^2}G_{22}(t+j)\le C_m L_N^{-2}.
 \tag{2}
$$

Each of $P/Z_N^2$ and $\widehat\delta/Z_N^2$ at this gap is bounded in magnitude by $C_m g^4 e^{-2Mt} L_N^{-8/3}$. These absolute bounds leave the relative ordering at $t=N/3$ open.

## The two squared spin amplitudes at threshold

Use the [actual fixed-gap Wilson–Maxwell limit of the divided clovers](positive_endpoint_frequency.md#the-matching-lower-rate). Write $r=|k|$ for the spatial photon momentum radius, and put the gluino at opposite spatial momentum. Its positive-time projector is the one in the [two-shell calculation](subpole_projected_spectrum.md#a-two-shell-calculation-in-each-projected-spin-space), with the positive bare mass included. The photon energy is $r+O(r^3)$, and the gluino energy is $M+O_m(r^2)$ uniformly in direction by their lattice pole formulas.

For photon momentum along axis three and polarization along two, put $e=\sinh E_{\rm g}$, $h_{\rm f}=\sinh E_{\rm f}$, $w=2+m-\cos r-\cosh E_{\rm f}$. The exact magnetic column divided by the electric column on the projected spin states is $(h_{\rm f}+\sigma w)/e$. Here $h_{\rm f}^2-w^2=\sin^2r$, $w\to h$, $e/r\to1$. For the plus projection the electric column is therefore the magnetic column times $r/(2h)+O_m(r^3)$. For the minus projection the magnetic column is the electric column times $r/(2h)+O_m(r^3)$. Both multipliers have positive sign.

The same leading proportionality holds in all directions. For a real unit transverse polarization $v$ and direction $k/r$, simultaneous spatial spin rotation carries the leading blades $-r\gamma_0\gamma(v)$ and $ir\gamma(k/r)\gamma(v)$ to the axial pair. Here $\gamma(v)$ is spatial Clifford multiplication. Relative to a continuum transverse polarization, replacing $k/r$ by the lattice photon direction $2\sin(k_i/2)$ normalized to unit length changes its unit vector by $O(r^2)$ uniformly. The exact finite clover multipliers differ from the corresponding leading blades by $O(r^2)$, including their time offsets, and the lattice gluino projector agrees with its constant and linear continuum expansion up to $O_m(r^2)$. The magnetic blade always preserves temporal spin, and the electric blade always reverses it. Thus the clover multiplier error $O(r^2)$ acting in the smaller column acquires an extra $O_m(r)$ from the wrong gluino spin at the pole. Equivalently, after orientation rotation the projected second column is $r/(2h)$ times the first plus $O_m(r^3)$ in spin norm. The first is of order $r$, with a strictly positive direction-independent leading squared trace because the leading unit blade is unitary on the appropriate two-spin subspace. All statements are uniform on local transverse frames, and the sum over the two polarizations is frame independent.

The spatial density gives $r^2dr$ times sphere measure. The positive photon residue supplies $1/(2r)$ times a factor tending to one. The massive gluino residue apart from its projector is smooth and positive at zero. With all original multiplicities retained, the three radial weights in this order have a common positive leading constant and respective factors

$$
   r^3[1+O_m(r)],\qquad
   \frac{r^4}{2h}[1+O_m(r)],\qquad
   \frac{r^5}{4h^2}[1+O_m(r)].
 \tag{3}
$$

The common constant cancels from (1). The spectral factor is $e^{-u(E_{\rm f}+E_{\rm g})}$. Every momentum outside a ball about zero has positive energy excess over $M$. Inside a small ball this excess is $r+O_m(r^2)$ and at least $r/2$. Rescaling the radius by $u$ therefore gives the three limits using $\int_0^\infty x^j e^{-x}dx=j!$. The mixed-to-first radial coefficient is $4!/(2h\,3!)=2/h$ and the second-to-first coefficient is $5!/(4h^2\,3!)=5/h^2$. Division of the Gram determinant by $G_{11}^2$, multiplied by $u^2$, leaves $(5-4)/h^2$. The larger eigenvalue divided by $G_{11}$ tends to one. This proves the first three free limits, including the complex mixed entry.

## The fitted quotient to first order

Put $p_\sigma$ equal to the quadratic form of $G_\sigma$ on $(1,1)$, and $F_\sigma=G_{\sigma,EE}-G_{\sigma,BB}$ in the physical plane names. The original centered time difference $\partial$ multiplies the spectral integrand by $-\sinh(E_{\rm f}+E_{\rm g})$. Near threshold this multiplier is $-h-r\cosh M+O_m(r^2)$. From (3) the spectral mean of $r$ in $p_\sigma$ multiplied by $u$ tends to $4!/3!=4$. Consequently

$$
 -\frac{\partial p_\sigma}{p_\sigma}=h+\frac{4\cosh M}{u}+o_m(u^{-1}),\qquad
 \frac{\partial F_-}{\partial p_-}=1-\frac4{hu}+o_m(u^{-1}),\qquad
 \frac{\partial F_+}{\partial p_+}=-1+\frac4{hu}+o_m(u^{-1}).
$$

The last two limits follow by applying (3) with the extra smooth positive spectral weight $\sinh(E_{\rm f}+E_{\rm g})$: $p_\sigma=G_{11}+2\operatorname{Re}G_{12}+G_{22}$ while $F_\sigma=\mp(G_{11}-G_{22})$ in the plus and minus projections, respectively. Substitute in the [two physical product identities](../physical_period/positive_mass_spin_order.md#original-two-spin-algebra). In units of $2Z_N^2p_+p_-$ the numerator is $h^2+(8h\cosh M-4h)/u+o_m(u^{-1})$ and the determinant is $h+4\cosh M/u+o_m(u^{-1})$ in the free comparison. Division yields the last expression of (1).

For each fixed disjoint gap the full physical entries divided by $g^2$ converge to the free entries, including each neighboring gap. Choose increasing cutoff thresholds such that, simultaneously at every fixed gap through $l$, the four scaled expressions in (1) differ from the corresponding free expressions by at most $1/l$ where the free denominators are positive. All these denominators are positive beyond a fixed gap by (3) and the two product limits. Also impose the free upper bounds with a factor two on each of the scaled diagonal quantities $e^{Mu}u^4G_{11}/g^2$, $e^{Mu}u^6G_{22}/g^2$ beyond that fixed gap. Enforce $N\ge l^2$ at each threshold and take $L_N$ to be the last attained $l$. This proves the unrestricted limits in (1).

## Transport of the absolute bounds to the prescribed separation

At the original physical positive mass, the [spatial Wilson block expansion](positive_endpoint_parity.md#the-two-temporal-spin-closures-on-a-fixed-gauge-field) bounds the inverse between any two time sheets by $e^{-M d_N(u)}/m$ at every fine gauge field. In each spatially normalized source or sink the squared coefficient norm is bounded by a constant times the spatial average of the squared original clover leaves. Each leaf's square is bounded by $C(1-\tfrac12\operatorname{tr}U_p)$ before or after its parallel transport to the source color frame. The positive-endpoint plaquette mean gives expectation $O_m(g^2)$ in every orientation. Cauchy–Schwarz on the two sheet norms therefore bounds every diagonal by $C_m g^2 e^{-Mu}$ for $u\le N/2$. The offset of a gauge leaf leaves its gluino on the original sheet.

For either diagonal, its logarithm as a function of separation is convex by the positive thermal transfer sum. Multiplying by $e^{Mu}/g^2$ preserves this convexity of the logarithm. Interpolate between $L_N$ and $\lfloor N/2\rfloor$. At the first endpoint the bounds just proved are $C_m L_N^{-4}$ and $C_m L_N^{-6}$, respectively. At the second both are bounded by $C_m$. At $t+j$ the exponent of the first bound in the interpolation is $(\lfloor N/2\rfloor-t-j)/(\lfloor N/2\rfloor-L_N)\ge1/3-O(1/N)$. Since $L_N\le\sqrt N$, this proves (2). The absolute mixed bound follows by the geometric mean of the two diagonals. Every original row is a fixed combination of these entries at the three gaps. Taking its independent history product proves the stated $L_N^{-8/3}$ bound. [Clifford and radial coefficient replay](check_threshold_weights.py)

## Same-field measurement of the four plane entries

Set `WARD_PLANE_GRAM=1` in the ordinary [Wilson worker](../physical_period/ward.cpp). For each original seed, sweep, mass and external spin column it reuses the full-source solution and solves once more with the electric clover at the source. The difference is the magnetic-source solution. The separate electric and magnetic sinks are measured at all three lags. For example,

```sh
OMP_NUM_THREADS=2 WARD_PLANE_GRAM=1 ./ward 6 555 0 1 0.00038580246913580245 1e-11 768
```

Each `plane_gram` output row has fields `mass shift sigma sink source real imaginary residual_factor`. The shift is relative to $\lfloor N/3\rfloor$, and the ordered pair of plane names is taken from $E,B$. The minus projection includes the minus sign of the coherent adjoint. The sink and source group names label the actual two ends, so both orders of the mixed entry are retained on a fixed field. Writing the measured entries as $G_{\sigma,XY}$ at each lag, their sum over both plane labels at shift zero reproduces $(c_2+\sigma c_1)/2$. Before any ensemble average, the two other original readouts obey
$$
 \tau_1+\sigma\tau_2=2\partial(G_{\sigma,EE}+G_{\sigma,EB}),\qquad
 s_1+\sigma s_2=2\partial(G_{\sigma,BE}+G_{\sigma,BB}-G_{\sigma,EE}-G_{\sigma,EB}).
$$
Indeed the temporal matrix has eigenvalue $\sigma$ on the external spin row. Moving it through a magnetic blade preserves the sign and moving it through an electric blade reverses the sign. Thus all six original readouts can also be reconstructed from the ordered plane output alone.

The reported residual factor sums the numerical source residual times the appropriate sink norm over the two spin columns. For the magnetic source it uses the sum of the full- and electric-solve residuals. Multiplication by an inverse norm bound gives the solve-error estimate in exact arithmetic; the printed factor uses floating-point residuals. Gauge, temporal-origin and Pfaffian averaging remain necessary for the physical Gram. [Independent thermal sparse-matrix comparison at both mass endpoints](../physical_period/check_odd.py)
