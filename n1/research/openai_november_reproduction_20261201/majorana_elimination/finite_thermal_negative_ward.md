# Full Wilson–Maxwell comparison at the negative endpoint and the prescribed clock

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [6827945f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6827945f). Evaluate the complete free comparison for the [November same-vacuum mass test][qcd] using the original gluino spin projections and four-leaf clovers. Use a periodic $N^4$ Maxwell field strength obtained by differentiating a gauge potential, with its constant Fourier mode omitted, and the free adjoint Wilson gluino with periodic space and antiperiodic time. The mass is fixed at $m=-d$ with $0<d\le1/2592$, the time is $t=N/3$, and the spatial source is the original full zero-momentum sum. All fine momenta and both thermal arcs are included. The interacting signed gauge integral at this clock is a separate comparison.

Let $p_+,p_-$ be the full squared mass-spinor norms in the two reflected temporal spins, and $Q_+,Q_-$ their real electric–full mixed readings. Use their common divided-clover units as in [the full spatial calculation](full_spatial_ward_mass.md). Write $P,\widehat\delta$ in these same vacuum-normalized units (two histories per product). The original spin dictionary gives, with $\partial$ the centered time difference,
$$
 P=2[(\partial p_+)\partial Q_--(\partial p_-)\partial Q_+],\qquad
 \widehat\delta=-2[p_+\partial Q_-+p_-\partial Q_+] .                 \tag{1}
$$
This is the [original ordered two-spin identity][spin]. For $M=-\log(1-d)>0$ the free thermal comparison satisfies
$$
 \frac{P}{2p_+p_-}=-\sinh^2 M+O_d(N^{-1}),\qquad
 \frac{\widehat\delta}{2p_+p_-}=\sinh M+O_d(N^{-1}),\qquad
 \frac{P}{\widehat\delta}=-\sinh M+O_d(N^{-1}).                       \tag{2}
$$
In particular at $d=1/2592$ the limiting mass is $-5183/(2\cdot2591\cdot2592)$.

## Pole and spatial zero mode

At spatial momentum $k$ set $y_i=1-\cos k_i$, $w=\sum_{i\;\mathrm{spatial\ axes}}y_i$, $a=1-d$, and $A=a+w$. The gluino energy $E_{\rm f}$ satisfies $2A\cosh E_{\rm f}=1+A^2+\sum_{i\;\mathrm{spatial\ axes}}\sin^2 k_i$. Consequently
$$
 2A(\cosh E_{\rm f}-\cosh M)
 =w(a+2-1/a)+w^2-\sum_{i\;\mathrm{spatial\ axes}}y_i^2\ge0 .
$$
Near zero, $0\le E_{\rm f}-M\le C_d|k|^2$. Its forward reflected spin weights are proportional to $1\pm x$, with $x=(A-\cosh E_{\rm f})/\sinh E_{\rm f}$, and $1-x^2=\sum_i\sin^2 k_i/\sinh^2 E_{\rm f}$ where the sum is over the spatial lattice axes. At zero, $x=-1$. Magnetic bivectors commute with $\gamma_0$ and electric bivectors anticommute. Thus the forward gluino selects the electric clover in the positive spin and the magnetic clover in the negative spin. At nonzero small $k$ the other diagonal has a factor $1+x\le C_d |k|^2$. This also follows by projecting the pole numerator: the spatial gamma part has zero trace in a same-plane diagonal and the reflected numerator at $k=0$ is a positive multiple of $(I-\gamma_0)/2$ before the clover acts. For like-type bivectors the leading projected trace is a common positive constant times the Euclidean identity on the three planes. The pole residue, including its $A^{-1}$, is smooth at zero. Its antiperiodic thermal denominator is $1+e^{-NE_{\rm f}}$.

For $k\ne0$ write $2\cosh\omega=2+2w$ for the photon energy. In the [four-leaf same-plane formula (6)](fixed_negative_clover_bulk.md) replace $e^{-t\omega}$ by
$$
 \frac{e^{-t\omega}+e^{-(N-t)\omega}}{1-e^{-N\omega}} .
$$
This sums the periodic images at every separated clock. The electric and magnetic reflected squared clovers are positive on each arc. Mixed electric–magnetic terms can change sign on reversing the photon arc. Their magnitudes obey Cauchy–Schwarz on each transverse polarization; equivalently the pole numerator is a sum of outer products of the two transverse Maxwell polarizations with the respective thermal orientation. The longitudinal electric contact has temporal range one after the centered clover factors.

At $k=0$ the magnetic clover is zero. For each electric plane the gauge curvature projection is one at nonzero temporal momentum $p_0$ and zero at $p_0=0$. The two centered clovers multiply it by $\cos^2(p_0/2)$. Its torus Fourier coefficient at $t,t\pm1$ is exactly $-1/N$, since the full cosine-square polynomial has support only at times $0,\pm1$ and the omitted mode has value one. Electric reflection gives $+1/N$. This term survives the full spatial sum and affects the leading spin ratio.

## Entire thermal sum

Write $k=2\pi n/N$ with $n$ in the centered spatial momentum cube. For $k\ne0$ the two squared photon weights after summing the three like-type planes are bounded by
$$
 C |k|\,\frac{e^{-t\omega}+e^{-(N-t)\omega}}{1-e^{-N\omega}} .
$$
Indeed each clover numerator has magnitude at most $C|k|^2$, and $\omega\ge c|k|$ on the cube. For the axial momentum $k=(2\pi/N,0,0)$ each summed numerator is at least $c|k|^2$ for large $N$ from the transverse polarizations. At that momentum $e^{-t(E_{\rm f}-M)}\ge c_d$. With the normalized spatial sum this gives a lower bound $c_d N^{-4}e^{-Mt}$ for each of the two selected diagonals. For an upper bound, after division by $N^{-4}e^{-Mt}$, each nonzero mode costs at most $C_d(1+|n|)e^{-c|n|}$, also at any fixed neighboring clock. The reverse fermion propagation contributes at most $C_d e^{-M(N-2t)}$ in these scaled units. The opposite-spin plane on the forward fermion line costs at most $C_d|n|^2/N^2$ times the summable majorant (increase $C_d$ away from zero). Thus each wrong-plane diagonal is at most $C_d N^{-2}$ times its spin's selected diagonal, and their mixed entry is relatively $O_d(N^{-1})$ by Cauchy–Schwarz. Both full norms are between $c_d N^{-4}e^{-Mt}$ and $C_d N^{-4}e^{-Mt}$.

The leading ratio also resolves the zero spatial photon. In units of the shared gluino residue, color multiplicity and spin trace, the sums of the three magnetic and electric diagonal photon numerators divided by $2\sinh\omega$ both equal $|k|+O(|k|^3)$. This follows from the two sums $\sum_{i<j}(k_i^2+k_j^2)=2|k|^2$ over spatial planes and $\sum_i(|k|^2-k_i^2)=2|k|^2$ over spatial axes. Using the summable bound above, the spin ratio is
$$
 \lim_{3\mid N,\;N\to\infty}\frac{p_+}{p_-}
 =1+\frac{3}{
 \displaystyle\sum_{\substack{n\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ modes}}}
 2\pi |n|\,
 \frac{e^{-2\pi |n|/3}+e^{-4\pi |n|/3}}{1-e^{-2\pi |n|}}}.
 \tag{3}
$$
Here $N\omega\to2\pi |n|$ and $t(E_{\rm f}-M)\to0$ for each fixed $n$. The three additional units in (3) come from the three zero-spatial-momentum electric planes. Cross-plane terms do not change the coefficient: at zero the trace of two distinct like-type bivectors in either temporal projection vanishes, and the wrong-plane amplitude is suppressed as above.

For the centered time difference the forward gluino times the two photon arcs receives the multipliers $-\sinh(E_{\rm f}+\omega)$ and $-\sinh(E_{\rm f}-\omega)$ respectively. Each differs from $-\sinh M$ by at most $C_d|k|$ on the spatial cube. The leading zero-spatial electric term has exactly the multiplier $-\sinh M$ on its forward gluino. The shifted reverse-fermion corrections satisfy the same exponential bound with a fixed constant. Summing the first spatial moment of the majorant proves
$$
 \partial p_\pm/p_\pm=-\sinh M+O_d(N^{-1}),\qquad
 \partial Q_+/p_+=-\sinh M+O_d(N^{-1}),\qquad
 \partial Q_-/p_-=O_d(N^{-1}).
$$
Substitution into (1) proves (2). It gives a reference with strict signs on the entire, unfiltered thermal observable at the prescribed clock.

For transfer to the original interacting law a quantitative sufficient tolerance follows from (1) alone. Divide each of the four negative centered readings above by $p_\sigma\sinh M$ in its own spin. If the respective deviations from $1,1,1,0$ have magnitudes at most $\epsilon<1/3$, then in true signed vacuum units
$$
 \frac{P}{2 Z_N^2p_+p_-}\le-(1-3\epsilon)\sinh^2 M,\qquad
 \frac{\widehat\delta}{2 Z_N^2p_+p_-}\ge(1-2\epsilon)\sinh M .
$$
Indeed the upper normalized numerator is at most $(1+\epsilon)\epsilon-(1-\epsilon)^2$. The four relative estimates on the original ensemble are open. The [positive-Gram secant test](physical_ward_secant_variance.md) supplies another way to examine the actual signed spectrum.

[Exact replay](check_finite_thermal_negative_ward.py). Distinct OpenAI Codex AI reviewer `transfer_review` checked the finite temporal zero mode, both photon arcs, spin reversal, and endpoint determinant signs.

[qcd]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
