# Complete held P-source pure-gradient reduction to lower one-root two-spin response

This is a structural advance beyond the separate bare spin, gauge and P connector variations. For the exact selected current spectator polarization of the prior fixtures, those three source families admit an explicit **pointwise lower-order Ward reduction** with a finite periodic-mesh translation defect retained. It replaces no physical higher source by fiat. Actual selected full normalized source and proper field matching are still required.

## 1. Genuine background gradient at the specified jet

The actual current spectator row is \(b_e=(\gamma_\mu)_{1,s_e}\). In the chosen pure monitor,
\[
b_0=b_1=(0,0,i,1)=-2p_m,\qquad b_2=(-i,1,0,0)=-2p_n .
\]
Consequently the local ordinary current-spectator background \(B_\mu=b_{e,\mu}(p_e\cdot x)^e/e!\), \(e=0,1,2\), is a gradient of a degree e+1 polynomial. At a lattice plane-wave parameter \(\ell=v\,p_e\), the exact stripped gradient is \(-i\hat\ell_\mu H\). Taking formal \(H=-2i/v\) yields
\[
B_\mu^{\rm grad}=-2\widehat{v p_e}_\mu/v
=b_{e,\mu}+v^2p_{e,\mu}^3/12+O(v^4).
\]
Thus the target jet of the constant polarization b through e≤2 is obtained by a gradient Ward coefficient one order higher, multiplied by \(-2i\), plus for e=2 the constant correction \(-p_e^3/12\) at order v². The correction is also a local gradient: introduce an independent parameter w with momentum \(w p_e^3\) and use \(-i/12\) times its first gradient coefficient. Do not silently replace the centered derivative by the continuum momentum. The Laurent gauge parameter is only a coefficientwise local polynomial construction; at a genuine finite periodic torus a constant/linear coordinate parameter is not globally periodic.

## 2. Exact color identity through all source placements

For each one of the seven literal P monomials, each responding spin choice and exterior colors d,e,f, let \(c_{XY},c_{YX},c_S,c_F\) be the respective stripped ordered spin product coefficients, spectator connector coefficient and curvature connector coefficient, with the true common odd permutation and **before** multiplying by the literal P rational coefficient. The independent integer enumeration gives for **every** one of 12 responding/color cases
\[
c_{XY}=-2,\qquad c_{YX}=-1,\qquad c_S=2,\qquad c_F=-1.
\]
Thus \(c_{XY}=2c_{YX}\), \(c_S=-c_{XY}\), \(c_F=c_{YX}\). The hard-spin connector coefficient is \(c_{YX}\), the gauge-line commutator coefficient is \(c_{XY}-c_{YX}=c_{YX}\). The negative odd sign has not been suppressed: the source order with H/e first is \((e,d,f)\) or \((e,f,d)\) and the second-slot variation signs cancel only by actually moving the odd coefficient to the front. Multiply these c's by the true P coefficient per row. This exact source identity is stronger than the previously grouped special-target color counts.

## 3. Pointwise reduction including every shifted derivative

For one source row denote by h(p), f(t), c(-k) the flat centered derivative products on responding spin, spectator spin and curvature, respectively. The symbol c is not the spin color coefficient. Define
\[
A(k,q)=\sum_aR_a(q+k,q)\,G_a(k),\qquad
E(k;q,t)=h(q+k)c(-k)f(t)A(k,q),
\]
with the same actual output spin entry, all bare centered-overlap first vertex and gauge clover line. The superscript E here is a lower hard one-root two-spin source integrand; it is not the RG residual E in the primary construction. Take pure-gradient insertion \(-i\hat\ell\) and retain the same held current field background and all P derivative connector terms. Set \(p=q+k+\ell\).

The complete mixed centered-spin gradient Ward gives per row
\[
-c_{XY}R_a(p,q+\ell)G_a(k)+c_{YX}R_a(q+k,q)G_a(k)
+(c_{XY}-c_{YX})\cos(\ell_a/2)R_a(p,q)G_a(k),
\]
with h(p)c(-k)f(t). The actual gauge-side derivative Ward, with background scaled by 1/2 to match stripped T, gives
\[
(c_{XY}-c_{YX})R_a(p,q)[-\cos(\ell_a/2)G_a(k)+G_a(k+\ell)].
\]
The cosine terms cancel exactly before integration. Hard P connector adds \(c_{YX}[h(q+k)-h(p)]c(-k)f(t)A(k,q)\); curvature adds \(c_{YX} h(q+k)[c(-k)-c(-k+\ell)] f(t) A(k,q)\); spectator adds \(-c_{XY} h(q+k)c(-k)[f(t)-f(t+\ell)] A(k,q)\). Each product derivative difference is the exact centered transport Ward for that literal ordered or symmetrized product. Combining by the four integer color identities gives the following **pointwise** Ward identity for the previously computed complete spin+gauge+connector held source:
\[
\boxed{
W(k;q,t,\ell)=c_{XY}\big[E(k;q,t+\ell)-E(k;q+\ell,t)\big]
+c_{YX} f(t)\big[T(k+\ell;q,\ell)-T(k;q,\ell)\big],
}
\]
where
\[
T(k;q,\ell)=h(q+k)c(-k+\ell)A(k,q).
\]
This is exact for the finite trigonometric symbols before Taylor coefficients. It contains no second polar overlap derivative and no gauge-action cubic. It is a **true source reduction**, not a desired equation used to fit a counterterm. The first term is the external-spin rotation of the lower two-spin source. The second is the exact translation term needed to move the hard internal momentum; it does not vanish in a **finite analytic jet of a mesh sum** simply because it is a difference.

At an actual allowed periodic ℓ one can reindex the full genuine gauge-covariant sum. A fixed hard-harmonic omission is not a gauge-covariant projector under a local background rotation. If needed to make this finite algebra with all modes, add a positive scalar \(\eta\mathbf1\) to the background-completed precision in both gauge lines before doing the Ward; at flat pure gauge the tangent push is orthogonal and this mass regulator preserves the conjugation identity. Take the true same regulator or keep the actual moving harmonic source. In contrast, the prior bare fixture differentiates an analytic momentum jet at ℓ=0, with fixed omission k=0, and **only then** sums over finite k. Such a jet is not a derivative of a periodic lattice reindexing. At infinite Brillouin integration a pure translation of a regular common denominator may be removed, but at physical collision poles its distributional extension and AP/IR order must be fixed by the genuine source. The prior explicit shifted AP correction shows why a regulator/source translation term cannot simply be ignored.

## 4. Exact numerical cross-check independent of the mixed vertices

The supplied lower Ward-only driver uses original flat D' and G0, actual P h,c,f, and the exact identity above. It extracts q jet d, ℓ jet e+1, plus the true centered gradient correction at e=2. The spectator t jet of \(f(t+\ell)\) is taken literally, including all six target assignments. With spectator derivative of order one, the f=0,1,2 coefficients including \((-i)^f\) are \(i\,dir\cdot\sin\ell\), \(\sum dir_\mu(pm)_\mu\cos\ell_\mu\), \(i\sum dir_\mu(pn)_\mu^2\sin\ell_\mu/2\), respectively. Thus no shifted derivative feeds through a guessed continuum product rule.

The driver uses fourth ordinary Taylor order where necessary, with actual square root/divided inverse derivatives and no extra factorial. It does not call D2 or gauge cubic. On the SAME eight actual N4 axial modes, q0=(π/4,...), it gives independent directed real intervals:
external rotation:
\[
[-0.000335529091791620961851277553241255,-0.000335529091791620961851277547391194],
\]
finite mesh translation:
\[
[0.000539149420329845423863803693901902,0.000539149420329845423863803695680691].
\]
Sum:
\[
[0.00020362032853822446201252614066064759,
0.00020362032853822446201252614828949684].
\]
Imaginary magnitude ≤3.814e−30. This interval lies inside the independently obtained sum of the three previous directed full spin/gauge/connector eight-mode blocks [0.000203620328538224462012526123981745198,0.000203620328538224462012526164968555712]. The nonzero translation contribution alone is larger than the entire result; dropping it in this bare mesh jet would give wrong sign. Full floating Ward-only N4,6,8 totals −.00013125659358795326, −.0003198711607235036, −.00025569117398661174 exactly agree numerically with the independently evaluated same three bare arms. No limiting numerical sign is asserted.

## 5. Actual physical use and exact remaining gate

The pointwise proof was displayed with the actual bare symbols to make every term and regulator correction concrete. Its underlying identity is differentiation of the full gauge-covariant source: for a genuine compactly supported adjoint gauge parameter H, completed covariant P one-root bilinear functional \(E_B[X,Y]\) obeys \(E_{B^h}[hX,hY]=E_B[X,Y]\), where background B, all paths, gauge/occupied kernels, lower source compensations, exact scalar and normalization, and both external fields are transformed in the same actual chart. It follows by covariance of the original gauge variable/pair words and the complete equivariant physical read, not by an approximate continuum Wilson symbol. Differentiating at zero background gives pure-gradient response determined by rotating the two lower exterior fields (graded signs as above). No independent actual second derivative of the occupied graph is needed for this **pure-gradient component** if this complete actual lower response and its source/recipient section are available. Use actual local gauge parameter with true collar, not a nonperiodic finite torus polynomial; the necessary collar/source and harmonic contribution is part of the actual completed Ward.

This is relevant to the selected physical qP high-source problem: for the specified current spectator jets the leading local background is a gradient, hence a genuine high grade2 spectator source variation may be replaced by the lower one-positive two-spin own-P response plus its actual external transport/rotation. Original P weight 7 has two-spin content of weight3 and total derivative order ≤4. The lower rotation increases the combined polynomial degree \(d+e+f=3\) by one; the required lower read thus lies through this actual own-P weight 7, not an arbitrary higher physical operator. The prior C/D one-label source and compact lower read program can target that exact response. If a complete same-source covariant lower proper subtraction matches all of these jets (including gauge/EOM, derivative profile and same-weight two-spin mixing), the pure-gradient variation of the matched lower difference cancels by the exact source Ward. This is a precise sufficient condition, NOT a declaration that the actual lower coefficient is zero: physical source scheme may retain same-weight mixing, and the relative EOM extension must transform covariantly rather than infer a gauge rotation of a free-null representative.

The reduction is limited to the held line/current-spectator local-background branch. The actual current may also have nonlocal, nonlinear, relative source/collar and finite lattice higher-jet pieces. Current-source EOM, other ordinary topologies/proper terms, actual selected low/high normalization and complete original source read remain. No full qP or physical Q2 equality and no score claim.
