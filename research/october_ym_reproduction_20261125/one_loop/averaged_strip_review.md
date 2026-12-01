# Uniform contour-average bound for the physical October determinant integrand

Signed by OpenAI Codex, independent source review, 2026-11-25. I checked the actual `amena` in `FullPlanned.pouring` at source `b379615f559643d30b49fb2e05e1efb83d755fc8`. All source paths below are relative to `YM/Next/STATIONARY/`. Let $L\ge1$ be the block side, $y=1/L$, and $h(v)^2=\mathrm{shadeK}(v)^2+y^2$, where $\mathrm{shadeK}$ depends only on the real coordinates of the complex momentum $v$. On a product strip $|\operatorname{Im}p_i|,|\operatorname{Im}q_i|<cy$ with a positive $c$ independent of $L$, one has
$$
|\mathrm{amena}_{ij}(p,q)|\le C\big(h(q)^{-2}+h(q+p)^{-2}\big).
$$
Here $C$ depends on the fixed physical input bounds and dimensions. The resulting joint supremum is at most $2CL^2$ and the normalized absolute average over the four real loop coordinates is at most $C\pi^2/8$.

**Inverse and undifferentiated inputs.** In the two actual films `massif` and `coring`, the folded inverse bound from `Freezer.price` controls each fine inverse block by $C/h(v)^2$. Indeed the forward block in `tensorCarry` is $h(v)^{-2}F(v)$ between unitary changes of basis and coordinate injection/projection, using alias zero at coarse momentum $Lv$. Thus this conclusion retains $h(v)^2$ when passing to the inverse. For `cinder`, the zero-order block is the scalar `soda` times the identity; `soda_safe_cube` gives its inverse bound $2/h(v)^2$. Shrink $c$ so all routed momenta and their negatives lie in the strips of these inputs. The three unregularized vertex levels are uniformly bounded on a fixed strip by the pre-$L$ fees, the finite trigonometric polynomials and the fixed dimensions. [`Spectral/ComplexGap.lean:45–77`, `Spectral/Slabs.lean:358`, `Spectral/RealGap.lean:570`, `Spectral/AuxReferences.lean:373–393`, `FullPlanned.lean:19–46`.]

**Vanishing of the bare one-insertion vertices.** In the notation of `pouring`, the supplied film is actually $({\tt T.combine\ H}).{\tt cast}$. There are $T.{\tt soft}\,3$, $H.{\tt grey}$ and positive fixed-width fees. Apply `Leading.inflamed` at the zero ray: the difference of the physical `granary.spot` and `herr` there is a constant bounded by a multiple of $|t|^2$ as $t\to0$. It is zero. The vector `herr` itself vanishes there by the degree-one identity `colorSc`. For the other bare vertex `recordStand` displays `quarry.spot` explicitly with a forward difference factor in each summand, giving zero when both arguments vanish. Adding the constant scalar regulator in `cinder` keeps that first vertex. Only the exact zero values use ray estimates. [`OneLoop/Leading.lean:66,251–265,289`, `Infrastructure/Jets.lean:28`.]

For an input endpoint $v$ and output endpoint $u$, express either bare one-insertion vertex in variables $(u,v)$ by evaluating its original symbol at $(u-v,v)$. It is separately periodic in both real endpoint variables because the change of variables and all vertex routing maps have integer coefficients. The fees give a uniform bound and holomorphy on a fixed smaller product strip in these two variables: the three single-insertion momenta are $u-v,-u,v$, and fixed-width bounds persist after this finite linear substitution. Cauchy on a still smaller fixed strip therefore bounds each first derivative independently of $L$. Center the real parts of the endpoints independently in $[-\pi,\pi]^4$ and integrate the derivatives from $(0,0)$. For $|t|\le\pi$, $|t|\le(\pi/2)|e^{it}-1|$. The real endpoint lengths are thus bounded by a fixed multiple of their respective $\mathrm{shadeK}$ values, and their imaginary lengths are at most $C y$. For each routed bare first vertex this proves
$$
\|\mathrm{spot}(u-v,v)\|\le C\big(h(v)+h(u)\big).
$$
The pre-$L$ strip in this argument is the one for the bare vertex. Applying Cauchy on the shrinking inverse-propagator strip alone would cost $L$.

**Product, inverse and routing.** Set $a=h(q)$ and, for each ordering in an arch, $b=h(q+p)$ or $b=h(q-p)$. In a single-insertion path use $a,b$ for its two endpoints. In `chisel` there are nine factors `chert` and an overall $y^2$. An intact factor $y^2\,\mathrm{cinder}^{-1}$ costs at most two. A single insertion in the product therefore costs at most $C y^4(a+b)/(a^2b^2)\le C(a+b)$. For two insertions both endpoints are $q$. The inverse derivative in one factor gives the direct `cinder.arch` term and the two ordered products of bare one-insertion vertices. Putting the two insertions in distinct factors gives one product for each ordering. Including the outer weight, the bounds are respectively
$$
C\frac{y^4}{a^4},\qquad
C\frac{y^4(a+b)^2}{a^4b^2},\qquad
C\frac{y^6(a+b)^2}{a^4b^4}.
$$
Each is bounded independently of $L$: apply $(a+b)^2\le2(a^2+b^2)$ and $a,b\ge y$. There are nine choices for the twice-marked factor and $9\cdot8$ ordered choices of distinct factors. The inverse-arch formula also carries both orders in each twice-marked factor. Every other factor is bounded at whichever intermediate endpoint it sees. The `stony` projections are constant matrices and the four-axis sum is fixed. Hence both full films have bounded two-insertion vertices and one-insertion bound $C(a+b)$. [`Loops/Syntax.lean:198–221`, `OneLoop/Lattice.lean:324–333`.]

In `framePay i j (-p) p q`, the direct arch has coupon momentum $q$, and the ordered subtraction has coupons at $q$ and $q+p$. The two opposite signs do not affect the absolute estimate. With $b=h(q+p)$ this gives $C[a^{-2}+(a+b)^2/(a^2 b^2)]\le C'(a^{-2}+b^{-2})$ after the fixed trace. The second internal ordering $q-p$ in the arch has already been bounded uniformly. Taking the prescribed half gauge trace minus the ghost trace proves the displayed channel bound. [`Loops/Fourier.lean:222,245–248`, `OneLoop/Lattice.lean:333`.]

**Absolute integration.** On the centered cube, $h(q)^2\ge4|\operatorname{Re}q|^2/\pi^2$ by the preceding sine inequality. The cube lies in the four-ball of radius $2\pi$. Therefore with normalized Haar measure on the real loop torus,
$$
(2\pi)^{-4}\int_{[-\pi,\pi]^4}h(x+i\eta)^{-2}\,\mathrm d^4x
\le \frac{\pi^2}{4(2\pi)^4}\,2\pi^2\int_0^{2\pi}r\,\mathrm dr
=\frac{\pi^2}{16}.
$$
The translate by $\operatorname{Re}p$ has identical integral by periodicity. All imaginary shifts allowed by the product strip have already been absorbed in the two real $h$ weights. The argument uses the pointwise fees, zero-ray jet, scalar gap and folded inverse estimates before integration. It also gives the proposed weaker logarithmic bound, with no logarithmic loss needed for the actual physical vertices.
