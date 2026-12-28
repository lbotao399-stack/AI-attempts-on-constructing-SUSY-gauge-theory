# FU01: the gauge and center orbit of the certified patch has tiny weight

Human operator: Guo Shaoyang. Authors: ChatGPT GPT-6 Astra Pro,
agents /root/fu01_conditional and /root. The direct site-gauge cover and
all-N corollary were proposed by /root and independently derived and
checked by /root/fu01_conditional. The center-orbit extension was suggested
by /root/fu01_obstruction; the constant-12 refinement was derived by
/root/fu01_conditional and separately checked by /root and /root/fu01_density.
This work uses the one-link theorem in density_bounds.md and has separate
review. Input #256: 84406798eefa2d598621201d330361614a3e9d10.
No inherited negative certificate is rerun.

## 1. Statement on the original physical measure

Keep the original compact SU(2) links, one adjoint Wilson–Majorana field,
Pf(CD)/Pf(C) orientation, periodic gauge/spatial boundary, antiperiodic
fermionic time seam and all original source coefficients. Let V=N^4,
N>=3, beta=4 log N, and m=-t with 0<=t<=1/2592. For any fixed compact
link field U^0 and 0<epsilon<=1/2, define the full periodic site-gauge and
independent link-center orbit of its product ball by

\[
\mathcal O_\epsilon(U^0)=
\{U:\ \exists h\in SU(2)^V,\ \exists\sigma\in\{\pm1\}^{4V},\
       \max_\ell\|(\sigma U^h)_\ell-U^0_\ell\|<\epsilon\}.
\tag{1}
\]

This is an open, gauge-invariant event. Center signs and periodic gauge
changes preserve the oriented physical Pfaffian, including its thermal
seam. Thus if the original product ball is negative at a specified mass,
so is its entire orbit (1). No invariance of the Wilson gauge action
under independent center signs is assumed.

For the complete original canonical envelope
\(\mathcal M=\max_{I\ {\rm even}}2^{-|I|}|p_I(-t)|\), put

\[
E_N(t)=\frac{12Vt+24}{1-t},\quad
D_N=31104(1+24\log N)^{3/2}\epsilon^3.
\]

The new all-field, all-N estimate is

\[
\boxed{\quad
\frac{\int_{\mathcal O_\epsilon}e^{-\beta S}(-p_{-t})_+\,dH}{Z_{-t}}
\le
\frac{\int_{\mathcal O_\epsilon}e^{-\beta S}\mathcal M\,dH}{Z_{-t}}
\le
e^{E_N(t)}
\min\!\left\{1,
 \left(\frac{768}{\epsilon^3}\right)^V
 [\min\{1,D_N\}]^{4V}\right\}.
\quad}
\tag{2}
\]

The denominator is the actual signed interacting partition, and every
original coefficient, exact zero and saturated term is retained.

At the original N=432 field and epsilon=9/3200000000000000,
this proves throughout the entire mass cap

\[
\boxed{\qquad
\frac{\int_{\mathcal O_\epsilon}e^{-\beta S}\mathcal M\,dH}{Z_{-t}}
 <10^{-3300000000000}.
\qquad}
\tag{3}
\]

The inherited patch is negative only on its separately certified small
interval about t0=9820671690445/10^17. The upper bound (3) does not require
that sign away from that interval. At N=432 this full cap also lies inside
#260's negative J_N window, since log432<7 and 1/2592<3/175.
No tuned root is identified.

## 2. Positive reference and a sharper actual heatbath constant

Use the compensated positive reference from density_bounds.md,

\[
s=t+4/V,\qquad
d\mu_s=Z_s^{-1}e^{-\beta S}p_s\,dH,\qquad p_s>0.
\]

That proof, on the same original gauge law, gives

\[
|p_{-t}|\le\mathcal M\le p_s,\qquad
Z_{-t}/Z_s\ge e^{-E_N(t)}.
\tag{4}
\]

It also proves the dimension-independent positive-fermion conditional
ratio K<=81 relative to the literal six-plaquette pure-gauge heatbath,
for every link and every exterior. Its heatbath parameter satisfies
kappa=beta|h|<=6beta.

Here is a constant refinement. Set r=(1+kappa)^(-1/2)<=1 and integrate
the Haar class angle on [0,r]. The bounds
cos(theta)>=1-theta^2/2 and
sin(theta)>=theta-theta^3/6>=5theta/6 give

\[
Z_{\rm hb}(\kappa)/e^\kappa
 \ge\frac{25}{54\pi\sqrt e}(1+\kappa)^{-3/2}.
\tag{5}
\]

Its maximal Haar density is therefore less than
12(1+kappa)^(3/2): pi<22/7 and sqrt(e)<5/3 give
54pi sqrt(e)/25<396/35<12.

A fundamental operator-norm ball of radius rho<=1 has Haar mass at most
2rho^3, as established in density_bounds.md. Two opposite caps have mass
at most 4rho^3. Combining these facts with K<=81 proves the actual
uniform full-conditional estimate

\[
\mu_s(U_\ell\in B_\rho(a)\cup B_\rho(-a)\mid U_{\ne\ell})
 \le3888(1+24\log N)^{3/2}\rho^3,
\quad 0<\rho\le1.
\tag{6}
\]

All staple, fermionic, source and thermal data remain in the original law.
No link independence is asserted.

## 3. A direct finite cover of the full gauge group

A fundamental Haar ball of radius 0<rho<=1 has the elementary lower bound
rho^3/12. Indeed the SU(2) class angle density is (2/pi)sin^2(theta);
theta=2arcsin(rho/2)>=rho, and integrating on [0,rho] with
sin(theta)>=2theta/pi gives at least 8rho^3/(3pi^3)>rho^3/12.
The final comparison follows from pi<22/7 and (22/7)^3<32.

Choose a maximal epsilon/2-separated set in SU(2), in fundamental
operator norm. It is an epsilon/2-net. Its disjoint open balls of
radius epsilon/4 each have mass at least epsilon^3/768, so its
cardinality J obeys

\[
J\le768/\epsilon^3.
\tag{7}
\]

This proves existence and an explicit size bound; no enormous numerical
net is sampled or treated as a physical ensemble.

For each site gauge h_x, choose a net representative g_x with
norm distance at most epsilon/2. On each original link (x,y),

\[
\|h_xU_{xy}h_y^{-1}-g_xU_{xy}g_y^{-1}\|
 \le\|h_x-g_x\|+\|h_y-g_y\|\le\epsilon.
\tag{8}
\]

If U belongs to (1), (8) puts it into one of at most J^V fixed product
events, one for each choice of site representatives. For that choice,
the event requires on every link

\[
U_{xy}\in
 B_{2\epsilon}(g_x^{-1}U^0_{xy}g_y)
 \ \cup\
 B_{2\epsilon}(-g_x^{-1}U^0_{xy}g_y).
\tag{9}
\]

Thus every site gauge, its residual global rotation, and every independent
link-center choice is covered. No separate factor 2^(4V) is inserted:
the two signs are retained inside each original-link cap condition.

For one fixed product event, condition on all links except one and
apply (6), with rho=2epsilon<=1. The remaining product indicators are
exterior measurable. Iterating this uniform full-conditional inequality
over all 4V links gives [min(1,D_N)]^(4V). This is valid in the interacting
measure without assuming independence or changing its exterior law.
The union bound and (7) prove

\[
\mu_s(\mathcal O_\epsilon)
 \le\min\{1,J^V[\min(1,D_N)]^{4V}\}.
\tag{10}
\]

Finally use (4) before any transformation of sources:
the physical source integral over the event is at most
e^{E_N(t)} mu_s(O_epsilon). This proves (2).

## 4. Exact N=432 budget over the entire mass cap

At N=432 let A_0=13^3. Since e>8/3 and (8/3)^7>432, log432<7 and

\[
(1+24\log432)^{3/2}<169^{3/2}=A_0.
\]

The new exact rational computation proves

\[
F:=\frac{768}{\epsilon^3}
       [31104 A_0\epsilon^3]^4<10^{-96}.
\tag{11}
\]

Therefore mu_s(O_epsilon)<10^(-96V), uniformly over every reference
s=t+4/V used in the allowed physical mass interval.

The denominator cost is monotone:
E_N'(t)=(12V+24)/(1-t)^2>0. Its maximum is exactly

\[
E_N(1/2592)=\frac{417942270720}{2591}<162000000.
\tag{12}
\]

Also e<3 implies e^2<10, so log10>2 and
exp(E_N(t))<10^81000000. Combining (11)-(12),

\[
\frac{\int_{\mathcal O_\epsilon}e^{-\beta S}\mathcal M\,dH}{Z_{-t}}
 <10^{-96V+81000000}
 =10^{-3343456668096}<10^{-3300000000000}.
\]

This is a strict bound on the original physical integral over the whole
gauge and center orbit, not just over a single coordinate product ball.

## 5. A genuine all-N thin-neighborhood consequence

Equation (2) is analytic in all N>=3. For any fixed c>0, any sequence
of centers U_N^0, and epsilon_N=c/N^2, its cap condition holds for all
sufficiently large N. Eventually D_N<1, and the logarithm of its
nontrivial right-hand side is

\[
\begin{aligned}
E_N(t)
 &+V\{\log768+4\log31104
      +6\log(1+24\log N)+9\log\epsilon_N\}\\
 &\le -18V\log N+6V\log\log N+O_c(V),
\end{aligned}
\tag{13}
\]

uniformly for 0<=t<=1/2592, since
E_N(t)<=(12/2591)V+62208/2591.
This is a proved original-measure small-neighborhood estimate, not an
extrapolation of N=432 calculations. It does not assert that the inherited
negative certificate extends to such a sequence of radii or centers.
For finitely many specified neighborhoods, their proved bounds can be
summed; no covering or count of the entire negative sector is supplied.

## 6. Full source dictionaries and the exact remaining gap

The canonical maximum need not be gauge invariant. It was not replaced
by its gauge-fixed value: the pointwise domination M<=p_s in (4) is used
first, and only the invariant event's reference probability is bounded.
Every zero mode and fully saturated coefficient remains present.

For the literal physical dictionary
\(q_K=\sum_I T_{KI}p_I(-t)\), define its actual retained multiplier

\[
\kappa_T(U)=
 \max_K\rho^{|K|}\sum_I |T_{KI}(U)|\,2^{|I|}.
\]

Its source envelope is at most kappa_T p_s. If an actual finite bound
\(\kappa_{\mathcal O}=\operatorname*{ess\,sup}_{\mathcal O_\epsilon}\kappa_T\)
is supplied, multiply the right sides of (2)-(3) by kappa_O.
All fundamental clovers, transports, physical rescalings and repeated
contacts remain in T. No uniform bound on kappa_O is asserted and the
source radius is not reduced.

At the inherited negative mass the entire known gauge/center orbit
contributes very little signed loss. The rest of the negative sector
and the global signed/source tails remain separate requirements.
Neither a physical root nor C14 closure is inferred.

## Appendix: an independent tree-gauge cover and its residual rotation

This gives a second derivation with a weaker constant, and tests the
global-gauge issue explicitly.

Choose root 0 and, for each nonzero site, subtract one from its first
nonzero coordinate to obtain its parent. This defines a spanning tree
of V-1 original edges with depth d(x)=sum x_mu<=4(N-1).
Let Gamma_x be its rooted transport. The based gauge fixing is

\[
\widehat U_{xy}=\Gamma_x U_{xy}\Gamma_y^{-1}.
\]

Every tree link is I. Original product Haar factors exactly into the
V-1 transport variables and the L=3V+1 free links:
successive multiplication by each parent transport preserves Haar, as
does the left/right change of each free link. Since p_s and S are gauge
invariant, integrating the transport variables contributes one, leaving
the same normalized original density with the tree set to I.
The original Wilson graph and Majorana modes are not reduced.

A further site gauge h gives
widehat(U^h)=h_0 widehat U h_0^(-1). A center dressing multiplies each
free link by zeta_x sigma_e zeta_y, where zeta_x is its tree-path sign.
Thus one must retain both a residual global conjugation and the two
center choices on every free link.

Unitary-product telescoping puts every free link within
delta=[8(N-1)+1]epsilon of plus or minus a common global conjugate of
widehat U^0. A delta/2-net of SU(2)=S^3 has cardinal at most
(1+4/delta)^4<= (1+8/delta)^4 by disjoint ambient R^4 balls of radius
delta/4. Replacing the global rotation by a net representative enlarges
the free-link radius only to 2delta. Applying (6) to the exact tree-fixed
density, whenever delta<=1/2, gives the independent bound

\[
\mu_s(\mathcal O_\epsilon)
 \le(1+8/\delta)^4
 [\min\{1,31104(1+24\log N)^{3/2}\delta^3\}]^{3V+1}.
\]

For the N=432 input, delta=3449epsilon. Exact arithmetic gives
(1+8/delta)^4<10^52 and
3888*13^3*(2delta)^3<10^-25. After the same full-mass denominator cost,
this weaker route gives 10^-2612057803173, hence 10^-2600000000000.
Ignoring the residual global rotation would be incorrect.
Both derivations preserve the actual density; neither assumes that
center dressings preserve the Wilson action.

## New verification only

Run:
~~~sh
python3 -I -B verify_gauge_orbit.py
~~~

The verifier checks new original-tree geometry and counts, exact
noncommuting rational SU(2) tree-gauge covariance with a nontrivial root
rotation, the center-sign pushforward and product telescoping radius,
and all rational heatbath/net/denominator budgets above.
Its negative controls reject dropping the residual global rotation or
the free-link center signs. It evaluates no Haar integral and reruns no
old sign or positive-box certificate. The all-field statements follow
from the analytic finite covers and full-conditional proofs.
