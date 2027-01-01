# Exact smooth uniform flux defeats a fixed GOOD scalar cap for \(S_1^+\)

Keep the original normalized W5 first step, exact positive pinned scalar, and the prescribed positive reference \(S_1^+\) for its proposed next input. Work on the actual GOOD fine radius \(r>0\) fixed independently of \(g\) in the [interacting compact component][component]. Its real retained-background rectangle and all kernel and field conventions are unchanged.

There are two explicit, fixed, nonflat smooth backgrounds \(V_1,V_2\) on the same sufficiently large compatible torus, both legitimate GOOD fine evaluations in the proposed next step, such that no choice of next coupling \(g_1(g)>0\) makes the exact vacuum-subtracted scalar interaction uniformly bounded on this fixed GOOD domain as \(g\downarrow0\). This statement concerns the prescribed \(S_1^+\) and its exact interaction. It uses the actual compact first-step scalar rather than a formal perturbation series. The local result on the shrinking \(O(g)\)-curvature cone is consistent with this obstruction.

## Literal normalization of the arithmetic block on a uniform flux

Use a fine period \(3N_1\) in direction one, with \(N_1\) a sufficiently large multiple of six, and compatible multiples in the other directions. Choose either \(n=1\) or \(n=2\) and set
\[
       \alpha=\frac{2\pi n}{3N_1}.
\]
The fine links \(U_{y,2}=\exp(i\alpha y_1\sigma_3)\) with all other directions identity are exactly periodic. All fine \(12\)-faces equal \(\exp(i\alpha\sigma_3)\), with the other five orientations identity. The Wilson action is
\(4\cdot81V_c(1-\cos\alpha)\), where \(V_c\) is the first retained volume.

In the [original W5 path order][kernel] the transport of the root-to-offset segment for \(r\in\{0,1,2\}^4\) is
\(\exp(i\alpha(3X_1+r_1)r_2\sigma_3)\). All factors commute. The complete literal path for a bond in direction one therefore contributes
\(\exp(-i3\alpha r_2\sigma_3)\); for direction two it contributes
\(\exp(i3\alpha(3X_1+r_1)\sigma_3)\); in directions three and four it is identity. Periodicity gives the same identities across the seams. The exact arithmetic quaternions are
\[
 \begin{aligned}
 q_{X,1}&=c_\alpha e^{-i3\alpha\sigma_3},&
 q_{X,2}&=c_\alpha e^{i(9\alpha X_1+3\alpha)\sigma_3},\\
 q_{X,3}&=q_{X,4}=\mathbf1,&
 c_\alpha&=(1+2\cos(3\alpha))/3 .
 \end{aligned}
\]
At the chosen small \(\alpha\), \(c_\alpha>0\). Define \(V^{(\alpha)}\) by the displayed unit directions \(q_e/|q_e|\). This is an explicit retained field, used as the prescribed external argument of the exact arithmetic kernel. The denominator of that kernel is still its full one-link integral. The leading classical pin price \(4\kappa(|q_e|-v_e\cdot q_e)\) and its first derivative in the fine links are zero at this fine field, since \(v_e=q_e/|q_e|\). The retained \(12\)-faces are exactly \(\exp(i9\alpha\sigma_3)\); all other orientations are flat.

The fine Wilson force vanishes for all fine Lie variations. For the color component parallel to \(\sigma_3\), in each incident coordinate plane the two adjoining oriented face terms have opposite incidence signs and the same constant sine. For either perpendicular component, the trace of its Lie generator against the commuting diagonal plaquette is zero. These cancellations hold across the same periodic gauge seam. Thus the fine field is an exact real stationary point of the dimensionless classical action in the definition of the [compact scalar rate][rate].

To identify the global minimum, put the field into the actual fine rooted forest gauge, leaving the retained roots fixed. Its independent link chords from the staircase over \(V^{(\alpha)}\) are \(O(\alpha)\), uniformly over the periods and holonomies. Indeed an internal rooted edge is a loop of bounded plaquette area. A crossing link compared to the literal thin root connector costs the same bounded number of fine face variations. Every path in the arithmetic average differs from that connector by the same local comparison, so \(q/|q|\) is \(O(\alpha)\) from it. This places the fine field in the small reference ball. The [original relative difference-squares proof][relative] applies with the local entropy term deleted, since its Wilson and classical pin part already gives the relative lower bound after subtracting the linear derivative. The derivative at this fine field is zero. Hence the fine uniform flux is a global minimizer in the original compact domain, and its actual compact rate is exactly
\[
               {\cal I}(V^{(\alpha)})
                   =324 V_c(1-\cos\alpha).                 \tag{1}
\]

## Exact positive reference value and the two ratios

All the transports in the [positive compact reference][reference] commute with the common retained face vector in orientation \(12\). That vector is constant over cells. The exact complete convolution therefore uses its zero-momentum coefficient. The [original Schur symbol][symbol] gives \(K_{1,12}(0)=1\), since its factors \(r_\mu,T\) are all one at zero. Consequently the first two positive-square terms in the reference reduce to \(\tfrac14\operatorname{Tr}f_{12}^{\,2}\) per coarse face, with the original stabilizing term still present. For \(w=\cos(9\alpha)\) their total is \(2(1-w^2)+2(1-w)^2=4(1-w)\). Thus
\[
               S_1^+(V^{(\alpha)})
                   =4V_c(1-\cos(9\alpha)),\qquad
 \frac{{\cal I}(V^{(\alpha)})}{S_1^+(V^{(\alpha)})}
                   =81\,\frac{\sin^2(\alpha/2)}{\sin^2(9\alpha/2)} .
                                                               \tag{2}
\]
The ratio is strictly increasing on \(0<9\alpha/2<\pi\). Indeed the derivative of \(\log(\sin x/\sin 9x)\) is
\(\cot x-9\cot(9x)>0\) there, because the function \(y\cot y\) decreases on \((0,\pi)\). The latter follows by differentiation from \(\sin y\cos y<y\). Both reference values in (2) are nonzero. The two allowed positive fluxes therefore give distinct exact ratios on the same fixed torus.

## These are actual next-step GOOD evaluations

Construct a next retained field from each \(V^{(\alpha)}\) by the same normalized polar direction of its arithmetic quaternions, again only as an explicit choice of external field. The preceding path computation applies also when a direction has a constant diagonal link phase. Such a phase just multiplies its thin contribution by its cube. Therefore the next field has constant face angle \(81\alpha\) in orientation \(12\), with all other orientations flat. It lies in the admitted fixed small real retained-curvature domain once \(N_1\) is sufficiently large. In the next original forest, the actual fine \(V^{(\alpha)}\) is \(O(\alpha)\) in independent link angles from the next staircase, by the same path and plaquette comparisons. The actual normalized positive-reference stationary fine field is \(O(81\alpha)\) from this staircase, uniformly in the small proposed next coupling, by the [accepted stationary theorem][stationary]. The relative independent angles of \(V^{(\alpha)}\) at that stationary center are therefore \(O(\alpha)\). Both fluxes lie inside the fixed GOOD angle \(r\) by increasing \(N_1\) once. This evaluation allows the actual retained fields, forest, and periodic holonomies for each flux. It does not require a globally small-link gauge for a nonzero flux sector.

At the identity retained and fine field, evaluation is plainly GOOD as well. All these scalar evaluations are gauge invariant. Using different admissible retained centers to evaluate the same next fine interaction does not change its exact normalization or allow a field-dependent vacuum. The scalar value of its displayed field-independent vacuum cancels when subtracting identity.

## Consequence for any proposed next coupling

Put \(\lambda(g)=(g/g_1(g))^2\), \(s_n=S_1^+(V^{(\alpha_n)})/V_c>0\), and \(i_n={\cal I}(V^{(\alpha_n)})/V_c\) for \(\alpha_n=2\pi n/(3N_1)\). The [exact compact rate][rate], including the normalized gauge denominator and pinned Majorana integral, gives
\[
 \frac1{V_c}
 \left(\log\frac{\rho_g(V^{(\alpha_n)})}{\rho_g(\mathbf1)}
           +\frac{S_1^+(V^{(\alpha_n)})}{g_1(g)^2}\right)
   =\frac{\lambda(g)s_n-i_n}{g^2}
      +O(1+\log(1/g)).                                     \tag{3}
\]
All errors are uniform over the two fields. Since \(i_1/s_1\ne i_2/s_2\), for any real \(\lambda\)
\[
 \max_{n=1,2}|\lambda s_n-i_n|
 \ge d_*:=\frac{s_1s_2}{s_1+s_2}
                       \left|\frac{i_2}{s_2}-\frac{i_1}{s_1}\right|>0 .
\]
At least one of the two differences in (3) therefore grows in magnitude at least as \(d_*/g^2-C(1+\log(1/g))\). A volume-independent absolute rooted GOOD cap would bound each total evaluation by the cap times \(V_c\) and would bound each difference from identity by twice that amount. No bounded cap can hold. This exact test defeats scalar coupling retuning alone for the prescribed compact action on the original fixed GOOD domain. It leaves open an independently matched nonlinear reference or an integration class whose GOOD domain shrinks with \(g\).

[rate]: wilson_w5_global_rate_and_cap.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md
[reference]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_20261124/reference/positive_compact_reference.md
[symbol]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/compact/loop_reference_realization.md
[relative]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/205
[component]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md
[stationary]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/all_depth_stationary_mean.md
