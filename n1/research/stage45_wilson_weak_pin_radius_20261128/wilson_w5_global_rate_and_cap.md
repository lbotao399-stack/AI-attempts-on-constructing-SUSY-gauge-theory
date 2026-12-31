# Global compact rate and an actual obstruction to the W5 scalar cap

Use the original normalized arithmetic W5 gauge kernel at stiffness \(\kappa\) (the project uses \(\kappa=1\)), bare Wilson fine action, original unit Majorana pin and original thermal boundary conditions. Let \(\rho_g(V)\) be the exact scalar coefficient with retained and original Grassmann variables set to zero, with the constant positive charge orientation. Work at the small signed masses of the original all-compact pinned gap. The statements apply uniformly to all compatible periodic coarse lattices, all compact real fields, and their holonomies.

Define the **actual compact classical rate**
\[
 {\cal I}(V)=\min_{U\ {\rm in\ the\ original\ fine\ forest}}
 \left[
 S_W(U)+4\kappa\sum_e\bigl(a_e(U)-v_e\cdot q_e(U)\bigr)
 \right],
 \qquad a_e=|q_e|.
                                                               \tag{1}
\]
Every \(q_e\) is the full original 81-path quaternion average and \(v_e\) is the retained unit quaternion. All independent compact fine coordinates enter the minimum. It need not be attained on the small smooth branch. Let \(V_c\) be the number of coarse cells. Then
\[
 \left|
 \frac{g^2}{V_c}\log\frac{\rho_g(V)}{\rho_g(\mathbf1)}
     +\frac{{\cal I}(V)}{V_c}
 \right|
 \le Cg^2(1+\log(1/g)).                                      \tag{2}
\]
This is a uniform real scalar estimate, independent of any rooted expansion on the rough output domain.

For the actual prescribed positive reference \(S_1^+\) and any even coarse periods, there is an explicit real center-valued background \(V^{\rm fr}\) with
\[
 S_1^+(V^{\rm fr})=48V_c,\qquad
 {\cal I}(V^{\rm fr})\le8\kappa V_c.                          \tag{3}
\]
In fact comparison to the flat vacuum gives the stronger one-sided lower bound
\[
 \frac1{V_c}\left[
 \log\frac{\rho_g(V^{\rm fr})}{\rho_g(\mathbf1)}
       +\frac{S_1^+(V^{\rm fr})}{g_1^2}\right]
 \ge \frac{48(g/g_1)^2-8\kappa}{g^2}-C .                     \tag{4}
\]
Here \(g_1\) is any proposed next coupling. For the original \(\kappa=1\) and \(g_1/g\to1\), an absolute global interaction envelope must have coefficient at least \(40\) in front of \(g^{-2}\). In particular neither the original fixed cap nor the existing coupling-scaled cap with its stipulated rare reserve can accommodate this reference and coupling choice.

## Exact real scalar rate

Write \(t=4\kappa/g^2\), \(k_t=e^t/Z(t)\), and
\[
 h_g(a)=\log Z(ta)-ta-\log Z(t)+t .
\]
As follows directly from the original one-link integral,
\(0\le(\log Z)'(s)\le1\) for \(s\ge0\). The upper bound is the expectation of the first unit-quaternion coordinate. The lower bound follows by pairing that coordinate with its negative. Consequently \(0\le h_g(a)\le t-\log Z(t)\) for \(0\le a\le1\). Also \(Z(t)e^{-t}\ge c(1+t)^{-3/2}\), by restricting Haar measure to an angle ball of radius \(c(1+t)^{-1/2}\) about the Laplace maximizer. In particular
\[
                  0\le h_g(a)\le C(1+\log(1/g)) .
\]
The exact normalized coarse-link factor divided by \(k_t\) is
\[
 \exp\!\left[-\frac{4\kappa(a-v\cdot q)}{g^2}-h_g(a)\right].
\]
This holds also at \(q=0\).

Fix the common factor \(C_g=3^{-6V_c} k_t^{4V_c}\). The [all-compact positive pinned scalar][body] has exact fine scalar \(f(U)\) after this constant, with \(e^{-CV_c}\le f(U)\le e^{CV_c}\). The forest reference is a probability Haar measure with independent nonforest links and normalized orbit frames. The upper bound
\(\rho_g(V)/C_g\le \exp[-{\cal I}(V)/g^2+CV_c]\)
follows directly from \(h_g\ge0\). For the lower bound take any minimizing fine field in (1), which exists by compactness and continuity. Restrict every independent fine link to a Haar ball of radius \(g^2\) centered at its minimizing value. Each local Wilson face and each original path average is uniformly Lipschitz in its finitely many link chords. The operations \(q\mapsto |q|\) and \(q\mapsto v\cdot q\) have uniform Lipschitz constants on their real compact domain, including \(q=0\). The complete classical action therefore increases on that product of balls by at most \(C g^2 V_c\), by the fixed path incidence. There are \(244V_c\) independent fine links and each ball has Haar mass at least \(c g^6\). The lower bounds on \(f\) and the exact entropy factors now give
\[
 -{\cal I}(V)/g^2-C(1+\log(1/g))V_c
 \le \log(\rho_g(V)/C_g)
 \le -{\cal I}(V)/g^2+CV_c .
\]
At identity \({\cal I}(\mathbf1)=0\), since the integrand action in (1) is nonnegative and is zero at the fine identity. This proves (2).

In particular for a chosen reference \(\widetilde S\) vanishing at identity, put \(\lambda=(g/g_1)^2\). The scalar interaction fixed by exact compensation has its leading \(g^{-2}\) coefficient per cell equal to
\[
            \frac{\lambda\widetilde S(V)-{\cal I}(V)}{V_c}
\]
up to \(O(g^2(1+\log(1/g)))\) after multiplication by \(g^2\). This compares a proposed global rare coefficient to the actual compact minimum over all real sectors. A bound on this scalar coefficient alone would not give the required complete rooted compact or guarded-contour envelope.

## An explicit fully frustrated field and a flat fine trial

Index coarse directions by \(\mu=1,2,3,4\), and use even coarse periods in all directions. Let
\[
 s_\mu(x)=(-1)^{\sum_{\nu<\mu}x_\nu},\qquad
              V^{\rm fr}_{x,\mu}=s_\mu(x)\mathbf1 .
\]
For each \(\mu<\nu\), translating the \(\nu\) link by \(e_\mu\) flips exactly its sign, and translating the \(\mu\) link by \(e_\nu\) changes none. Hence every plaquette in all six orientations is \(-\mathbf1\). In the [prescribed positive reference][reference] every face vector \(-i(P-P^\dagger)\) is zero, including on center plaquettes. Both the local square and its entire transported square-root convolution vanish. The remaining exact stabilizer contributes \(2(1-\tfrac12\operatorname{Tr}(-\mathbf1))^2=8\) per face. This gives \(S_1^+(V^{\rm fr})=48V_c\).

Use the 16 parity labels \(x\bmod2\). Among the eight even parity vertices there are four antipodal pairs under \(x\mapsto x+(1,1,1,1)\) modulo two. Assign a different standard unit quaternion \(1,\mathbf i,\mathbf j,\mathbf k\) to each pair, with the same value \(h_x\) at both of its vertices. The four even neighbors \(x+e_\mu\) of any odd vertex belong to distinct antipodal pairs, since any two differ in exactly two coordinates. Define the odd quaternion by
\[
              h_x=\tfrac12\sum_{\mu=1}^4
                               s_\mu(x)h_{x+e_\mu}.
\]
Its norm is one by orthogonality. Since \(s_\mu(x)\) is unchanged under translation in direction \(\mu\), every directed edge, from either parity, satisfies
\[
                   s_\mu(x)\, h_x\cdot h_{x+e_\mu}=\tfrac12 .
                                                               \tag{5}
\]
All \(h_x\) are periodic since the periods are even.

On the fine lattice extend the gauge \(h\) constantly over each \(3^4\) cell. Take its exact pure gauge \(U_{y,\mu}=h_{c(y)}h_{c(y+e_\mu)}^{-1}\). All original intra-cell forest links equal identity. The fine field is flat. Every original literal 81-path transporter from a retained root to the next root equals the same flat connector \(h_xh_{x+e_\mu}^{-1}\), independent of route. Therefore each \(q_e\) has norm one and
\(\tfrac12\operatorname{Tr}[(V_e^{\rm fr})^{-1}q_e]=1/2\)
by (5). The fine Wilson action is zero. The gauge-kernel classical action is \(4\kappa(1-1/2)\) per link, hence \(8\kappa V_c\). This proves (3) directly in the actual W5 geometry.

For completeness, this alignment is optimal among flat pure gauges with arbitrary periodic unit-quaternion potentials for this center pattern. On scalar fine-parity-extended functions on the coarse lattice set
\((T_\mu f)(x)=s_\mu(x)f(x+e_\mu)\).
The four signed shifts anticommute with one another and with the adjoints of each other. The symmetric operators \(A_\mu=(T_\mu+T_\mu^*)/2\) therefore anticommute and satisfy \(A_\mu^2\le I\). Hence \(\|\sum_\mu A_\mu\|\le2\). Applying this to all four real coordinates of any periodic unit-quaternion potential bounds \(\sum_{x,\mu}s_\mu(x)h_x\cdot h_{x+e_\mu}\le2V_c\). Formula (5) saturates the bound. The compact minimum in (1) also allows nonflat fine fields.

## Sharper Haar-ball lower bound for this actual trial

Use the same flat fine trial, and put independent multiplicative principal angles of size \(\le g\) about its \(244V_c\) nonforest links. Haar measure on each complete angle ball is radial and even. The ball mass is at least \(c g^3\) per link. At the trial all \(q_e\) have \(a_e=1\), so the actual dimensionless normalized gauge energy is exactly \(8\kappa V_c\). On this fixed small-angle product of balls the full local dimensionless action including \(g^2h_g(a_e)\) has uniformly bounded second derivatives. Indeed all \(a_e\) stay in a common smooth disk about one, with the uniform exact Haar-normalizer bound of the [intrinsic W5 matching][match]. The retained target can be any unit quaternion there, including either center sign. Use a straight Taylor path in these multiplicative angle coordinates. The independent symmetric ball law centers its complete linear Taylor term. The quadratic expectation of the local remainder costs \(C g^2 V_c\) by finite incidence. Jensen's inequality gives the exact scalar lower bound
\[
  \rho_g(V^{\rm fr})
   \ge C_g\,g^{732V_c}
                      \exp[-8\kappa V_c/g^2-CV_c],
\]
using the uniform pointwise lower bound for the positive pinned scalar. The [global compact scalar upper bound][body] at identity gives
\(\rho_g(\mathbf1)\le C_g\,g^{732V_c}e^{CV_c}\).
Their quotient proves (4).

## Comparison to the actual proposed rare allowance

Any absolute global rooted input cap bounds its scalar value by the cap times \(V_c\) at every real compact field. With the exact common flat scalar vacuum, (4) consequently forces
\[
 \liminf_{g\downarrow0}g^2B_{\rm global}(g)
       \ge 48\liminf_{g\downarrow0}(g/g_1)^2-8\kappa .
\]
Allowing a different field-independent vacuum can divide this lower bound by at most two. Indeed the same cap at both the identity and \(V^{\rm fr}\) bounds the difference of their scalar values by twice the cap, and the vacuum cancels from that difference.

The published [coupling-scaled extension][cap] permits \(B_{\rm global}(g)\le B_0+B_2/g^2+B_{\log}(1+\log(1/g))^4\) only for \(B_2<hr^2/(162\pi^2)\), with \(h=\alpha/(722\cdot13632)<1\) and \(r\le1/4\) by the [original component][component]. Thus \(B_2<1/(2592\pi^2)\). For \(\kappa=1\) and \(g_1/g\to1\) the lower bound is \(40\) with the common flat vacuum, and \(20\) even allowing an arbitrary field-independent vacuum. An \(O(g^{-2})\) cap with this specific rare allocation cannot admit the actual scalar for \(S_1^+\). This obstruction concerns the stated reference and next coupling. It says nothing against an independently derived rough-field treatment or a different positive reference matched to the compact rate.

[body]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/205
[match]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/205
[reference]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_20261124/reference/positive_compact_reference.md
[cap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage45_interface_20261124/compact/coupling_scaled_global_envelope.md
[component]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md
