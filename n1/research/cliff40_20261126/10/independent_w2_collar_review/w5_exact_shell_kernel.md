# Exact four-dimensional shell payment for a conditional W5 tree kernel

Conditional norm calculation, not an estimate on the physical coefficients. The pinned [W5 Eqs. (8)–(17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L152-L253) uses maximum-coordinate distance with diagonal steps, and connected covers by radius-B balls whose center adjacency obeys sep≤1. Write τ=a+δ. Axis-neighbor Manhattan shells would pay the wrong connector lengths here.

## Shells and rooted tree row sum

In Z⁴ the exact shell is N(0)=1 and N(r)=(2r+1)^4−(2r−1)^4=64r³+16r for integer r≥1. On a rectangular periodic quotient each difference class at max-distance r has a shortest centered representative in that same Z⁴ shell, so N bounds it above independent of the periods. Set

    S(s) = Σ_r N(r)e^(−sr)
         = (1+76 z+230 z²+76 z³+z⁴)/(1−z)^4, z=e^(−s), s>0.

This is exact on Z⁴, using only one fourth-order pole rather than Eq. (15)'s ball-volume fifth-order upper bound. It is asymptotic to 384/s⁴ as s↓0.

Suppose the actually lifted ordered tree coefficients have an edge envelope k(v,w)≤κ e^(−α d(o_v,o_w)). Suppose chosen connected vertex covers contain their declared origin as a ball center, and define U*=sup_o Σ_{v:o_v=o}u(v)e^(τ c(v)). From a shortest diagonal path between the already present centers, the connector adds only max(0,r−1) new centers; if r≤1 the covers already meet in the center graph. Thus the priced child row sum in the [rooted tree lift](rooted_bad_event_cover_bridge.md) obeys

    h ≤ κ U* {1+e^(−τ)[S(α−τ)−1]}.

If an origin is only covered (not itself chosen as center), pick a covered center in each existing cover, giving cost ≤max(0,r+2B−1). A safe fallback is

    h ≤ κ U* e^[τ max(0,2B−1)] S(α−τ),

or one can ensure an origin center at cost at most B more centers per vertex and book that cost in U*. These are upper bounds on chosen covers; no lower bound on an isolated two-point support proves one can join arbitrary fixed covers for free.

With the stated uniform per-origin envelope, α>τ is the sharp threshold for finiteness of this literal anchored radial majorant on Z⁴; at equality all positive shells survive, and a nonzero translation-invariant saturating envelope diverges. The sufficient tree smallness condition is κU* < {e[1+e^(−τ)(S(α−τ)−1)]}⁻¹ when origin centers are available. With extra reserves, replace τ by the actual total edge exponent paid. Spatial absolute summability without this smallness is not an all-depth result. A polynomial prefactor slower than r^−4 does not rescue α=τ; (1+r)^−p rescues the borderline iff p>4 for a literal radial shell envelope. No claim about the physical α or κU*.

## Direct W5 Eq. (14) anchor-to-hit sharpening

Let C connected ball centers cover a support containing o and x. There is a shortest simple path of ≤C−1 between a center covering o and one covering x. Hence sep(o,x)≤2B+C−1, so C≥max(1,r−2B+1). This strengthens the distance comparison used in Eq. (14) for B>0. With origin-price slack ε>0 and bound γ_orig from Eq. (13), it gives

    hit ≤ γ_orig · [ (4B+1)^4 e^(−ε)
                     + Σ_{r=2B+1}∞ (64r³+16r)e^[−ε(r−2B+1)] ].

For B=0 this is e^−ε S(ε). For arbitrary B the tail is one finite polynomial shift of the same shell series; only 4th-order pole as ε↓0. This branch of the argument pays for support-root incidence separately from the edge row sum. To use it in Eq. (17), take origin activity price exponent a+δ+ε and keep the remainder at a+δ; reserve ε may not also be spent on anchored jets or forced-sector restoration. This bound is uniform on the torus and does not infer actual W5 activity geometry or the primitive tree-lift inequality.

Exact checker: `python w5_exact_shell_kernel.py`; it checks shell/count formulas and rational bounds on finite sums and infinite tails. No fitted parameter is claimed physical.
