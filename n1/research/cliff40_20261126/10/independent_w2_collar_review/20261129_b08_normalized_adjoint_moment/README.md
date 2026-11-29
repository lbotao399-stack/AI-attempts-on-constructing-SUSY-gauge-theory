# Exact adjoint moment of the first October gauge push

Source: October YM at `b379615f559643d30b49fb2e05e1efb83d755fc8`.
`YM/RG/Block.lean` lines 35–73 plus `chosen` and `noise_mass`:
frames, connector, prediction, all-tag masses, normalized link noise.
`YM/RG/Patch.lean` lines 118–185: positive-chord min branch, normalized
selected/axial frames, and both predictor branches.
`YM/Gauge/MatrixGroup.lean` lines 112–145: price equals
1 minus normalized real trace. Charged pullback:
SUSY `f01793f6d1f7635210d5a1b0de8629b5596e675c`,
`n1/research/october_route_20261125/w1_body_soul/README.md` §3,
Appendix A and N15 §1.4.

Let η=β×penalty>0. The source's actual normalized noise on one link given
prediction Q is q(VQ⁻¹), with q(g)∝exp(η cos θ), θ the SU(2) class angle.
For the real three-dimensional adjoint representation D, bi-invariance
and Schur give the exact normalized conditional matrix moment

    ∫D(V) q(VQ⁻¹)dV = λ(η) D(Q),
    λ(η)=I₃(η)/I₁(η)>0.

Here I_n(η)=(1/π)∫₀^π e^(η cos θ) cos(nθ)dθ. To derive: SU(2)
class Haar density is (2/π)sin²θ; χ_adj=sin(3θ)/sin θ. The scalar is
(I₂−I₄)/(3(I₀−I₂)); integration by parts gives
I_{n−1}−I_{n+1}=2n I_n/η, hence the stated ratio. The power series provide
positive terms, and the denominator and coefficient scales are fixed by
probability Haar, not arbitrary cut mass. In particular

    η² e^(−η)/24 ≤ λ(η) ≤ min(1,η²/24),

with λ<1 for finite η. For the lower bound retain η³/48 in I₃ and use
I₁≤(η/2) I₀≤(η/2)e^η by the series. For the η² upper bound compare
termwise the I₃ and I₁ scaled series by
(j+1)!/(j+3)!≤1/6. Strict λ<1 also follows from the adjoint normalized
character being strictly less than one off the center and q>0 Haar-a.e.

Now integrate every unobserved bond/tag exactly, conditioning initially
on all site tags. For a *single observed* bond e, the true normalized
first-step output moment is

    E[D(V_e) | U] = λ ∑_(r_left,r_right,t_e) p_left p_right p_e D(Q_e).

There is no other dependence on unobserved neighboring bond tags; exactly
the two endpoint site tags remain because the original connector uses two
frames. For several observed bonds, the same formula multiplies one λ
per **distinct** bond observed once in the adjoint representation, *but
shared site tags still must be summed jointly*. A bond evaluated twice
uses the tensor-product channels 1⊕3⊕5, not λ². This condition prevents
a falsely factored second-step weighting.

This applies directly to the center-versus-adjacent-site Grassmann
coefficient of the second-step color-singlet spin bilinear. The one
center-to-neighbor path is unique and its cross coefficient is a
nonzero scalar times D(V_e), up to a fixed AP endpoint sign. The formula
replaces the noisy observed bond by a tagged local prediction moment,
rather than by 1 or by the bare predictor of a single chosen tag.

Exact native nonconstant control: choose flat periodic fine links by a
site gauge transformation of U=I whose endpoint values around the
observed link of the first coarse lattice differ by i in SU(2). Based
local frame transports are unique flat transports, so every connector
offset gives the same predicted Q, and min branch averaging cannot
cancel it. For U=I take Q=I; for that transformed flat U take Q=i (or
−i, giving the same adjoint). The selected normalized adjoint trace of
the covariant coefficient is respectively +λ and −λ/3, exactly. This
shows nonconstant dependence of the covariant coefficient, not violation
of RP, not negativity of the physical singlet, and not support of a
particular remote link. It also does not claim the generic outer patch
radius is saturated. No ratio of separately normalized coarse laws.

Finite only; no κ or trajectory conclusions; no Git changes. Replay
`python3 -I -B packet/verify.py`.
