# C15 exact S³ plus one sign orbit reducer: true contact still has both signs

Native N6→2 fixed-output AP m=0 positive first lift, original two outgoing
external angle marks and z=log 2 as in c15_w5_slab_orbit_mass_no_go.md
(7edd05aeb73a0eb72fa2abb1a25ccb59cbcb400855706547cecaf3937c3ce322).
Source October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 Block.lean
b5b53828c5fb3fe94e1a69a4b0a24625371290ad lines 32–51,53–79 and
History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f 120–128.
Integrate the full fine site SU(2) variable at center a, and keep
the exact sign sum at center b. All fixed outputs, remaining
labels, fine body and original denominators remain in the law.

For each fixed actual U,t_native, collect outside terms as a common
factor. Conditional on sign v=±1 at b, exponent as a function of
g_a (=h∈S³) is
  v B+h·(P+v Q).
Here P is sum of the weighted alignment quaternions for the six
a-external labels, B scalar log field at b from its six external
labels, and Q is weighted vector sum from both true shared labels.
Include their incoming/outgoing orientations by actual quaternion
multiplication; sign multiplication on b changes both shared terms.
All eight incident terms at a kept. Averaging preserves Wilson,
first oriented Pf, tag likelihood and gauge-invariant χχ mark.

Let W_v=P+vQ, R_v=||W_v||, and let
 Z(r)=Σ_{k≥0}(r²/4)^k/[k!(k+1)!],
 M(W)=∇_W Z(||W||), H(W)=∇²_W Z(||W||).
The exact one-center raw normalization is
  F= (1/2)Σ_v exp(vB) Z(R_v).
For arbitrary differentiable actual histories of B,W_v the ordered
mixed raw moment is exactly the sum over v of exp(vB)/2 times
  Z (v B_{λτ}+ B_λ B_τ)
  + v B_λ M·W_{v,τ} + v B_τ M·W_{v,λ}
  + M·W_{v,λτ} + W_{v,λ}^T H W_{v,τ}.
The first raw derivative is the same sum of
  Z v B_λ + M·W_{v,λ},
and similarly for τ. This is raw, and its true connected score and
contact are respectively F_λ/F and F_λτ/F−F_λF_τ/F².
H can be evaluated radially,
  H=(Z'/r)I + (Z''−Z'/r) W W^T/r²,
with the r=0 value I/4 by the exact series. If an actual ordered
quaternion path contributes W_{v,λτ} or B_{λτ}, do not drop it.

In the original two marks, λ changes just P, and τ changes just B.
Write w_v=exp(vB)Z(R_v)/(2F) and a_v=M(W_v)·P_λ/Z(R_v).
The integrated contact simplifies to the exact
  ∂λ∂τ log F = 2 B_τ w_+ w_- (a_+−a_-).
No independence of s,t or fine U assumed. For a gauge-invariant
mark H_0 (such as full χχ trace) multiply every *raw* orbit jet by
H_0 before integrating over the remaining U and labels, then form
the same true normalized quotient. The normalized derivative of a
constant mark within an individual orbit is still zero.

**Actual sign pair surviving full SU(2) at a.** Take U fine flat
and pure gauge with all non-a gauges I except b=e^{θT},
T=iσ1. The external V are exactly the two previous marked T
links and I elsewhere; only V is externally fixed, not rotated.
For the a variable, choose quaternion basis (e0,e1) along (I,T).
With c=cos θ, s=sin θ,
  W_v/z=(5+2vc, 1+2vs,0,0), P_λ=−z e0,
  B/z=5c+s, B_τ=−zc.
Both shared positive labels are present (periodic side two).
Thus the contact sign for c>0 equals the sign of m_+−m_- with
m_v=z(5+2vc) [Z'(R_v)/R_v]/Z(R_v).
For b=I the transverse coefficient is identical for ± and
m_+>m_- by the strict positivity of the tilted variance of h0
under finite quaternion fields (or the exact intervals below).
For the distinct real rational exterior gauge b=(64+1023 T)/1025,
c>0 but the transverse coefficient strongly shifts R_+.
The exact rational series verifies:
   b=I: m_+ in (707/1000, 708/1000), m_- in (439/1000, 440/1000);
   b=(64+1023 T)/1025: m_+ in (575/1000,576/1000),
                        m_- in (600/1000,601/1000).
In particular this gives strictly positive versus negative
integrated native log-contact. The verifier encloses log 2 and
all positive Bessel series outward by Fraction and tail ratios,
not numerical special-functions. Exact flat labels agree, and
both signs persist on true open neighborhoods by strict branches
and continuity. These are distinct residual orbit coordinates
after integrating a and the sign at b, although their full
fine fields lie in the same gauge class. A full continuous
integration at b could change the conclusion. This is not
the ambient normalized χχ sign or a W5 admissibility theorem.

Multi-site follow-up: integrating k continuous centers requires
the complete actual residual external quaternion fields P_i
and an orientation-sensitive real 4×4 bilinear matrix per
retained intercenter edge (summing labeled parallels only after
their genuine coefficients). Ordered source derivative fields
and contact matrices with complete tag identities/weights are
additional required inputs. A single scalar J or pair of
one-center radial norms does not track relative orientation in
this integral. No sampling/Git.

