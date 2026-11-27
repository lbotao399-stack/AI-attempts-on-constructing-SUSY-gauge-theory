# C15: exact finite-energy upper bound on ambient mass of the favorable slab

Original finite N6→2 AP m=0 first lift, native z=log 2 diagnostic,
full fixed output and external angle marking as in
c15_w5_center_contact_slab.md SHA256
d6dbcfd0bea302efc5de035cd1f967a8f15d4933593313a90c268d9accd1a7a8.
Original source covariance: October 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
YM/RG/History.lean blob 33365810cb4e12dac569e2e3b8d5436268614c0f
120–128, Block.lean blob b5b53828c5fb3fe94e1a69a4b0a24625371290ad
32–51, 53–79. This is about the positive, actual ambient finite body
with unchanged V and tag labels, not a surrogate ensemble or Calendar.

On the favorable slab the canonical slope condition implies for
one particular actual marked outgoing edge e at center a
  |ReTr(T V_e Q_e^-1)/2| ≥ 127/128.
Denote this larger necessary event E. Its absolute value is invariant
under both original center signs, so its probability under the exact
two-sign averaged body is exactly the same as under the original raw
tagged law. For this implication no slab posterior is inserted.

Now rotate just the fine site embed(a) by any h∈SU(2), leaving
all output V fixed. Fine product Haar is invariant. The action
changes only the eight incident fine-link variables; all their
affected plaquettes are conjugate to their old values. In four
dimensions six plaquettes meet each fine link, and each affected
plaquette uses exactly two star links, so this is **24** distinct
plaquettes on the actual nondegenerate N6 fine torus. The Wilson
action, positivity/orientation of the lifted Pf and all original
tag priors survive pointwise. The AP seam is kept; the adjoint
stencil and Q are conjugated, not altered in normalization.
On the coarse side exactly eight labeled incident factors
change (count both true positive labels along side-two neighbor
pairs), all other output factors unchanged. Each alignment term
as a function of the unit quaternion h is linear with a unit
coefficient, including incoming inverse orientation. Thus the
exact conditional orbit weight is proportional to exp(h·W),
with ||W||≤8z. Likewise the marked absolute derivative is
|h·b| for a unit b. The finite Haar orbit is genuine even when
the fine field is curved; it uses no closeness-to-flat assumption.

For product Haar integration one can use Fubini instead of
choosing an explicit section: for every fixed original U,t the
ratio of h-integrals over E versus all h is at most the bound
below; integrate that pointwise inequality over U,t, using
the exact fine Haar invariance for each h. This proves an
ambient bound with the original Pf, noise and tag measures,
not merely a conditional probability of the identity field.

For normalized SU(2)=S³ Haar, a coordinate X has density
(2/π)sqrt(1−X²). Hence for t=127/128,
  p0 = P_Haar(|X|≥t)
     ≤ [8 sqrt(2)/(3π)] (1−t)^(3/2)
     = 1/(384π) < 1/1152.
The cap pair is antipodally invariant, so replace exp(h·W)
by cosh(h·W) in its numerator. For r=||W|| the probability
is at most p0 cosh(r)/Z(r), where
  Z(r)=Σ_{k≥0} (r²/4)^k/[k!(k+1)!].
The ratio cosh(r)/Z(r) is nondecreasing on r≥0:
Z'(r)/Z(r) is the cosh-tilted mean of X tanh(rX), which is
at most tanh(r). At maximum r=8 log 2 we have
cosh(r)=65537/512 and r>11/2 (use log2=2 atanh(1/3)
>2(1/3+1/81)>11/16). Sum only terms k=0,…,5 at r=11/2
for a rational lower bound Z_low on the denominator. Then
  mu(slab) ≤ mu(E)
      < (65537/512)/(1152 Z_low) < 1/125 = 0.008.
Therefore the true bad mass is strictly larger than **124/125**
at this diagnostic. The previous slab gate's hypothetical
small-η ambient improvement cannot be attained; this is a
rigorous bound on its mass, not mere weakness of a generic
uninformative finite-energy upper bound. It remains possible
other slabs or a different exact orbit integration could be
useful; no ambient mixed sign follows.

Nonflat concrete atom: take original fine U=I except the
spatial link (1,0,0,0)→(1,1,0,0) set to the unit quaternion
(1−ε²+2ε iσ1)/(1+ε²), e.g. ε=1/128 as a deterministic
geometry check with nontrivial plaquettes. The same 24-star
covariance and slope-coordinate statement holds for every
original tag of positive prior whenever the original Branches
are admitted; neither depends on strict near-flat admission
of this specific ε. On each genuine orbit the open equatorial
region |h·b|<127/128 rejects with positive conditional mass.
The verifier checks the 24 affected labeled plaquettes and
the nontrivial plaquettes of the deterministic defect. It
does not certify actual predictor choices at this specific ε.
For sufficiently small actual admitted defect, one also has
the positive-weight accepted neighborhood proved in the
preceding slab note. Neither open-region fact weakens the
ambient upper bound.

Next engineering action: do not spend time certifying small
η for the old slab at this z. If the transverse rotation can
be integrated analytically on the actual \(S³\) orbit, use
those exact averaged h/score/contact raw moments; otherwise
partition by the net orbit field or use a less restrictive
observable with explicit disjoint-regime bounds. No samples,
Git or external changes.

