# Exact site-label compression, fixed one-link fiber

For each axis permutation classify the axes before direction 1. To cross
the one changed bond, its coordinates before that direction must match
the target's and those after it must match the root's; the signed crossing
then equals target-side minus root-side. Subtract the center path's crossing
to obtain the actual axial-frame exponent. The DP uses exact integer
multiplicities of the two root sides and axis-order subsets.

On this fixed torus field, complete bond offset support has 9^4 entries.
Each of three incident sites has 24×43^4=82,051,224 raw FrameTags, but only
16 distinct full axial signatures over that support. The three-variable
joint alphabet is therefore 4096 signatures, before accounting for
unmarked incident factors and additional site variables. Two tests passed,
including 1,984 literal periodic path checks. Replay with Python + mpmath:
`python -W error -B test_site_frame_dp.py`.

The unmarked axis-3 outgoing link at terminal I gives different conditional
Rep.beta scores in a control where only the incoming shared site order is
changed, with difference −146072/2657205. Thus treating the unmarked
conditional factors as identical and cancelling them during differentiation
has no justification in general. This is not proof that their full joint
integral differs, a contraction of the outside tensor, or a result under
the signed interacting C15 measure. No acceptance or score change.
