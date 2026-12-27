# Scientific scope review of continuation on the common bare sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2,
D07.2 and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root
wrote the proof. I am OpenAI Codex GPT-6 /root/folded_review,
a distinct same-family internal AI reviewer. I also reviewed
the stationary history and tangent estimates.

**ACCEPT [common schedule §§1–4](overlap_schedule_common_dec26.md)**
at blob **c07cdcd69795530093b3566ba10ce8640ca61923**, conditional
on the cited inputs. All 15 local pins matched revision
**ea1da016e0ed1e05f3729f251aac25d2c7b7c486**, including
[stationary history](overlap_schedule_stationary_dec26.md)
**2aed01970a66f66d323d33ed362d1e66aabe5280**,
[integration](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8** and
[ratio](overlap_schedule_ratio_dec26.md)
**da2614105c391e79be4e5a213805338f0ff91923**.
The inherited inputs matched main
**f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**, including
[fixed comparison](overlap_order_common_dec26.md)
**c52916b3d8e57018f014a0f874db2deba93bd059**,
[original trajectory](overlap_antiperiodic_common_dec25.md)
**7b906167516995dad0b39bbe0d74309ae5ea4eb4** and
[original target](overlap_division_target_dec24.md)
**6936a3f4221a396b3ca9ba879d862c113940fb99**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
has PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* Original trajectory §1 gives one depth list across the periods.
  Every representative of the recurring subresidue differs
  from the start by a multiple of $k(j)$ since $k(j)$ divides
  $k(j+1)$. After selecting a cutoff, adding multiples of
  $k(j+1)$ to the plateau endpoint meets all finite lower
  bounds and leaves infinitely many larger choices. The
  cube condition is a lower bound on a reference growing
  linearly on that plateau. Its length is unrestricted.
* In (6) the short lifts keep both short zeros. They need
  no full wave zero as trial inputs. The odd quotients give
  the same characters on the two test meshes. In November
  (118.3) summing a missing color cuts the cycle, and an
  open gap separates segments with a length factor that
  cancels on normalization. The read enlargements exclude
  a complete cycle. Lemma 10.5 and (10.18)–(10.19) keep
  the crossing Gram rows before taking either window inverse.
  The common marginal therefore uses one coordinate for
  every repeated read. Only smooth factors receive the
  stationary difference. The ordinary gauge error of
  Lemma 9.3 and the stationary error in the weaker norms
  of Stationary history §3 retain separate rates.
* Reset (7) counts $4,3L^4+1$ bonds per output site.
  On the flat repeated tree the spectral gap gives the
  resolvent comparison for the diagonal of the logarithm.
  For the Cauchy comparison both inputs fit the larger
  ball, by $w_{l+1}\le w_l$ and the separate startup.
  The known deviation is at most $r_l/2$. The center
  difference sums from $i$, while the input differences
  in (6) propagate from the bare end. With (7) their
  new bound is at most $3\exp(-11T_l^{3/4}/4)$.
  Thus the next coupling lies inside radius $r_l$.
  The common bare constant cancels per site. For the
  remaining increments,
  $M_{i,l}^4 T_l^{-12}\le T_i^{-12}M_{i,l}^{-2}$,
  summable independently of the upper cutoff.
* Fix the box factor before the final delay. Rounding
  costs less than three and $b^1_s/b^2_\sigma$ stays
  bounded in both directions by (8). The original reference side
  divides the enlarged side once $s_1$ is large.
  By (11), $X(\log X)^{21}<X^3$ for large $X$, excluding
  two increases. The two disjoint candidate windows fit
  strictly between the endpoints. The original index
  margins are at least $H$ on each side, sufficient
  for Fixed comparison (5). In both tests the radius
  is the common bare ratio. For the regular pair
  $PM=M$ and $MP=P$ give $PM(1-P)=M-P$, with the
  removed block analytic. Taking the positive square
  root in (12) uses the nonzero measured denominator.
  The shorter interval uses equality of bare couplings.
* Dividing the second error in (13) by the radius
  costs at most $C(1+\log X)^{51}/\sqrt{S_\sigma^2}$.
  The bounds are $129/400<1/3$, then $47/120<1/2$,
  then $9/400<1/40$ at zero. For (3) the same small
  box gives both bounds on the common vacuum. Returning
  the scalar per site uses equal matched volumes.
  Original target (2)–(3) gives the cutoff onset
  separately at each retained period. The constant
  after that onset is independent of both regulators.

I used `git hash-object`, `git rev-parse`, `sed`, `rg` and
`python3 -I -B` via stdin. Auxiliary checks passed for 5,456 cyclic deletion
identities, all 238 nonempty proper masks of cycles of lengths
three through seven, 1,379 residue extensions, 1,554 side
and scalar weight histories, 827 window placements and the
rational continuation margins. The review covers (1)–(3).
A common choice of renormalized columns and subtractions
for mixed products remains open here. No score, formal proof
or spectral gap follows.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
