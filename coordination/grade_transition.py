"""Independent, incremental grade-only coordination recount.

No call to the milestone replay or scorer is made.  The transition is checked
against the immutable predecessor on the exact source main, using the same
declared atomic weights and all route/source states.  Archived historical
programs are replayed separately rather than asking the live 1.13 validator to
read a 1.14 ledger.
"""
from __future__ import annotations

import copy
import json
import re
import runpy
from fractions import Fraction as F
from pathlib import Path

REASON = ("Cross-family reviewed non-default partial grades on existing route(s); "
          "no criterion, status, weight, or completed-weight change.")
COMPLETION_REASON = ("Cross-family reviewed completion of existing adjoint overlap F02; "
                     "no criterion, weight, route, or scoring-rule change.")
COMPLETION_121_REASON = ("Cross-family reviewed completion of existing adjoint overlap F04 and F08; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_122_REASON = ("Cross-family reviewed completion of existing adjoint overlap F03 and F07; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_129_REASON = ("Cross-family reviewed completion of existing adjoint overlap F09; "
                         "no criterion, weight, route, or scoring-rule change.")
F09_129_HELD = ["D06.2","D09","D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2","F01","F05","F06"]
# Exact #980 scientific authorization: exact four signed independent scope records.
AUTH_130 = {'D03.2.2': {'proofs': {'9327f144481ac45a29055df2d0aa0bca40092993:n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md': ('405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2',
                                                                                                                                                   952,
                                                                                                                                                   'Theorems '
                                                                                                                                                   '1,3,4,5: '
                                                                                                                                                   'short-distance '
                                                                                                                                                   'invertible '
                                                                                                                                                   'coordinates, '
                                                                                                                                                   'reflected '
                                                                                                                                                   'Gram '
                                                                                                                                                   'and '
                                                                                                                                                   'conserved '
                                                                                                                                                   'current '
                                                                                                                                                   'line '
                                                                                                                                                   'uniqueness.'),
                        'c36e0b4c5cb1fb13f1e180425c78e3ab6bfc5bc6:n1/research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md': ('674823e519b703f01a1f50f78ac91f3258a65b38',
                                                                                                                                                    951,
                                                                                                                                                    'Theorem '
                                                                                                                                                    '1, '
                                                                                                                                                    '(15), '
                                                                                                                                                    'Corollary '
                                                                                                                                                    '1 '
                                                                                                                                                    'and '
                                                                                                                                                    '(15b): '
                                                                                                                                                    'exact '
                                                                                                                                                    'physical '
                                                                                                                                                    'null '
                                                                                                                                                    'quotient, '
                                                                                                                                                    'derivative/profile '
                                                                                                                                                    'identities '
                                                                                                                                                    'and '
                                                                                                                                                    'admitted '
                                                                                                                                                    'retained-level '
                                                                                                                                                    'labels.'),
                        'f23a36a2d1f6bc8ac34d4471d4d6321bbd58ad79:n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md': ('9619a59c52f07cfea9d24405b46bfa1a675e0575',
                                                                                                                                                 955,
                                                                                                                                                 'Theorem '
                                                                                                                                                 '2(a,b,c), '
                                                                                                                                                 '(9)–(12): '
                                                                                                                                                 'same-trajectory '
                                                                                                                                                 'lower '
                                                                                                                                                 'physical '
                                                                                                                                                 'comparison, '
                                                                                                                                                 'bounded '
                                                                                                                                                 'coordinates, '
                                                                                                                                                 'onto '
                                                                                                                                                 'quotient '
                                                                                                                                                 'and '
                                                                                                                                                 'exact '
                                                                                                                                                 'separated '
                                                                                                                                                 'correspondence.')},
             'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D03-2-2-dec27.md',
                        'ec76de7dba97662265106eca141da2f7c50c554d',
                        980,
                        6517896318,
                        'OpenAI Dot GPT-6 /root/944_ward_math',
                        'OpenAI GPT-6',
                        'Anthropic Claude',
                        '§5, all five unchanged D03.2.2 clauses; §1 actual proof/author pins; signed different-family '
                        'scientific reviewer, exact root-recorder receipt.')},
 'D09': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '1–3, '
                                                                                                                                          'equations '
                                                                                                                                          '(1)–(7), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4, '
                                                                                                                                          '§8 '
                                                                                                                                          'electric '
                                                                                                                                          'limitation: '
                                                                                                                                          'all-weight '
                                                                                                                                          'operator '
                                                                                                                                          'realization, '
                                                                                                                                          'dense '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'graded '
                                                                                                                                          'spacelike '
                                                                                                                                          'locality.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D09-dec27.md',
                    'a22c0cf2a16629c381af5bcb5ee32cd174ac7859',
                    980,
                    6517896399,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§2, unchanged D09 clauses 1–3; §1 exact repaired #971 author proof; signed different-family '
                    'scientific reviewer, exact root-recorder receipt.')},
 'F01': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorem '
                                                                                                                                          '2 '
                                                                                                                                          '(5), '
                                                                                                                                          'Theorem '
                                                                                                                                          '3(c), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4(b,c) '
                                                                                                                                          '(9)–(10): '
                                                                                                                                          'all-weight '
                                                                                                                                          'common '
                                                                                                                                          'physical '
                                                                                                                                          'current '
                                                                                                                                          'distributions, '
                                                                                                                                          'full '
                                                                                                                                          'spinor '
                                                                                                                                          'localized '
                                                                                                                                          'operators '
                                                                                                                                          'and '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'estimates.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F01-dec27.md',
                    '74145f31a10c9641ffb3ca5d4bb48083f9a9066e',
                    980,
                    6517896530,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§3, unchanged F01 clauses 1–2; §1 exact repaired #971 author and inherited current pins; signed '
                    'different-family scientific reviewer, exact root-recorder receipt.')},
 'F05': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '2,3(c),4(a,b,c) '
                                                                                                                                          '(5),(8)–(10), '
                                                                                                                                          'Corollary '
                                                                                                                                          '1 '
                                                                                                                                          '(28): '
                                                                                                                                          'full '
                                                                                                                                          'local '
                                                                                                                                          'invariant '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'exact '
                                                                                                                                          'interleaved '
                                                                                                                                          'charge-product '
                                                                                                                                          'graph-limit '
                                                                                                                                          'exchange.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F05-dec27.md',
                    'a48d89d360433cc401e2b4d1c2672db531005386',
                    980,
                    6517896621,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§4, unchanged F05 clauses 1–3; §1 exact repaired #971 author proof and inherited graph/product '
                    'limits; signed different-family scientific reviewer, exact root-recorder receipt.')}}
WEIGHTS_130 = {"D03.2.2": F(6,5), "D09": F(2), "F01": F(1), "F05": F(2)}
HELD_130 = ["D01.2", "D06.2", "D08", "D11", "D12", "E07.2", "E08.2", "E09", "E10.2", "E11",
            "E12.2", "E13.2", "E14.2", "E15.2", "E16.2", "F06"]
AUTH_131 = {'D12': {'proofs': {'911e15e7618d82a0f2feb996392779b66af75e72:n1/research/overlap_adjoint_20261205/overlap_d12_cross_family_review_dec26.md': ('d868659401bd5926a53f16614e93ca3e43dc8198',
                                                                                                                                               982,
                                                                                                                                               'Proposition '
                                                                                                                                               '1, '
                                                                                                                                               '§§1–4: '
                                                                                                                                               'supported '
                                                                                                                                               'selection '
                                                                                                                                               'with '
                                                                                                                                               'simultaneous '
                                                                                                                                               'Lusin '
                                                                                                                                               'continuity, '
                                                                                                                                               'all-field '
                                                                                                                                               'boundary '
                                                                                                                                               'and '
                                                                                                                                               'charge '
                                                                                                                                               'transfer, '
                                                                                                                                               'and '
                                                                                                                                               'unchanged '
                                                                                                                                               'D12 '
                                                                                                                                               'criteria.'),
                    '79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md': ('f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5',
                                                                                                                                                   986,
                                                                                                                                                   '§§1–4: '
                                                                                                                                                   'adopt '
                                                                                                                                                   'the '
                                                                                                                                                   'restricted-measure '
                                                                                                                                                   'support, '
                                                                                                                                                   'realizability '
                                                                                                                                                   'by '
                                                                                                                                                   'central-vector '
                                                                                                                                                   'expectations '
                                                                                                                                                   'in '
                                                                                                                                                   'the '
                                                                                                                                                   'original '
                                                                                                                                                   'representation, '
                                                                                                                                                   'and '
                                                                                                                                                   'all '
                                                                                                                                                   'three '
                                                                                                                                                   'D12 '
                                                                                                                                                   'clauses.')},
         'review': ('79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/pr982-D12-proposition1-independent-frozen-ACCEPT-dec27.md',
                    'fb67fd6bbf994af4d837adfd59931ee410a4e2e4',
                    986,
                    6518083036,
                    'OpenAI Dot GPT-6 /root/944_ward_scope',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§1 Proposition 1 support refinement, §2 pinned inputs, and exact assessment of all three '
                    'unchanged D12 clauses.')},
 'E09': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§§1–5, '
                                                                                                                                             'equations '
                                                                                                                                             '(1)–(8): '
                                                                                                                                             'finite '
                                                                                                                                             'current '
                                                                                                                                             'mixing '
                                                                                                                                             'and '
                                                                                                                                             'line, '
                                                                                                                                             'physical '
                                                                                                                                             'units, '
                                                                                                                                             'common '
                                                                                                                                             'product '
                                                                                                                                             'hierarchy '
                                                                                                                                             'and '
                                                                                                                                             'prescription '
                                                                                                                                             'scope.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_normalization_dec26.md': ('fde0603d4a872a79d59330396ea202445539385f',
                                                                                                                                                      953,
                                                                                                                                                      '§§1–5, '
                                                                                                                                                      'equation '
                                                                                                                                                      '(1): '
                                                                                                                                                      'physical '
                                                                                                                                                      'normalized '
                                                                                                                                                      'opposite '
                                                                                                                                                      'flux '
                                                                                                                                                      'transformation '
                                                                                                                                                      'with '
                                                                                                                                                      'arbitrary '
                                                                                                                                                      'distant '
                                                                                                                                                      'spectators; '
                                                                                                                                                      'exact '
                                                                                                                                                      'coefficient '
                                                                                                                                                      'and '
                                                                                                                                                      'common '
                                                                                                                                                      'modulus.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_local_dec26.md': ('1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1',
                                                                                                                                              953,
                                                                                                                                              '§§1–5, '
                                                                                                                                              'equation '
                                                                                                                                              '(12): '
                                                                                                                                              'actual '
                                                                                                                                              'localized '
                                                                                                                                              'flux '
                                                                                                                                              'extraction '
                                                                                                                                              'and '
                                                                                                                                              'spectator-independent '
                                                                                                                                              'estimate '
                                                                                                                                              'at '
                                                                                                                                              'fixed '
                                                                                                                                              'period.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E09-dec27.md',
                    'fc4708c72732cbf24ac3b5c109362569c6bb782a',
                    989,
                    6518088097,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E09 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'E11': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md': ('edab90a8a9682744de1942fb76ac6a3278f9a0cc',
                                                                                                                                                  953,
                                                                                                                                                  'Proposition '
                                                                                                                                                  'and '
                                                                                                                                                  '§§1–4: '
                                                                                                                                                  'separated '
                                                                                                                                                  'equations '
                                                                                                                                                  'in '
                                                                                                                                                  'the '
                                                                                                                                                  'full '
                                                                                                                                                  'physical '
                                                                                                                                                  'polynomial '
                                                                                                                                                  'and '
                                                                                                                                                  'auxiliary '
                                                                                                                                                  'list, '
                                                                                                                                                  'exact '
                                                                                                                                                  'deletion '
                                                                                                                                                  'and '
                                                                                                                                                  'their '
                                                                                                                                                  'sums.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_breaking_dec26.md': ('477bdb1d3696b666bd5bb1da8248c4c04b4c15c4',
                                                                                                                                                 953,
                                                                                                                                                 '§§3–5, '
                                                                                                                                                 'equations '
                                                                                                                                                 '(9)–(10): '
                                                                                                                                                 'direct '
                                                                                                                                                 'opposite-charge '
                                                                                                                                                 'bound '
                                                                                                                                                 'and '
                                                                                                                                                 'physical '
                                                                                                                                                 'normalized '
                                                                                                                                                 'conservation '
                                                                                                                                                 'at '
                                                                                                                                                 'each '
                                                                                                                                                 'period '
                                                                                                                                                 'and '
                                                                                                                                                 'on '
                                                                                                                                                 'four-space.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§4, '
                                                                                                                                             'equation '
                                                                                                                                             '(8): '
                                                                                                                                             'conserved '
                                                                                                                                             'physical '
                                                                                                                                             'current '
                                                                                                                                             'combination '
                                                                                                                                             'against '
                                                                                                                                             'all '
                                                                                                                                             'products '
                                                                                                                                             'of '
                                                                                                                                             'the '
                                                                                                                                             'common '
                                                                                                                                             'hierarchy.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E11-dec27.md',
                    'a908627008915bad0e5ce044be45c588c8e0b455',
                    989,
                    6518088177,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E11 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'F06': {'proofs': {'82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_ward_dec26.md': ('607f2d52319db1f4cb2e03dc23d88e2f89852852',
                                                                                                                                        981,
                                                                                                                                        '§§1–4, '
                                                                                                                                        'equations '
                                                                                                                                        '(1)–(5): '
                                                                                                                                        'exact '
                                                                                                                                        'charge '
                                                                                                                                        'derivations '
                                                                                                                                        'and '
                                                                                                                                        'product '
                                                                                                                                        'Ward '
                                                                                                                                        'brackets '
                                                                                                                                        'on '
                                                                                                                                        'completed '
                                                                                                                                        'local '
                                                                                                                                        'products.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_cone_dec26.md': ('bcb145815c642316efb7af87b585df84a3adaf51',
                                                                                                                                        981,
                                                                                                                                        '§§1,3,4, '
                                                                                                                                        'equation '
                                                                                                                                        '(6): '
                                                                                                                                        'positive-form '
                                                                                                                                        'descent, '
                                                                                                                                        'graph '
                                                                                                                                        'product '
                                                                                                                                        'and '
                                                                                                                                        'Euclidean '
                                                                                                                                        'charge '
                                                                                                                                        'insertion '
                                                                                                                                        'commutator.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_fields_dec26.md': ('ba569a56e10b303433ddcf7913b4a5b994c8d2b9',
                                                                                                                                          981,
                                                                                                                                          'Theorem '
                                                                                                                                          'and '
                                                                                                                                          '§§1–4, '
                                                                                                                                          'equation '
                                                                                                                                          '(1): '
                                                                                                                                          'unique '
                                                                                                                                          'local '
                                                                                                                                          'odd '
                                                                                                                                          'action '
                                                                                                                                          'of '
                                                                                                                                          'either '
                                                                                                                                          'chirality '
                                                                                                                                          'in '
                                                                                                                                          'every '
                                                                                                                                          'finite '
                                                                                                                                          'field '
                                                                                                                                          'dimension.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-F06-dec27.md',
                    '7d8ea69a3ae1ea86503ec73d8131f2ab35652e82',
                    989,
                    6518088230,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 F06 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')}}
HELD_131 = [x for x in HELD_130 if x not in {"D12", "E09", "E11", "F06"}]
WEIGHTS_131 = {atom: F(1) for atom in ("D12", "E09", "E11", "F06")}
COMPLETION_131_REASON = ("Cross-family reviewed completion of existing adjoint overlap D12, E09, E11 and F06; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_130_REASON = ("Cross-family reviewed completion of the four existing adjoint overlap local hierarchy and "
                         "physical operator obligations; no criterion, weight, route, or scoring-rule change.")
COMPLETION_124_REASON = ("Cross-family reviewed completion of existing adjoint overlap F10; "
                         "no criterion, weight, route, or scoring-rule change.")
MIXED_128_REASON = ("Cross-family reviewed partial grade on D03.2.2 and completion of existing adjoint overlap "
                    "D04.2, D07.2 and D10.2; no criterion, weight, route, or scoring-rule change.")
SCHEDULE_128 = {
    "bands": "74bd292239c35addb62e0774ca61a0914f78a452",
    "stationary": "2aed01970a66f66d323d33ed362d1e66aabe5280",
    "step": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "tangent": "ffd0ec4dda00d0dd630947703869f086a53e975a",
    "ratio": "da2614105c391e79be4e5a213805338f0ff91923",
    "common": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "columns": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "products": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "derivatives": "fbdcb76d2c635202ced943ba9b9ca62f88abf29e",
    "limits": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "translations": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "reflection": "beb174559c379ad9e4ffc9b8e89671e49aeee1ba",
}
JOINT_128 = {
    "table": "e740066ac9bbe1c41b68ec70286c9397fefc5486",
    "passage": "38643b7d3b4d7afff33f193983795526fad3569c",
    "local": "b2fa9955f2a05b98345fa2e6112b989148dfae21",
    "ordinary": "661f48fbbcb25b807c71b6268f17e5e6370aefa1",
    "contacts": "24bc7c181e95df09246f538a18e4f703027665f6",
    "variation": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "sewing": "599d8226d8e7f5990d673531c3631825515b9c8b",
    "limits": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "volume": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "halves": "9488b30ffc1686bfc4ad72498be5cf0289237307",
    "offsets": "bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b",
}
MIXED_128_PROOFS = {
    "D03.2.2": (tuple(k for k in SCHEDULE_128 if k != "reflection"), ()),
    "D04.2": (("products", "translations"), ("table","passage","local","ordinary","contacts","variation","sewing","limits")),
    "D07.2": (("reflection",), ("halves","offsets","limits","contacts","sewing")),
    "D10.2": (("common","limits","translations"), ("volume","limits","sewing")),
}
ACTIVE_ROUTES = ("wilson_majorana", "adjoint_overlap")
PLAN_PREFIX = "n1/milestones/grade_transitions/"
# The first generic step is anchored to the actually published map, not any
# user-provided predecessor that happens to have the same version string.
BASELINE_113 = {
    "n1/milestones/ledger.json": "2bdbc78f6950f589ac2075776b2a417f21aea216",
    "n1/milestones/assessment.json": "bde8b1d9342d42a749cdd7020c311d90746b675b",
    "coordination/project.json": "80af01ff9f83c20b6128cb32a6ea070207f5ea31",
}
CANONICAL = frozenset(("README.md", "assessment.json", "catalog.md", "ledger.json",
                       "obstructions.md", "revisions.md", "scope_audit.md", "workflow.md"))


def transition_version(version):
    m = re.fullmatch(r"1\.([1-9][0-9]*)\.0", version) if isinstance(version, str) else None
    return bool(m and int(m.group(1)) >= 14)


def stem(version):
    if not transition_version(version):
        raise ValueError("unsupported incremental grade map")
    return "map_" + version.replace(".", "_")


def plan_path(version):
    return PLAN_PREFIX + stem(version) + ".json"


def pin_path(version):
    return "coordination/grade_transition_assessment_pin_" + version.rsplit(".", 1)[0].replace(".", "_") + ".json"


def archive_path(plan, original):
    base = "n1/milestones/history/map_" + plan["predecessor"].replace(".", "_")
    if original.startswith("n1/milestones/") and original.removeprefix("n1/milestones/") in CANONICAL:
        tail = original.removeprefix("n1/milestones/")
    elif original == "coordination/project.json":
        tail = "project.json"
    elif original == "coordination/assessment.json":
        tail = "coordination_assessment.json"
    elif original == "COORDINATION.md":
        tail = original
    else:
        tail = "programs/" + original
    return base + "/" + tail


def rational(value):
    value = F(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


def strict_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate grade plan JSON field: " + key)
        result[key] = value
    return result


def model_family(value):
    """Independent provider-family identity, not the model/version label."""
    if not isinstance(value, str) or not value.strip():
        raise ValueError("empty grade review model family")
    tokens = set(re.findall(r"[a-z]+", value.casefold()))
    groups = {
        "openai": {"openai", "gpt", "codex", "astra"},
        "anthropic": {"anthropic", "claude", "opus", "sonnet"},
        "google": {"google", "gemini", "antigravity"},
    }
    recognized = [name for name, family in groups.items() if tokens & family]
    if len(recognized) != 1:
        raise ValueError("unrecognized or ambiguous grade review model family")
    return recognized[0]


def validate_transition(api, assessment, route_ids, project, *, candidate=False, published=False):
    root = api["ROOT"]
    require, same, blob = api["require"], api["grade_same"], api["git_blob_sha"]
    exact = api["grade_json_bytes"]
    version = assessment["map_version"]
    if version == "1.31.0":
        require(AUTH_131 is not None, "Map 1.31 scientific authorization is pending")
    if version == "1.30.0":
        require(AUTH_130 is not None, "Map 1.30 scientific authorization is pending")
    raw_plan = (root / plan_path(version)).read_bytes()
    plan = json.loads(raw_plan, parse_float=F, object_pairs_hook=strict_object)
    require(set(plan) == {"version", "predecessor", "date", "timezone", "human_operator",
            "implementation_author", "implementation_authors", "source_main", "archive",
            "sources", "decisions", "refused", "reviewed_paths"},
            "incremental grade plan schema changed")
    require(plan["version"] == version and
            plan["predecessor"] == "1." + str(int(version.split(".")[1])-1) + ".0",
            "incremental grade predecessor is not the immediately prior version")
    completion = version in {"1.20.0", "1.21.0", "1.22.0", "1.24.0", "1.29.0", "1.30.0", "1.31.0"}
    completion131 = version == "1.31.0"
    if completion131:
        require(set(AUTH_131) == set(WEIGHTS_131)
                and [(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [(a, "adjoint_overlap", w) for a,w in WEIGHTS_131.items()]
                and plan["refused"] == HELD_131, "Map 1.31 exact frontier changed")
    completion130 = version == "1.30.0"
    if completion130:
        require(set(AUTH_130) == set(WEIGHTS_130) and
                [(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [(a, "adjoint_overlap", w) for a,w in WEIGHTS_130.items()]
                and plan["refused"] == HELD_130, "Map 1.30 exact frontier changed")
    completion129 = version == "1.29.0"
    if completion129:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F09", "adjoint_overlap", F(2))] and plan["refused"] == F09_129_HELD,
                "1.29 authorizes only F09 completion and the exact held set")
    completion121 = version == "1.21.0"
    completion122 = version == "1.22.0"
    partial123 = version == "1.23.0"
    partial125 = version == "1.25.0"
    partial126 = version == "1.26.0"
    partial127 = version == "1.27.0"
    mixed128 = version == "1.28.0"
    if mixed128:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("D03.2.2", "adjoint_overlap", F(6,5)), ("D04.2", "adjoint_overlap", F(4,5)),
                    ("D07.2", "adjoint_overlap", F(4,5)), ("D10.2", "adjoint_overlap", F(8,5))]
                and sorted(plan["refused"]) == ["D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2"],
                "1.28 authorizes only the exact four ordered adjoint-overlap decisions and held set")
    if partial127:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E15.2", "adjoint_overlap", F(4,5))]
                and sorted(plan["refused"]) == ["D11", "E07.2", "E12.2", "E13.2", "E16.2"],
                "1.27 authorizes only E15.2 partial reassessment and the exact held set")
    if partial126:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E08.2", "adjoint_overlap", F(8,5))],
                "1.26 authorizes only E08.2 partial reassessment")
    if partial125:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E10.2", "adjoint_overlap", F(4,5))],
                "1.25 authorizes only E10.2 partial reassessment")
    completion124 = version == "1.24.0"
    if completion124:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F10", "adjoint_overlap", F(2))],
                "1.24 authorizes only F10 completion")
    if partial123:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E13.2", "adjoint_overlap", F(8,5))],
                "1.23 authorizes only E13.2 partial reassessment")
    if version == "1.20.0":
        require(len(plan["decisions"]) == 1 and plan["decisions"][0]["atom"] == "F02"
                and plan["decisions"][0]["route"] == "adjoint_overlap",
                "1.20 authorized completion singleton changed")
    if completion121:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F04", "adjoint_overlap", F(1)), ("F08", "adjoint_overlap", F(2))],
                "1.21 ordered F04/F08 completion decision set changed")
    if completion122:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F03", "adjoint_overlap", F(1)), ("F07", "adjoint_overlap", F(1))],
                "1.22 ordered F03/F07 completion decision set changed")
    completion_weights = (WEIGHTS_131 if completion131 else WEIGHTS_130 if completion130 else {"F09": F(2)} if completion129 else
                          {"F10": F(2)} if completion124 else
                          {"F03": F(1), "F07": F(1)} if completion122 else
                          {"F04": F(1), "F08": F(2)} if completion121 else {"F02": F(2)})
    if mixed128:
        completion_weights = {"D04.2": F(4,5), "D07.2": F(4,5), "D10.2": F(8,5)}
    completed_count = 4 if completion130 or completion131 else 3 if mixed128 else 2 if completion121 or completion122 else 1
    if version == "1.14.0":
        require(all(plan["archive"].get(p) == h for p, h in BASELINE_113.items()),
                "incremental grade anchor differs from published 1.13")
        require([d["atom"] for d in plan["decisions"]] == ["E14.2"]
                and sorted(plan["refused"]) == ["D06.2", "E12.2", "E13.2", "E15.2"],
                "1.14 authorized grade decision set changed")

    pins = runpy.run_path(str(root / "n1/milestones/grade_transition_pin.py"))
    pins["verify_sources"](plan, root=root)

    def archived(original):
        data = (root / archive_path(plan, original)).read_bytes()
        require(blob(data) == plan["archive"][original], "altered archived input " + original)
        return data

    before = json.loads(archived("n1/milestones/ledger.json"), parse_float=F)
    old_bytes = archived("n1/milestones/assessment.json")
    old = json.loads(old_bytes, parse_float=F)
    old_project = json.loads(archived("coordination/project.json"), parse_float=F)
    require(before["map_version"] == old["map_version"] == plan["predecessor"]
            and old["assessment_state"] == "reviewed"
            and same(old["scoring_revision"], before["scoring_revision"])
            and old["scoring_rule"] == "graded_v1"
            and set(old["route_scores"]) == route_ids,
            "incremental grade predecessor not canonical reviewed same-route assessment")
    # Authenticate the old published assessment pin, not only its archive hash.
    old_source = old_project["milestone_source"]
    require(not old_source.get("pending_pins") and old_source["assessment_path"] == "n1/milestones/assessment.json"
            and old_source["assessment_blob"] == blob(old_bytes)
            and old_source["assessed_main"] == before["assessed_main"],
            "incremental predecessor lacks final coordination pin")
    old_pin = ("coordination/overlap_partial_grade_assessment_pin_1_13.json"
               if plan["predecessor"] == "1.13.0" else pin_path(plan["predecessor"]))
    old_verifier = runpy.run_path(str(root / "n1/milestones/published_pin.py"))["verify"]
    old_verifier(json.loads((root / old_pin).read_bytes()), old_source["commit"],
                 old_source["assessment_path"], old_source["assessment_blob"], old_bytes)

    live = json.loads((root / "n1/milestones/ledger.json").read_bytes(), parse_float=F)
    status = "pending" if candidate else "accepted"
    require(assessment["assessment_state"] == ("proposed" if candidate else "reviewed"),
            "pending or reviewed transition must use the appropriate check mode")
    require(not (candidate and published), "candidate cannot be a published transition")
    require(same(live["scoring_revision"], assessment["scoring_revision"]),
            "incremental grade ledger revision disagrees with assessment")
    main = plan["source_main"]
    expected_ledger = copy.deepcopy(before)
    expected_ledger.update(map_version=version, assessment_date=plan["date"],
                           assessment_timezone=plan["timezone"], assessed_main=main["commit"],
                           assessed_main_tree=main["tree"])
    expected_ledger["scoring_revision_history"].append(copy.deepcopy(before["scoring_revision"]))
    registered = {s["id"]: s for s in before["evidence"]}
    ids = {}
    for name, source in plan["sources"].items():
        require(set(source) == {"id", "path", "commit", "blob_sha", "kind", "pull_request", "availability", "url"},
                "unexpected incremental grade source fields")
        identity = source["id"]
        require(identity == source["commit"] + ":" + source["path"]
                and Path(source["path"]).name == name and source["availability"] == "assessed_main"
                and blob((root / source["path"]).read_bytes()) == source["blob_sha"],
                "invalid incremental grade source metadata or bytes")
        if identity in registered:
            require(same(source, registered[identity]), "incremental grade source changed existing record")
        else:
            require(not any(s["path"] == source["path"] and s["blob_sha"] == source["blob_sha"]
                            and s["availability"] == "assessed_main" for s in registered.values()),
                    "duplicate incremental grade source bytes")
            expected_ledger["evidence"].append(copy.deepcopy(source))
            registered[identity] = source
            if source["commit"] not in expected_ledger["main_evidence_commits"]:
                expected_ledger["main_evidence_commits"].append(source["commit"])
        ids[name] = identity

    leaves = api["grade_leaves"](expected_ledger)
    prior = api["grade_totals"](before)
    rows = []
    seen = set()
    refused = plan["refused"]
    require(isinstance(refused, list) and len(set(refused)) == len(refused)
            and all(x in leaves for x in refused), "invalid held-grade set")
    if partial127:
        for atom in ("D11", "E07.2", "E12.2", "E13.2", "E16.2"):
            held = leaves[atom][0]["routes"]["adjoint_overlap"]
            require(held["status"] == "partial"
                    and F(held.get("grade", "1/2"))
                        == (F(1,2) if atom in {"D11", "E07.2"} else F(3,4)),
                    "1.27 incorrect held predecessor grade " + atom)
    if mixed128:
        for atom in plan["refused"]:
            held = leaves[atom][0]["routes"]["adjoint_overlap"]
            require(held["status"] == "partial"
                    and F(held.get("grade", "1/2")) == (F(1,2) if atom in {"D11", "E07.2"} else F(3,4)),
                    "1.28 incorrect held predecessor status or grade " + atom)
    gains = {r: F(0) for r in route_ids}
    completion_gains = {r: F(0) for r in route_ids}
    used = set()
    completion_scope_ids, completion_receipt_ids = set(), set()
    require(isinstance(plan["decisions"], list) and plan["decisions"], "empty incremental grade decisions")
    for row in plan["decisions"]:
        decision_fields = {"atom", "route", "weight", "prior_grade", "grade", "status", "grade_basis",
                           "review", "reviewer", "reviewer_family", "author_family", "review_sections",
                           "review_receipt", "proofs", "proof_sections"}
        row_completion = completion or (mixed128 and row["atom"] in completion_weights)
        if row_completion:
            decision_fields |= {"hypothesis_checks", "excluded_claims", "next_action"}
        require(set(row) == decision_fields, "unexpected incremental grade decision fields")
        atom, route = row["atom"], row["route"]
        key = atom, route
        require(key not in seen and atom not in refused and route in ACTIVE_ROUTES,
                "duplicate, held or inactive incremental grade decision")
        seen.add(key)
        leaf, weight = leaves[atom]
        st = leaf["routes"][route]
        if row_completion:
            require(atom in completion_weights and route == "adjoint_overlap"
                    and weight == F(row["weight"]) == completion_weights[atom]
                    and st["status"] == "partial" and row["status"] == "complete"
                    and F(row["prior_grade"]) == F(3,4) and F(st["grade"]) == F(3,4)
                    and F(row["grade"]) == 1
                    and all(k in st for k in ("grade", "grade_basis", "grade_review"))
                    and st["grade_review"]["evidence"]
                    and "completion_status_review" not in st,
                    version + " must complete only the authorized original 3/4 state")
            require(all(isinstance(row[k], list) and row[k]
                        and all(isinstance(x, str) and x.strip() for x in row[k])
                        for k in ("hypothesis_checks", "excluded_claims"))
                    and isinstance(row["next_action"], str) and row["next_action"].strip(),
                    version + " completion missing exact scoped hypotheses, exclusions or next action")
        else:
            require(weight == F(row["weight"]) and row["status"] == st["status"] == "partial"
                    and F(row["prior_grade"]) == F(1,2) and F(row["grade"]) == F(3,4)
                    and not any(k in st for k in ("grade", "grade_basis", "grade_review")),
                    "incremental grade may not alter weights or status: " + atom)
        require(st["closure_evidence"] and all(registered[x["source"]]["availability"] == "assessed_main"
                                              for x in st["closure_evidence"]),
                "incremental grade requires existing main-available partial evidence")
        require(isinstance(row["reviewer"], str) and row["reviewer"].strip()
                and isinstance(row["grade_basis"], str) and row["grade_basis"].strip()
                and model_family(row["reviewer"]) == model_family(row["reviewer_family"])
                and model_family(row["reviewer_family"]) != model_family(row["author_family"])
                and plan["sources"][row["review"]]["kind"] == "scope_review"
                and row["review_receipt"]["commit"] == plan["sources"][row["review"]]["commit"]
                and row["proofs"] and len(row["proofs"]) == len(set(row["proofs"]))
                and set(row["proof_sections"]) == set(row["proofs"])
                and all(plan["sources"][p]["kind"] == "proof_note" for p in row["proofs"]),
                "incremental grade lacks cross-family scope or proof evidence: " + atom)
        if completion or partial123 or partial125 or partial126 or partial127 or mixed128:
            frozen_ids = {x["id"] for x in before["evidence"]}
            receipt = row["review_receipt"]
            scope_source = plan["sources"][row["review"]]
            require(ids[row["review"]] not in frozen_ids and isinstance(receipt, dict)
                    and set(receipt) == {"id", "commit", "url"}
                    and type(receipt["id"]) is int and receipt["id"] > 0
                    and receipt["commit"] == scope_source["commit"]
                    and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                        + str(scope_source["pull_request"]) + "#pullrequestreview-" + str(receipt["id"])),
                    version + (" needs a new exact cross-family partial scope receipt" if partial123 or partial125 or partial126 or partial127 else
                               " needs a new exact cross-family completion scope receipt"))
            if completion121 or completion122 or completion130 or completion131:
                require(ids[row["review"]] not in completion_scope_ids and receipt["id"] not in completion_receipt_ids,
                        version + " requires independent distinct scope sources and review receipt IDs")
                completion_scope_ids.add(ids[row["review"]])
                completion_receipt_ids.add(receipt["id"])
            if completion124:
                # These exact main-available proofs were used for different gates.
                # Newly attributing them to F10 is not a second global registration.
                required = {
                    "e6c74f97cff343d1b7793235e10b51cb221604a7:n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md": "1e98715c10fbfb5ad50f63ccba0405e9e37b9994",
                    "048558646bdc30e3eb482544af1bbd858d85ad4b:n1/research/overlap_adjoint_20261205/overlap_stress_generators_dec26.md": "fab02bb6850cad013f7e8b148a10a9d72a59de5b",
                }
                old_target_refs = {x["source"] for x in st["closure_evidence"]}
                require(set(required) <= {ids[p] for p in row["proofs"]}
                        and set(required) <= frozen_ids
                        and not (set(required) & old_target_refs)
                        and all(registered[sid]["blob_sha"] == digest
                                and registered[sid]["kind"] == "proof_note"
                                and registered[sid]["availability"] == "assessed_main"
                                for sid,digest in required.items()),
                        "1.24 requires the immutable norm and stress proofs new to F10 closure evidence")
                fresh_proof = True
            elif partial125:
                required = "82e8d03d9615ad760c4da7bd52249b7753255c2b:n1/research/overlap_adjoint_20261205/overlap_field_equations_dec26.md"
                fresh_proof = (required in {ids[p] for p in row["proofs"]}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "03137729b0077af437f84542206828fbeeda1e5b"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.25 requires the exact independently reviewed E10.2 proof (#927)")
            elif partial126:
                # Exact independently accepted reviewer-clarified #932 source; origin preserved.
                required = "be2ff5dd8e85d969dfbc1c4515bb3caec5cc2a75:n1/research/overlap_adjoint_20261205/overlap_complete_breaking_dec26.md"
                fresh_proof = (required in {ids[p] for p in row["proofs"]}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "5a929d45142dc5b2042a37236fb186f63c0bc7cb"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.26 requires the exact independently reviewed E08.2 proof (#932)")
            elif partial127:
                # Original Claude proof and independent exact finite audit published via #941.
                # Only these fresh immutable proof and scope origins justify the E15.2 increment.
                required = "2e716081d464ba090563eb3f58d2389602e54cbc:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_dec26.md"
                required_scope = "9d9fb2024cbf2871a7e2713158746772f06142cb:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_exact_audit_dec26.md"
                fresh_proof = ({ids[p] for p in row["proofs"]} == {required}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "104952de812bf6e26c15c6c6e9cc9f2222f0ff49"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.27 requires the exact independently reviewed E15.2 proof (#938/#941)")
                require(ids[row["review"]] == required_scope
                        and scope_source["blob_sha"] == "658bfd36cfc0953c232cd3e34042e20db7547cdf"
                        and scope_source["pull_request"] == 941
                        and receipt["id"] == 6515458380,
                        "1.27 requires the exact independently reviewed E15.2 scope receipt (#941)")
            elif completion131:
                authority = AUTH_131[atom]
                supplied = {ids[p]: (registered[ids[p]]["blob_sha"], registered[ids[p]]["pull_request"],
                                     row["proof_sections"][p]) for p in row["proofs"]}
                fresh_proof = supplied == authority["proofs"] and any(sid not in frozen_ids for sid in supplied)
                require(fresh_proof, "Map 1.31 exact new proof set changed: " + atom)
                require((ids[row["review"]], scope_source["blob_sha"], scope_source["pull_request"], receipt["id"],
                         row["reviewer"], row["reviewer_family"], row["author_family"], row["review_sections"])
                        == authority["review"], "Map 1.31 exact signed scope receipt changed: " + atom)
            elif completion130:
                authority = AUTH_130[atom]
                supplied = {ids[p]: (registered[ids[p]]["blob_sha"], registered[ids[p]]["pull_request"],
                                     row["proof_sections"][p]) for p in row["proofs"]}
                fresh_proof = supplied == authority["proofs"] and any(sid not in frozen_ids for sid in supplied)
                require(fresh_proof, "Map 1.30 exact new proof set changed: " + atom)
                require((ids[row["review"]], scope_source["blob_sha"], scope_source["pull_request"], receipt["id"],
                         row["reviewer"], row["reviewer_family"], row["author_family"], row["review_sections"])
                        == authority["review"], "Map 1.30 exact signed scope receipt changed: " + atom)
            elif completion129:
                prefix = "d66dfdfc182861d55ea0725a51779b3faa8653a5:n1/research/overlap_adjoint_20261205/"
                required = prefix + "np-same-chiral-surface-filter-proof-dec27.md"
                scope = prefix + "overlap_common_charges_cross_family_review_dec26.md"
                fresh_proof = ({ids[p] for p in row["proofs"]} == {required}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "2e437203a27458bef6c1961dc0aa23c30f12e3b0"
                               and registered[required]["pull_request"] == 968
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.29 exact reviewed F09 surface proof required")
                require(ids[row["review"]] == scope and scope_source["blob_sha"] == "27782b13f59c21501a295e8473c0ea3b47afe4fe"
                        and scope_source["pull_request"] == 968 and receipt["id"] == 6517343812
                        and model_family(row["reviewer_family"]) == "anthropic"
                        and model_family(row["author_family"]) == "openai"
                        and row["review_sections"].startswith("§1 PR 963:"),
                        "1.29 exact signed Claude F09 review and receipt required")
            elif mixed128:
                # The exact cross-family review explicitly evaluates four existing leaves.
                # A shared receipt is allowed ONLY for this fixed set and exact pinned proof bytes.
                prefix = "n1/research/overlap_adjoint_20261205/"
                required_scope = "3c9b014d31aa13bc3e9c410446842cf9cca94cd9:" + prefix + "overlap_schedule_review_claude_dec26.md"
                require(ids[row["review"]] == required_scope
                        and scope_source["blob_sha"] == "3d19e0b78335123c5b99584c9952d0ee784074d5"
                        and scope_source["pull_request"] == 945 and receipt["id"] == 6515970024
                        and model_family(row["reviewer_family"]) == "anthropic"
                        and model_family(row["author_family"]) == "openai",
                        "1.28 requires the exact Claude review covering the four decisions")
                regular, joint = MIXED_128_PROOFS[atom]
                required = {}
                for family, commit, names, hashes in (
                    ("schedule", "690e8d8e13649a4c33da63ef1cf564dcaf9dfb7d", regular, SCHEDULE_128),
                    ("joint_schedule", "50cb16c8193adf2cec89e1b2b0b6bd06c5418099", joint, JOINT_128)):
                    for name in names:
                        required[commit + ":" + prefix + "overlap_" + family + "_" + name + "_dec26.md"] = hashes[name]
                prior_refs = {x["source"] for x in st["closure_evidence"]}
                fresh_proof = ({ids[p] for p in row["proofs"]} == set(required)
                               and not (set(required) & (prior_refs | frozen_ids))
                               and all(registered[sid]["blob_sha"] == digest
                                       and registered[sid]["kind"] == "proof_note"
                                       and registered[sid]["availability"] == "assessed_main"
                                       and registered[sid]["pull_request"] == (939 if sid.startswith("690e8d8e") else 943)
                                       for sid,digest in required.items()))
                require(fresh_proof, "1.28 requires exact reviewed proof set new to " + atom)
                require(row["review_sections"].startswith("§2 " if atom == "D03.2.2" else "§3 " + atom + " "),
                        "1.28 requires the atom-specific section of the shared review")
            else:
                fresh_proof = any(ids[p] not in frozen_ids for p in row["proofs"])
            require(fresh_proof
                    and isinstance(row["review_sections"], str) and row["review_sections"].strip()
                    and all(isinstance(v,str) and v.strip() for v in row["proof_sections"].values()),
                    version + (" partial reassessment requires new direct proof with exact sections" if partial123 or partial125 or partial126 or partial127 else
                               " completion requires new direct proof with exact sections"))
        used.update((row["review"], *row["proofs"]))
        scope_ref = dict(source=ids[row["review"]], sections=row["review_sections"],
                         scope="Independent cross-family grade scope review for " + atom)
        closure = [dict(source=ids[p], sections=row["proof_sections"][p],
                        scope="Proof support within the independently reviewed " + atom + " scope only")
                   for p in row["proofs"]] + [scope_ref]
        for item in closure:
            if not any(q["source"] == item["source"] for q in st["closure_evidence"]):
                st["closure_evidence"].append(item)
        if row_completion:
            for key in ("grade", "grade_basis", "grade_review", "partial_status_review"):
                st.pop(key, None)
            st.update(status="complete", closure_note=row["grade_basis"],
                      hypothesis_checks=row["hypothesis_checks"], excluded_claims=row["excluded_claims"],
                      remaining_condition="", next_action=row["next_action"],
                      completion_status_review=ids[row["review"]])
            rows.append(dict(route=route, atom=atom, weight=weight, prior_grade=F(3,4), grade=F(1),
                             scope_review=ids[row["review"]], review_receipt=row["review_receipt"],
                             status="complete", prior_status="partial"))
            completion_gains[route] += weight
        else:
            st.update(grade=F(3,4), grade_basis=row["grade_basis"],
                      grade_review=dict(reviewer=row["reviewer"], reviewer_family=row["reviewer_family"],
                                        author_family=row["author_family"], evidence=[scope_ref]))
            rows.append(dict(route=route, atom=atom, weight=weight, prior_grade=F(1,2), grade=F(3,4),
                             scope_review=ids[row["review"]], review_receipt=row["review_receipt"],
                             status="partial", prior_status="partial"))
        gains[route] += weight/4
    if completion or partial123 or partial125 or partial126 or partial127 or mixed128:
        require(used == set(ids), version + " has unused scoped sources")

    rev = dict(from_map_version=plan["predecessor"], to_map_version=version, kind="graded_scope_reassessment",
               date=plan["date"], timezone=plan["timezone"], human_operator=plan["human_operator"],
               implementation_author=plan["implementation_author"], review_status=status, distinct_code_review=status,
               parent_commit=main["commit"], previous_assessed_main=before["assessed_main"], source_main=main["commit"],
               previous_ledger_blob=plan["archive"]["n1/milestones/ledger.json"],
               previous_assessment_path="history/map_" + plan["predecessor"].replace(".", "_") + "/assessment.json",
               previous_assessment_blob=plan["archive"]["n1/milestones/assessment.json"],
               criteria_and_decisions_blob=blob(raw_plan),
               previous_route_scores_rational=old["route_scores_rational"],
               previous_main_only_route_scores_rational=old["main_only_route_scores_rational"],
               accounting_change_reason=(MIXED_128_REASON if mixed128 else
                                         COMPLETION_131_REASON if completion131 else
                                         COMPLETION_130_REASON if completion130 else
                                         COMPLETION_129_REASON if completion129 else
                                         COMPLETION_124_REASON if completion124 else
                                         COMPLETION_122_REASON if completion122 else
                                         COMPLETION_121_REASON if completion121 else
                                         COMPLETION_REASON if completion else REASON),
               prior_graded_revision=before["scoring_revision"],
               arithmetic_receipt=ids[plan["decisions"][0]["review"]], proof_decisions=rows)
    verified = None
    if not candidate:
        verified = pins["verify_review"](plan, root=root)
        pins["verify_programs"](plan, verified, root=root)
        rev["implementation_review"] = verified["record"]
    expected_ledger["scoring_revision"] = rev
    require(same(live, expected_ledger), "incremental grade ledger changed prior or unreviewed records")
    # Independent route, category, main-availability, count and coverage recount.
    actual = api["grade_totals"](live)
    if mixed128:
        status_expected = copy.deepcopy(prior["statuses"])
        status_expected["adjoint_overlap"]["partial"] -= completed_count
        status_expected["adjoint_overlap"]["complete"] += completed_count
        require(actual["explicit"] == prior["explicit"] + 1 - completed_count
                and same(actual["statuses"], status_expected)
                and same(actual["complete"], {r:prior["complete"][r]+completion_gains[r] for r in route_ids})
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":82,"3/4":18,"1/2":3,"1/4":0},
                "1.28 invalid mixed frontier or count")
    elif completion:
        status_expected = copy.deepcopy(prior["statuses"])
        status_expected["adjoint_overlap"]["partial"] -= completed_count
        status_expected["adjoint_overlap"]["complete"] += completed_count
        require(actual["explicit"] == prior["explicit"] - completed_count
                and same(actual["statuses"], status_expected)
                and same(actual["complete"], {r:prior["complete"][r]+completion_gains[r] for r in route_ids})
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":91 if completion131 else 87 if completion130 else 83 if completion129 else 79 if completion124 else 78 if completion122 else 76 if completion121 else 74,
                    "3/4":9 if completion131 else 13 if completion130 else 17 if completion129 or completion124 or completion122 else 19 if completion121 else 21,
                    "1/2":3 if completion129 or completion130 or completion131 else 7 if completion124 else 8,"1/4":0},
                version + " invalid completion frontier or count")
    else:
        require(actual["explicit"] == prior["explicit"] + len(rows)
                and same(actual["statuses"], prior["statuses"]) and same(actual["complete"], prior["complete"]),
                "incremental grade cannot change completed weights or statuses")
    for route in route_ids:
        require(prior["scores"][route] == old["route_scores"][route]
                and prior["main"][route] == old["main_only_route_scores"][route]
                and prior["complete"][route] == old["route_credit_breakdown"][route]["completed_weight"]
                and actual["scores"][route] == prior["scores"][route]+gains[route]
                and actual["main"][route] == prior["main"][route]+gains[route],
                "incremental grade arithmetic or main-availability mismatch for " + route)
    require(prior["coverage"] == old["cross_route_coverage"]
            and prior["main_coverage"] == old["main_only_cross_route_coverage"]
            and prior["explicit"] == old["explicit_grade_count"]
            and same(prior["grade_counts"], old["grade_counts"])
            and same(prior["audit"], old["direct_evidence_audit"]["live"]),
            "incremental predecessor recount mismatch")
    for cat in old["categories"]:
        require(same(cat["scores"], prior["categories"][cat["id"]]), "prior category recount mismatch")
    if version == "1.14.0":
        require(gains["adjoint_overlap"] == F(1,5) and actual["scores"]["adjoint_overlap"] == F(1629,20)
                and actual["complete"]["adjoint_overlap"] == F(297,5),
                "incorrect authorized 1.14 E14.2 arithmetic")

    if version == "1.20.0":
        require(gains["adjoint_overlap"] == F(1,2) and actual["scores"]["adjoint_overlap"] == F(175,2)
                and actual["complete"]["adjoint_overlap"] == F(307,5)
                and actual["explicit"] == 21
                and actual["coverage"] == actual["main_coverage"] == F(175,2),
                "1.20 incorrect authorized F02 arithmetic")
    if completion121:
        require(gains["adjoint_overlap"] == F(3,4) and completion_gains["adjoint_overlap"] == F(3)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(353,4)
                and actual["complete"]["adjoint_overlap"] == F(322,5) and actual["explicit"] == 19
                and actual["coverage"] == actual["main_coverage"] == F(353,4)
                and actual["categories"]["F"]["adjoint_overlap"] == F(25,2)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.21 incorrect authorized F04/F08 arithmetic")
    if completion122:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(355,4)
                and actual["complete"]["adjoint_overlap"] == F(332,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(355,4)
                and actual["categories"]["F"]["adjoint_overlap"] == F(13)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.22 incorrect authorized F03/F07 arithmetic")
    if partial123:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1783,20)
                and actual["complete"]["adjoint_overlap"] == F(332,5) and actual["explicit"] == 18
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":78,"3/4":18,"1/2":7,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1783,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(79,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.23 incorrect authorized E13.2 arithmetic")
    if completion124:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1793,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(1793,20)
                and actual["categories"]["F"]["adjoint_overlap"] == F(27,2)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.24 incorrect authorized F10 arithmetic")
    if partial125:
        require(gains["adjoint_overlap"] == F(1,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1797,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 18
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":18,"1/2":6,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1797,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(16)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.25 incorrect authorized E10.2 arithmetic")
    if partial126:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(361,4)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 19
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":19,"1/2":5,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(361,4)
                and actual["categories"]["E"]["adjoint_overlap"] == F(82,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.26 incorrect authorized E08.2 arithmetic")
    if partial127:
        require(gains["adjoint_overlap"] == F(1,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1809,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 20
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":20,"1/2":4,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1809,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(83,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.27 incorrect authorized E15.2 arithmetic")
    if completion131:
        require(gains["adjoint_overlap"] == F(1) and completion_gains["adjoint_overlap"] == F(4)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(473,5)
                and actual["complete"]["adjoint_overlap"] == F(419,5) and actual["explicit"] == 9
                and actual["coverage"] == actual["main_coverage"] == F(473,5)
                and actual["categories"]["D"]["adjoint_overlap"] == F(35,2)
                and actual["categories"]["E"]["adjoint_overlap"] == F(171,10)
                and actual["categories"]["F"]["adjoint_overlap"] == F(15)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.31 incorrect authorized arithmetic")
    if completion130:
        require(gains["adjoint_overlap"] == F(31,20) and completion_gains["adjoint_overlap"] == F(31,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(468,5)
                and actual["complete"]["adjoint_overlap"] == F(399,5) and actual["explicit"] == 13
                and actual["coverage"] == actual["main_coverage"] == F(468,5)
                and actual["categories"]["D"]["adjoint_overlap"] == F(69,4)
                and actual["categories"]["E"]["adjoint_overlap"] == F(83,5)
                and actual["categories"]["F"]["adjoint_overlap"] == F(59,4)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.30 incorrect authorized arithmetic")
    if completion129:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1841,20)
                and actual["complete"]["adjoint_overlap"] == F(368,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(1841,20)
                and actual["categories"]["F"]["adjoint_overlap"] == F(14)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.29 incorrect authorized F09 arithmetic")
    if mixed128:
        require(gains["adjoint_overlap"] == F(11,10) and completion_gains["adjoint_overlap"] == F(16,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1831,20)
                and actual["complete"]["adjoint_overlap"] == F(358,5) and actual["explicit"] == 18
                and actual["coverage"] == actual["main_coverage"] == F(1831,20)
                and actual["categories"]["D"]["adjoint_overlap"] == F(329,20)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.28 incorrect authorized mixed arithmetic")
    expected = copy.deepcopy(old)
    if completion or mixed128:
        # Refined parents retain their original aggregate scientific status.
        for counts_key in (("atomic_status_counts",) if mixed128 else ("status_counts", "atomic_status_counts")):
            # D03.2.2 is a leaf of a frozen historical aggregate; seven other
            # Map 1.30 decisions are unsplit top-level milestones.
            count = 3 if completion130 and counts_key == "status_counts" else completed_count
            expected[counts_key]["adjoint_overlap"]["partial"] -= count
            expected[counts_key]["adjoint_overlap"]["complete"] += count
    expected.update(map_version=version, assessment_date=rev["date"],
                    assessment_state=assessment["assessment_state"], scoring_revision=rev,
                    route_scores=actual["scores"], main_only_route_scores=actual["main"],
                    headline_score=max(actual["scores"].values()), main_only_headline_score=max(actual["main"].values()),
                    cross_route_coverage=actual["coverage"], main_only_cross_route_coverage=actual["main_coverage"],
                    grade_counts=actual["grade_counts"], explicit_grade_count=actual["explicit"])
    expected["route_scores_rational"] = {r:rational(v) for r,v in actual["scores"].items()}
    expected["main_only_route_scores_rational"] = {r:rational(v) for r,v in actual["main"].items()}
    expected["headline_score_rational"] = rational(expected["headline_score"])
    expected["route_credit_breakdown"] = {r:dict(completed_weight=actual["complete"][r],
                                                graded_incomplete_credit=actual["scores"][r]-actual["complete"][r])
                                           for r in route_ids}
    for category in expected["categories"]:
        category["scores"] = actual["categories"][category["id"]]
    for row in rows:
        atom, route, weight = row["atom"], row["route"], row["weight"]
        names = atom.split(".")
        if len(names) == 1:
            require(atom not in expected["refined_milestones"], "cannot grade a refined parent")
            continue
        top = expected["refined_milestones"][names[0]]
        closing = (mixed128 or completion130) and row["status"] == "complete"
        require(top["atomic_part_route_grades"][atom][route] == ("3/4" if closing else "1/2")
                and top["atomic_part_route_statuses"][atom][route] == "partial", "incorrect parent atomic predecessor")
        top["atomic_part_route_grades"][atom][route] = "1" if closing else "3/4"
        if closing and completion130:
            require(atom == "D03.2.2" and len(names) == 3,
                    "Map 1.30 exact nested closure changed")
            nested = top["nested_refinements"]["D03.2"]
            require(nested["part_route_statuses"][atom][route] == "partial",
                    "Map 1.30 nested predecessor status changed")
            top["atomic_part_route_statuses"][atom][route] = "complete"
            nested["part_route_statuses"][atom][route] = "complete"
            require(all(q[route] == "complete" for q in top["atomic_part_route_statuses"].values())
                    and all(q[route] == "complete" for q in nested["part_route_statuses"].values()),
                    "Map 1.30 nested parent still has incomplete leaves")
            # Frozen aggregate parent status and D03.2 top-level part status remain unchanged.
        elif closing:
            require(len(names) == 2 and top["part_route_statuses"][atom][route] == "partial",
                    "1.28 expects direct last-child completion")
            for field in ("part_route_statuses", "atomic_part_route_statuses"):
                top[field][atom][route] = "complete"
                require(all(q[route] == "complete" for q in top[field].values()),
                        "1.28 closing parent still has incomplete leaves")
            # Its aggregate scientific status is frozen by the current map.
        for depth in range(1, len(names)):
            key = ".".join(names[:depth])
            parent = top if depth == 1 else top["nested_refinements"][key]
            parent["route_credit"][route] += weight/4
            parent["route_credit_rational"][route] = rational(parent["route_credit"][route])
    expected["direct_evidence_audit"] = dict(active_routes=list(ACTIVE_ROUTES),
        historical_routes=[r for r in old["route_scores"] if r not in ACTIVE_ROUTES],
        frozen=prior["audit"], live=actual["audit"])
    expected["physical_supplier_audit"] = dict(no_new_proof_route_scores_rational=old["route_scores_rational"],
        no_new_proof_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_only_score_increment_rational={r:rational(0) for r in route_ids},
        new_mathematical_score_increment_rational={r:rational(completion_gains[r]/4 if mixed128 else gains[r] if completion else 0) for r in route_ids},
        scope_grade_score_increment_rational={r:rational(gains[r]-completion_gains[r]/4 if mixed128 else 0 if completion else gains[r]) for r in route_ids})
    if completion or mixed128:
        expected["physical_supplier_audit"]["completed_weight_increment_rational"] = {
            r:rational(completion_gains[r]) for r in route_ids}
    require(same(expected, assessment), "incremental assessment differs from independent exact recount")

    # Reconstruct the pending candidate from independently checked exact final
    # objects.  Candidate and reviewed project must share the archived metadata.
    pending_ledger, pending_assessment = copy.deepcopy(live), copy.deepcopy(assessment)
    for data in (pending_ledger, pending_assessment):
        data["scoring_revision"].update(review_status="pending", distinct_code_review="pending")
        data["scoring_revision"].pop("implementation_review", None)
    pending_assessment["assessment_state"] = "proposed"
    pending_project = copy.deepcopy(old_project)
    pending_project.update(observed_main=main["commit"], snapshot_date=plan["date"])
    # The protocol binds the branch name in the reviewed candidate project.
    branch = "dot/map-" + version.rsplit(".",1)[0].replace(".","-") + "-grade-transition"
    pending_project["milestone_source"] = dict(commit="0"*40, branch=branch, pull_request=0,
        assessment_path="n1/milestones/assessment.json", assessment_blob=blob(exact(pending_assessment)),
        assessed_main=main["commit"], proof_commit=main["commit"], pending_pins=["commit", "pull_request"])
    expected_project = copy.deepcopy(pending_project)
    if not candidate:
        final_source = project["milestone_source"]
        expected_project["milestone_source"].update(commit=final_source["commit"],
            pull_request=final_source["pull_request"], assessment_blob=blob(exact(assessment)))
        expected_project["milestone_source"].pop("pending_pins")
    require(same(project, expected_project), "incremental coordination project changed frozen metadata or pin pattern")
    if candidate:
        require(same(pending_ledger, live) and same(pending_assessment, assessment),
                "candidate contains published implementation claim")
    else:
        blobs = verified["blobs"]
        for path, doc in (("n1/milestones/ledger.json", pending_ledger),
                          ("n1/milestones/assessment.json", pending_assessment),
                          ("coordination/project.json", pending_project)):
            require(blobs[path] == blob(exact(doc)), "implementation receipt reviewed a different pending " + path)
    return old
