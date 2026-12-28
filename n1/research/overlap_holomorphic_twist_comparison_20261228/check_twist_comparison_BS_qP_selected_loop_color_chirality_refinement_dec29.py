#!/usr/bin/env python3
"""Exact graph topology and superficial rooted UV degrees for ordinary qP two-positive spin shell."""
from itertools import combinations_with_replacement,combinations
from collections import Counter
roots=('x','y'); internal=('u','v'); vertices=roots+internal
def edge(a,b):return tuple(sorted((a,b)))
def conn(es):
 S={'x'}
 while True:
  T=S|{v for a,b in es for u,v in [(a,b),(b,a)] if u in S}
  if T==S:return len(S)==4
  S=T
def deg(es,C,typ):
 val=sum(w for a,b,w in es if a in C and b in C)
 dim=4*sum(t in internal for t in C) if set(C)&set(roots) else 4*(len(C)-1)
 # P at y has total intrinsic derivative budget2; cubic gauge vertex contributes one derivative on one incident gauge edge.
 extra=2*any('y' in (a,b) and a in C and b in C for a,b,w in es)
 if typ=='II': extra+=int(any('u' in (a,b) and a in C and b in C for a,b,w in es))
 return val+extra-dim
def canon(es,typ):
 # root sets fixed, u,v may swap only type I with identical spin-gauge vertices
 return tuple(sorted(es))
def cluster_table(es,typ):
 out=[]
 for k in [2,3]:
  for C in combinations(vertices,k):
   if all(r in C for r in roots):continue
   if not any(a in C and b in C for a,b,w in es):continue
   out.append((''.join(C),deg(es,C,typ)))
 return out
I=[]; II=[]
# Two gauge-spin vertices; gauge pairing x-u,y-v (other obtained by swapping u,v).
gau=[(*edge('x','u'),3),(*edge('y','v'),3)]
choices=[edge(a,b) for a,b in combinations(vertices,2) if not (a in roots and b in roots)]
for sps in combinations_with_replacement(choices,2):
 counts=Counter(t for e in sps for t in e)
 if any(counts[t]>cap for t,cap in zip(vertices,(1,2,2,2))):continue
 if all(e==edge('u','v') for e in sps):continue # unchanged spin spectators
 es=gau+[(*e,3) for e in sps]
 if not conn([(a,b) for a,b,w in es]):continue
 I.append((sps,cluster_table(es,'I')))
# Gauge cubic u, spin cubic v; three gauge edges star and one spin edge from root.
gau2=[(*edge('x','u'),3),(*edge('y','u'),3),(*edge('u','v'),2)]
for r in roots:
 es=gau2+[(*edge(r,'v'),3)]
 II.append((r,cluster_table(es,'II')))
for typ,rows in [('I',I),('II',II)]:
 print(typ,len(rows))
 for row in rows:print(row)
 assert all(dict(tab).get('uv',-1)<0 for _,tab in rows)
 assert max(d for _,tab in rows for C,d in tab)==(4 if typ=='I' else 3)
assert len(I)==9 and len(II)==2
print('PASS 9 type I + 2 type II connected topologies, max proper rooted degree4, internal pair integrable')

def surviveI(row):
 es,tab=row
 if edge('x','u') in es:return False # same color current F and spin to same vertex
 # both root spin endpoints to same internal vertex need two opposite chirality slots, impossible.
 for k in internal:
  if sum(k in e and any(r in e for r in roots) for e in es)>1:return False
 if not any('y' in e for e in es):return False # both P spin spectators unchanged
 return True
keptI=[row for row in I if surviveI(row)]
keptII=[row for row in II if row[0]=='y']
print('selected surviving ordinary topology',keptI,keptII)
assert len(keptI)==4 and len(keptII)==1
assert max(d for _,tab in keptI for C,d in tab if 'x' in C)<0
assert max(d for _,tab in keptII for C,d in tab if 'x' in C)==0
print('PASS refined ordinary selected target: 4 type I,1 type II; no x-root hard loop')
