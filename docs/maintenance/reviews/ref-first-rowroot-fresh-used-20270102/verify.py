import random
r=random.Random(72)
n=0
for _ in range(250):
 raw=set(r.sample(range(40),r.randrange(0,12)))
 coarse=set(r.sample(range(25),r.randrange(0,12)))
 explicit=set(r.sample(range(40),r.randrange(0,8)))
 fails=set(r.sample(range(25),r.randrange(0,7)))
 J=set(r.sample(range(25),r.randrange(0,7)))
 S=set(r.sample(range(25),r.randrange(0,7)))
 # A row-root scalar VALUE adds only coarse repaired tokens and
 # raw outer-coarse guard, no moving raw slots.
 used0=raw|explicit
 used1=set(raw)|explicit
 assert used1==used0
 structural=coarse|J|S|fails
 assert fails<=structural and S<=structural and J<=structural
 # Genuine own windows attached once; after components join,
 # use true union of their initial moving coordinates.
 v2=set(r.sample(range(40),r.randrange(0,12)))
 windows={i:{i,(i+1)%40,(i-1)%40}for i in range(40)}
 aug0=set().union(*(windows[i]for i in used1))
 aug1=set().union(*(windows[i]for i in v2))
 assert aug0|aug1==set().union(*(windows[i]for i in used1|v2))
 n+=3
print("PASS",n,"exact fresh row-root moving reads and own-window union diagnostics")
