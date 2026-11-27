from pathlib import Path
import re
for tag in ('single','triple'):
 def out(prefix):
  s=Path(f"e07_{('three_' if prefix=='radau' else '')+prefix}_{tag}.txt").read_text()
  assert 'Traceback' not in s and 'Warning' not in s if prefix!='radau' else 'Traceback' not in s
  l=next(x for x in s.splitlines() if 'joint conditional' in x)
  return [float(re.search(k+r' ([^ ]+)',l).group(1)) for k in ('joint conditional','delta raw','delta conditional')]
 old=out('radau')
 for backend in ('strict','openblas'):
  new=out(backend)
  change=[a-b for a,b in zip(old,new)]
  assert max(map(abs,change))<2e-22,change
  print(tag,backend,change)
